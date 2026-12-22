module

public import Mathlib

@[expose] public section

/-!
# Convex energies and EVI flows in Hellinger-Kantorovich geometry

`HK` is the Hellinger-Kantorovich distance on the finite measures over a closed convex domain `Ω ⊆ ℝ^d`. `SHK` is the angular
distance that it induces on the probability measures. An internal energy integrates a convex function `E` of the density.

The theorems below answer two questions.

* Which internal energies are geodesically semiconvex for `SHK`? The derivative of `E` must be bounded if it is finite at zero
  (`necessary_condition`). On compact domains of diameter larger than `π/2`, the powers `-∫ ρ^q`, `0 < q < 1`, are semiconvex exactly
  in the known cases (`rigidity`). A new class of examples, in every dimension, comes from complete Bernstein functions, with sharp
  constants on the sphere (`bernstein_convex`, `bernstein_sharp`).
* Do the gradient flows exist on unbounded domains? They do, in the sense of evolution variational inequalities (EVI), for `HK`
  (`hk_flow`) and `SHK` (`shk_flow`). For sums of powers with exponents above one, which are not semiconvex for `SHK`, there is a
  flow that satisfies the EVI on energy sublevels, for every initial probability (`powers_flow`).

The paper is arXiv:2611.40057v1. Each theorem names its counterpart there.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EVIPaper

/-! ## Measures and the two distances -/

/-- Finite measures on `X`. -/
structure HKMeasure (X : Type*) [MeasurableSpace X] where
  toFiniteMeasure : FiniteMeasure X

/-- Probability measures on `X`. -/
structure SHKMeasure (X : Type*) [MeasurableSpace X] where
  toProbabilityMeasure : ProbabilityMeasure X

/-- A probability measure, seen as a finite measure. -/
def SHKMeasure.toHKMeasure {X : Type*} [MeasurableSpace X] (μ : SHKMeasure X) : HKMeasure X :=
  ⟨μ.toProbabilityMeasure.toFiniteMeasure⟩

/-- The cone over `X`: the apex, or a point of `X` with a positive radius. -/
structure PhysicalCone (X : Type*) where
  raw : PUnit ⊕ (X × Set.Ioi (0 : ℝ))

namespace PhysicalCone

variable {X : Type*}

/-- The points of positive radius. -/
def positive (p : X × Set.Ioi (0 : ℝ)) : PhysicalCone X := ⟨Sum.inr p⟩

/-- The radius. It is zero at the apex. -/
def radius (p : PhysicalCone X) : ℝ := p.raw.elim (fun _ ↦ 0) (fun q ↦ q.2.1)

instance [MeasurableSpace X] : MeasurableSpace (PhysicalCone X) :=
  MeasurableSpace.comap raw inferInstance

/-- The squared cone distance `r² + s² - 2 r s cos (min (d x y) π)`. -/
noncomputable def costSq [Dist X] (p q : PhysicalCone X) : ℝ :=
  p.raw.elim (fun _ ↦ radius q ^ 2) (fun u ↦
    q.raw.elim (fun _ ↦ (u.2.1 : ℝ) ^ 2) (fun v ↦
      (u.2.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 -
        2 * u.2.1 * v.2.1 * Real.cos (min (dist u.1 v.1) Real.pi)))

/-- The squared cone distance as an extended nonnegative number. -/
noncomputable def cost [Dist X] (p q : PhysicalCone X) : ℝ≥0∞ :=
  ENNReal.ofReal (costSq p q)

end PhysicalCone

variable {X : Type*} [MeasurableSpace X]

/-- The homogeneous marginal: weight a measure on the cone by the squared radius and project it to `X`. -/
noncomputable def homogeneousMarginal (α : Measure (PhysicalCone X)) : Measure X :=
  ((α.comap PhysicalCone.positive).withDensity
    (fun p : X × Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (p.2.1 ^ 2))).map Prod.fst

/-- The two homogeneous marginals of a plan on pairs of cone points. -/
noncomputable def homogeneousMarginalAt (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : Measure X :=
  homogeneousMarginal ((α : Measure (PhysicalCone X × PhysicalCone X)).map
    (fun p ↦ if i = 0 then p.1 else p.2))

/-- A plan between `μ` and `ν`: its homogeneous marginals are `μ` and `ν`. -/
def AdmissiblePlan (μ ν : HKMeasure X)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : Prop :=
  homogeneousMarginalAt 0 α = (μ.toFiniteMeasure : Measure X) ∧
    homogeneousMarginalAt 1 α = (ν.toFiniteMeasure : Measure X)

/-- The cost of a plan. -/
noncomputable def conePlanCost [Dist X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : ℝ≥0∞ :=
  ∫⁻ p, PhysicalCone.cost p.1 p.2 ∂(α : Measure (PhysicalCone X × PhysicalCone X))

/-- The least cost of a plan between `μ` and `ν`. -/
noncomputable def hkCostInf [Dist X] (μ ν : HKMeasure X) : ℝ≥0∞ :=
  ⨅ α : {α : FiniteMeasure (PhysicalCone X × PhysicalCone X) // AdmissiblePlan μ ν α},
    conePlanCost α.1

/-- The Hellinger-Kantorovich distance. -/
noncomputable def hkDistance [Dist X] (μ ν : HKMeasure X) : ℝ :=
  Real.sqrt (hkCostInf μ ν).toReal

end EVIPaper

namespace EVIFlows

open EVIPaper

/-- The fact `2 ≤ 2`, which Mathlib needs to read the numeral `2`. It has no mathematical role: giving it a name makes Lean store the
definitions below in the same form in `Challenge.lean` and `Solution.lean`. -/
local instance (priority := high) two_atLeastTwo : Nat.AtLeastTwo 2 := ⟨le_rfl⟩

/-- The spherical Hellinger-Kantorovich distance: the angle whose chord is the `HK` distance, `HK² = 2 - 2 cos SHK`. -/
noncomputable def shkDistance {X : Type*} [MeasurableSpace X] [Dist X] (μ ν : SHKMeasure X) : ℝ :=
  Real.arccos (1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2)

/-! ## Energies -/

/-- The energy densities: `E` is convex on `[0,∞)`, continuous at zero, and `E 0 = 0`. -/
structure IsDensity (E : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Ici (0 : ℝ)) E
  map_zero : E 0 = 0
  continuousWithinAt_zero : ContinuousWithinAt E (Ici (0 : ℝ)) 0

/-- The slope at zero, `E'(0⁺) = inf E(c)/c`, which may be `-∞`. -/
noncomputable def slopeZero (E : ℝ → ℝ) : EReal := ⨅ c : Ioi (0 : ℝ), ((E c / c : ℝ) : EReal)

/-- The recession slope, `E'(∞) = sup E(c)/c`, which may be `+∞`. -/
noncomputable def slopeInf (E : ℝ → ℝ) : EReal := ⨆ c : Ioi (0 : ℝ), ((E c / c : ℝ) : EReal)

/-- Lebesgue measure on a subset of `ℝ^d`. -/
noncomputable def lebesgue {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Measure Ω :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val

/-- The density of the absolutely continuous part of `μ`. -/
noncomputable def density {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (μ : HKMeasure Ω) (x : Ω) : ℝ :=
  ((μ.toFiniteMeasure : Measure Ω).rnDeriv (lebesgue Ω) x).toReal

/-- The internal energy `∫ E(ρ) dx + E'(∞) · (singular mass)` of a finite measure with density `ρ`. The integral is written as the
difference of the integrals of the positive and the negative part. The second one is finite if `E'(0⁺) > -∞` or if `Ω` is
bounded, and one of these holds in every theorem below. In `EReal`, `∞ · 0 = 0`. -/
noncomputable def energy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (E : ℝ → ℝ) (μ : HKMeasure Ω) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (E (density μ x)) ∂lebesgue Ω : ℝ≥0∞) : EReal) -
      ((∫⁻ x, ENNReal.ofReal (-E (density μ x)) ∂lebesgue Ω : ℝ≥0∞) : EReal) +
    slopeInf E * (((μ.toFiniteMeasure : Measure Ω).singularPart (lebesgue Ω) univ : ℝ≥0∞) : EReal)

/-- The same energy on probability measures. -/
noncomputable def sphereEnergy {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (E : ℝ → ℝ) (ν : SHKMeasure Ω) : EReal :=
  energy E ν.toHKMeasure

/-- The convexity criterion of Liero, Mielke and Savaré (2023): `N(ρ,γ) = (ρ/γ)^d E(γ^(d+2)/ρ^d) - (λ/2) γ²` is convex on
`(0,∞)²`, and `(d-1) N` does not increase in `ρ`. -/
def LMSCondition (d : ℕ) (lam : ℝ) (E : ℝ → ℝ) : Prop :=
  let N : ℝ × ℝ → ℝ := fun z ↦ (z.1 / z.2) ^ d * E (z.2 ^ (d + 2) / z.1 ^ d) - lam / 2 * z.2 ^ 2
  ConvexOn ℝ (Ioi 0 ×ˢ Ioi 0) N ∧ ∀ γ : ℝ, 0 < γ → AntitoneOn (fun ρ : ℝ ↦ ((d : ℝ) - 1) * N (ρ, γ)) (Ioi 0)

/-! ## Geodesic convexity and flows, for a distance `D` on a type `M` -/

variable {M : Type*} (D : M → M → ℝ)

/-- A geodesic of constant speed, parametrized by `[0,1]`. -/
def IsGeodesic (γ : ℝ → M) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, D (γ s) (γ t) = |t - s| * D (γ 0) (γ 1)

/-- `φ` is `λ`-convex along the curve `γ`. The inequality is required where the two values on the right are finite. -/
def ConvexAlong (φ : M → EReal) (lam : ℝ) (γ : ℝ → M) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ (γ s) < ⊤ → φ (γ t) < ⊤ → ∀ θ ∈ Icc (0 : ℝ) 1,
    φ (γ ((1 - θ) * s + θ * t)) ≤ (((1 - θ) * (φ (γ s)).toReal + θ * (φ (γ t)).toReal
      - lam / 2 * θ * (1 - θ) * (t - s) ^ 2 * D (γ 0) (γ 1) ^ 2 : ℝ) : EReal)

/-- `λ`-convex along every geodesic between two points of finite energy. -/
def StronglyConvex (φ : M → EReal) (lam : ℝ) : Prop :=
  ∀ γ : ℝ → M, IsGeodesic D γ → φ (γ 0) < ⊤ → φ (γ 1) < ⊤ → ConvexAlong D φ lam γ

/-- `λ`-convex along at least one geodesic between any two points of finite energy. -/
def WeaklyConvex (φ : M → EReal) (lam : ℝ) : Prop :=
  ∀ x y : M, φ x < ⊤ → φ y < ⊤ → ∃ γ : ℝ → M, IsGeodesic D γ ∧ γ 0 = x ∧ γ 1 = y ∧ ConvexAlong D φ lam γ

/-- The curve `u` is continuous on the set `I` of times, for the distance `D`. -/
def ContinuousCurveOn (u : ℝ → M) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, Tendsto (fun s ↦ D (u s) (u t)) (𝓝[I] t) (𝓝 0)

/-- The integrated evolution variational inequality for the curve `u`, the observer `w` and the times `s ≤ t`. -/
def EVI (φ : M → EReal) (lam : ℝ) (u : ℝ → M) (w : M) (s t : ℝ) : Prop :=
  1 / 2 * D (u t) w ^ 2 - 1 / 2 * D (u s) w ^ 2
      + ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * D (u r) w ^ 2) ≤ (t - s) * (φ w).toReal

/-- `u` is an `EVI_λ` solution that starts at `x`: at positive times it is continuous, has finite and locally integrable energy
and satisfies the inequality for every observer of finite energy, and it converges to `x` as `t ↓ 0`. -/
structure IsSolution (φ : M → EReal) (lam : ℝ) (u : ℝ → M) (x : M) : Prop where
  finite : ∀ t : ℝ, 0 < t → φ (u t) < ⊤
  continuous : ContinuousCurveOn D u (Ioi 0)
  integrable : ∀ s t : ℝ, 0 < s → s ≤ t → IntervalIntegrable (fun r : ℝ ↦ (φ (u r)).toReal) volume s t
  evi : ∀ w : M, φ w < ⊤ → ∀ s t : ℝ, 0 < s → s < t → EVI D φ lam u w s t
  start : Tendsto (fun t ↦ D (u t) x) (𝓝[>] 0) (𝓝 0)

/-- `S` is the `EVI_λ` flow of `φ` from every initial point: a semigroup of solutions, each of them the only solution with its
initial point, with the contraction estimate. -/
structure IsFlow (φ : M → EReal) (lam : ℝ) (S : ℝ → M → M) : Prop where
  zero : ∀ x, S 0 x = x
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)
  solution : ∀ x, IsSolution D φ lam (fun t ↦ S t x) x
  unique : ∀ x u, IsSolution D φ lam u x → ∀ t : ℝ, 0 < t → u t = S t x
  contraction : ∀ x y, ∀ t : ℝ, 0 ≤ t → D (S t x) (S t y) ≤ Real.exp (-lam * t) * D x y

/-! ## The theorems -/

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Theorem 3.13.** Let `E'(0⁺)` be finite. If the energy is weakly `λ`-convex for `SHK`, then `E'` is bounded and
`λ ≤ 2 (E'(0⁺) - E'(∞))`. For `λ = 0` the energy density is linear. The paper's theorem assumes that `Ω` is convex and has diameter larger than
`π/2`. As its Appendix A says, the Lean proof needs neither. -/
theorem necessary_condition (hd : 0 < d) (hΩ : IsClosed Ω) (hint : (interior Ω).Nonempty) {E : ℝ → ℝ} (hE : IsDensity E)
    (h0 : slopeZero E ≠ ⊥) {lam : ℝ} (h : WeaklyConvex shkDistance (sphereEnergy (Ω := Ω) E) lam) :
    slopeInf E ≠ ⊤ ∧ lam ≤ 2 * ((slopeZero E).toReal - (slopeInf E).toReal) ∧
      (lam = 0 → ∀ c : ℝ, 0 ≤ c → E c = (slopeZero E).toReal * c) := by
  sorry

/-- **Theorem 3.16.** On a compact convex domain of diameter larger than `π/2` and for `0 < q < 1`, these are equivalent: `-∫ ρ^q`
is weakly `λ`-convex for `SHK` for some `λ`; it is strongly `0`-convex; `d = 1` and `1/3 ≤ q ≤ 1/2`, or `d = 2` and `q = 1/2`. -/
theorem rigidity (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    (hdiam : Real.pi / 2 < Metric.diam Ω) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    List.TFAE [∃ lam : ℝ, WeaklyConvex shkDistance (sphereEnergy (Ω := Ω) fun c ↦ -c ^ q) lam,
      StronglyConvex shkDistance (sphereEnergy (Ω := Ω) fun c ↦ -c ^ q) 0,
      (d = 1 ∧ 1 / 3 ≤ q ∧ q ≤ 1 / 2) ∨ (d = 2 ∧ q = 1 / 2)] := by
  sorry

/-- The energy density `E(c) = -c^((d-1)/d) f(c^(1/d))` of the complete Bernstein function `f(s) = β s + ∫ b s / (b + s) dm(b)`. -/
noncomputable def bernsteinDensity (d : ℕ) (β : ℝ) (m : Measure ℝ) (c : ℝ) : ℝ :=
  -c ^ (((d : ℝ) - 1) / d) * (β * c ^ (1 / (d : ℝ)) + ∫ b, b * c ^ (1 / (d : ℝ)) / (b + c ^ (1 / (d : ℝ))) ∂m)

/-- **Theorem 4.11, convexity.** Let `m` be a finite measure on `(0,∞)`. On every closed domain the energy is strongly convex with the
constant `-2 (β + m(0,∞))` for `HK` and with the constant `-2 m(0,∞)` for `SHK`. The function `f` is a complete Bernstein function
if `β ≥ 0`. The proof does not use the sign of `β`. -/
theorem bernstein_convex (hd : 0 < d) (hΩ : IsClosed Ω) (m : Measure ℝ) [IsFiniteMeasure m] (hm : ∀ᵐ b ∂m, 0 < b)
    (β : ℝ) :
    IsDensity (bernsteinDensity d β m) ∧
      StronglyConvex hkDistance (energy (Ω := Ω) (bernsteinDensity d β m)) (-2 * (β + m.real univ)) ∧
      StronglyConvex shkDistance (sphereEnergy (Ω := Ω) (bernsteinDensity d β m)) (-2 * m.real univ) := by
  sorry

/-- **Theorem 4.11, sharpness.** No larger constant is possible for `SHK`, even along one geodesic for each pair of points. The paper
states this for domains of diameter larger than `π/2`. Here it follows from `necessary_condition` for every closed domain. -/
theorem bernstein_sharp (hd : 0 < d) (hΩ : IsClosed Ω) (hint : (interior Ω).Nonempty) (m : Measure ℝ) [IsFiniteMeasure m]
    (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) {lam : ℝ}
    (h : WeaklyConvex shkDistance (sphereEnergy (Ω := Ω) (bernsteinDensity d β m)) lam) :
    lam ≤ -2 * m.real univ := by
  sorry

/-- **Theorem 6.1, existence, uniqueness and contraction.** Let `Ω` be closed and convex with nonempty interior, possibly unbounded.
If `E'(0⁺)` is finite and `E` satisfies the criterion with the constant `λ`, the energy has an `EVI_λ` flow for `HK` on all finite
measures. -/
theorem hk_flow (hΩ : IsClosed Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {E : ℝ → ℝ} (hE : IsDensity E)
    (h0 : slopeZero E ≠ ⊥) {lam : ℝ} (hLMS : LMSCondition d lam E) :
    ∃ S : ℝ → HKMeasure Ω → HKMeasure Ω, IsFlow hkDistance (energy E) lam S := by
  sorry

/-- **Theorem 7.1, existence, uniqueness and contraction.** If moreover `E'` is bounded, the energy has an `EVI` flow for `SHK` on all
probability measures, with the constant `Λ - 2 E'(∞)`. -/
theorem shk_flow (hΩ : IsClosed Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {E : ℝ → ℝ} (hE : IsDensity E)
    (h0 : slopeZero E ≠ ⊥) (hinf : slopeInf E ≠ ⊤) {Lam : ℝ} (hLMS : LMSCondition d Lam E) :
    ∃ S : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      IsFlow shkDistance (sphereEnergy E) (Lam - 2 * (slopeInf E).toReal) S := by
  sorry

/-- **Theorem 8.7 and Corollary 8.13.** Let `E(c) = ∑ αᵢ c^(pᵢ)` with `αᵢ > 0` and `pᵢ > 1`, let `P` be the largest exponent and
`A = P 2^(P+1)`. There is a semigroup `S` on all probability measures over `Ω`, bounded or unbounded, such that
* `S t` is continuous for each `t`, and so is each trajectory in time;
* the energy never increases along a trajectory, and it is finite at every positive time, with a bound by the energy of any `w` with
  `SHK(ν,w)² < 1/A`;
* once the energy is at most `c`, the trajectory satisfies the EVI with the constant `-A c` for all observers of energy at most `c`;
* a continuous curve from a measure of finite energy that satisfies these inequalities on one level is a trajectory of `S`. -/
theorem powers_flow {ι : Type*} [Fintype ι] [Nonempty ι] (hΩ : IsClosed Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    let P := Finset.univ.sup' Finset.univ_nonempty p
    let A := P * 2 ^ (P + 1)
    let φ : SHKMeasure Ω → EReal := sphereEnergy fun c ↦ ∑ i, α i * c ^ p i
    ∃ S : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ ν, S 0 ν = ν) ∧ (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ ν, S (t + s) ν = S t (S s ν)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ ν', shkDistance ν' ν < δ → shkDistance (S t ν') (S t ν) < ε) ∧
      (∀ ν, ContinuousCurveOn shkDistance (fun t ↦ S t ν) (Ici 0)) ∧
      (∀ ν, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν)) ∧
      (∀ ν, ∀ t : ℝ, 0 < t → φ (S t ν) < ⊤) ∧
      (∀ ν w, φ w < ⊤ → shkDistance ν w ^ 2 < 1 / A → ∀ t : ℝ, 0 < t →
        φ (S t ν) ≤ ((3 * (φ w).toReal + shkDistance ν w ^ 2 / t : ℝ) : EReal)) ∧
      (∀ ν, ∀ s c : ℝ, 0 ≤ s → φ (S s ν) ≤ (c : EReal) → ∀ w, φ w ≤ (c : EReal) → ∀ a b : ℝ, 0 ≤ a → a < b →
        EVI shkDistance φ (-(A * c)) (fun h ↦ S (s + h) ν) w a b) ∧
      ∀ (c : ℝ) (u : ℝ → SHKMeasure Ω), ContinuousCurveOn shkDistance u (Ici 0) → (∀ t : ℝ, 0 ≤ t → φ (u t) ≤ (c : EReal)) →
        (∀ w, φ w ≤ (c : EReal) → ∀ a b : ℝ, 0 ≤ a → a < b → EVI shkDistance φ (-(A * c)) u w a b) →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0) := by
  sorry

end EVIFlows
