module

public import EVIPaper.Inst.Sec3.SphericalNecessity
public import EVIPaper.Inst.Sec4.NegativePowerEnergy
public import EVIPaper.Inst.Sec4.InternalEnergy
public import EVIPaper.Sec4.BernsteinRegularity
public import EVIPaper.Inst.Sec6.ConvexHKTightFlow
public import EVIPaper.Inst.Sec7.ConvexSHKTightFlow
public import EVIPaper.Inst.Sec8.PowerEnergy

@[expose] public section

/-!
# The theorems of `Challenge.lean`, proved from the library `EVIPaper`

The definitions of measures, of the cone and of the distance `HK` are those of the library. `Challenge.lean` repeats them.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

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

/-- `S` is the `EVI_λ` flow of `φ` from every initial point: a semigroup of solutions, each of them at positive times the only
solution with its initial point, with the contraction estimate. -/
structure IsFlow (φ : M → EReal) (lam : ℝ) (S : ℝ → M → M) : Prop where
  zero : ∀ x, S 0 x = x
  semigroup : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)
  solution : ∀ x, IsSolution D φ lam (fun t ↦ S t x) x
  unique : ∀ x u, IsSolution D φ lam u x → ∀ t : ℝ, 0 < t → u t = S t x
  contraction : ∀ x y, ∀ t : ℝ, 0 ≤ t → D (S t x) (S t y) ≤ Real.exp (-lam * t) * D x y

/-! ## From the statement file to the library -/

section Bridge

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem isEnergyDensity {E : ℝ → ℝ} (h : IsDensity E) : Sec2.IsEnergyDensity E := ⟨h.1, h.2, h.3⟩

theorem energy_eq [SigmaFinite (lebesgue Ω)] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (μ : HKMeasure Ω)
    (hneg : energyNegative E (lebesgue Ω) μ ≠ ⊤) : energy E μ = relaxedEnergy E hE (lebesgue Ω) μ hneg := rfl

theorem slopeInf_congr {E F : ℝ → ℝ} (h : ∀ c, 0 ≤ c → E c = F c) : slopeInf E = slopeInf F :=
  iSup_congr fun c ↦ by rw [h c (le_of_lt c.2)]

theorem energy_congr {E F : ℝ → ℝ} (h : ∀ c, 0 ≤ c → E c = F c) (μ : HKMeasure Ω) : energy E μ = energy F μ := by
  have hd (x : Ω) : E (density μ x) = F (density μ x) := h _ ENNReal.toReal_nonneg
  simp only [energy, hd, slopeInf_congr h]

theorem isDensity_congr {E F : ℝ → ℝ} (h : ∀ c, 0 ≤ c → E c = F c) (hF : Sec2.IsEnergyDensity F) : IsDensity E where
  convexOn := hF.convexOn.congr fun c hc ↦ (h c hc).symm
  map_zero := (h 0 le_rfl).trans hF.map_zero
  continuousWithinAt_zero := hF.continuousWithinAt_zero.congr (fun c hc ↦ h c hc) (h 0 le_rfl)

variable {M : Type*} [PseudoMetricSpace M] {φ : M → EReal} {lam : ℝ}

theorem weakly_iff : WeaklyConvex (fun x y : M ↦ dist x y) φ lam ↔ Sec2.WeaklyGeodesicallyConvex φ lam := by
  constructor
  · intro h x hx y hy
    obtain ⟨γ, hγ, h0, h1, hc⟩ := h x y hx hy
    exact ⟨γ, ⟨⟨hγ⟩, h0, h1⟩, hc⟩
  · intro h x y hx hy
    obtain ⟨γ, ⟨hγ, h0, h1⟩, hc⟩ := h x hx y hy
    exact ⟨γ, hγ.dist_eq, h0, h1, hc⟩

theorem strongly_iff : StronglyConvex (fun x y : M ↦ dist x y) φ lam ↔ Sec2.StronglyGeodesicallyConvex φ lam :=
  ⟨fun h γ hγ h0 h1 ↦ h γ hγ.dist_eq h0 h1, fun h γ hγ h0 h1 ↦ h γ ⟨hγ⟩ h0 h1⟩

theorem continuousCurveOn_iff {u : ℝ → M} {I : Set ℝ} : ContinuousCurveOn (fun x y : M ↦ dist x y) u I ↔ ContinuousOn u I :=
  forall₂_congr fun _ _ ↦ tendsto_iff_dist_tendsto_zero.symm

theorem isSolution_iff {u : ℝ → M} {x : M} :
    IsSolution (fun x y : M ↦ dist x y) φ lam u x ↔ Sec2.IsEVISolution φ lam u ∧ Sec2.StartsAt u x := by
  constructor
  · intro h
    exact ⟨⟨h.finite, continuousCurveOn_iff.1 h.continuous, h.integrable, h.evi, subset_rfl⟩,
      tendsto_iff_dist_tendsto_zero.2 h.start⟩
  · rintro ⟨h, hx⟩
    exact ⟨h.mem_dom, continuousCurveOn_iff.2 h.continuousOn, h.intervalIntegrable, h.evi, tendsto_iff_dist_tendsto_zero.1 hx⟩

theorem isFlow_of {S : ℝ → M → M} (h : Sec2.IsEVIFlow φ lam univ S)
    (hu : ∀ x u, Sec2.IsEVISolution φ lam u → Sec2.StartsAt u x → ∀ t : ℝ, 0 < t → u t = S t x)
    (hc : ∀ x y, ∀ t : ℝ, 0 ≤ t → dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y) :
    IsFlow (fun x y : M ↦ dist x y) φ lam S where
  zero x := h.map_zero x (mem_univ x)
  semigroup s t hs ht x := h.semigroup s t hs ht x (mem_univ x)
  solution x := isSolution_iff.2 ⟨h.solution x (mem_univ x), h.startsAt x (mem_univ x)⟩
  unique x u hx := hu x u (isSolution_iff.1 hx).1 (isSolution_iff.1 hx).2
  contraction := hc

end Bridge

/-! ## The theorems -/

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- **Theorem 3.13.** Let `d ≥ 1`, let `Ω ⊆ ℝ^d` be closed with nonempty interior, and let `E` be an energy density with finite `E'(0⁺)`.
If the energy is weakly `λ`-convex for `SHK`, then `E'` is bounded and `λ ≤ 2 (E'(0⁺) - E'(∞))`. For `λ = 0` the density `E` is linear on `[0,∞)`.
The paper's theorem also assumes that `Ω` is convex and has diameter larger than `π/2`. As its Appendix A says, the Lean proof needs neither. -/
theorem necessary_condition (hd : 0 < d) (hΩ : IsClosed Ω) (hint : (interior Ω).Nonempty) {E : ℝ → ℝ} (hE : IsDensity E)
    (h0 : slopeZero E ≠ ⊥) {lam : ℝ} (h : WeaklyConvex shkDistance (sphereEnergy (Ω := Ω) E) lam) :
    slopeInf E ≠ ⊤ ∧ lam ≤ 2 * ((slopeZero E).toReal - (slopeInf E).toReal) ∧
      (lam = 0 → ∀ c : ℝ, 0 ≤ c → E c = (slopeZero E).toReal * c) := by
  have := hΩ.completeSpace_coe
  have : SigmaFinite (lebesgue Ω) := sigmaFinite_subdomainReference hΩ.measurableSet volume
  have key := SHKMeasure.necessary_on_closed_domain volume hΩ hint
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hd) (isEnergyDensity hE) h0 lam (weakly_iff.1 h)
  exact ⟨key.1.ne, key.2.1, key.2.2.2⟩

/-- **Theorem 3.16.** Let `Ω ⊆ ℝ^d` be compact and convex with nonempty interior and diameter larger than `π/2`, and `0 < q < 1`. Equivalent are:
`-∫ ρ^q` is weakly `λ`-convex for `SHK` for some `λ`; it is strongly `0`-convex; `d = 1` and `1/3 ≤ q ≤ 1/2`, or `d = 2` and `q = 1/2`. -/
theorem rigidity (hΩ : IsCompact Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty)
    (hdiam : Real.pi / 2 < Metric.diam Ω) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    List.TFAE [∃ lam : ℝ, WeaklyConvex shkDistance (sphereEnergy (Ω := Ω) fun c ↦ -c ^ q) lam,
      StronglyConvex shkDistance (sphereEnergy (Ω := Ω) fun c ↦ -c ^ q) 0,
      (d = 1 ∧ 1 / 3 ≤ q ∧ q ≤ 1 / 2) ∨ (d = 2 ∧ q = 1 / 2)] := by
  have := hΩ.isClosed.completeSpace_coe
  have : IsFiniteMeasure (lebesgue Ω) := finiteMeasure_comap_compact volume hΩ
  have key := Sec4.Rigidity.tr_rigidity_on_measures volume hΩ hconv hint hdiam hq hq'
  have he : (sphereEnergy (Ω := Ω) fun c ↦ -c ^ q) =
      fun p : SHKMeasure Ω ↦ (Sec4.negPowerEnergy (lebesgue Ω) q p.toHKMeasure : EReal) :=
    funext fun p ↦ (Sec4.negPowerEnergy_eq_relaxedEnergy (lebesgue Ω) hq hq' p.toHKMeasure).symm
  rw [he]
  have h1 : (∃ lam : ℝ, WeaklyConvex shkDistance (fun p : SHKMeasure Ω ↦
      (Sec4.negPowerEnergy (lebesgue Ω) q p.toHKMeasure : EReal)) lam) ↔ _ := exists_congr fun _ ↦ weakly_iff
  have h2 : StronglyConvex shkDistance (fun p : SHKMeasure Ω ↦
      (Sec4.negPowerEnergy (lebesgue Ω) q p.toHKMeasure : EReal)) 0 ↔ _ := strongly_iff
  rw [h1, h2]
  simp only [Sec4.QRange, finrank_euclideanSpace, Fintype.card_fin] at key
  exact key

/-- The energy density `E(c) = -c^((d-1)/d) f(c^(1/d))` of the function `f(s) = β s + ∫ b s / (b + s) dm(b)`. If `β ≥ 0` and `m` is a finite
measure on `(0,∞)`, then `f` is a complete Bernstein function. -/
noncomputable def bernsteinDensity (d : ℕ) (β : ℝ) (m : Measure ℝ) (c : ℝ) : ℝ :=
  -c ^ (((d : ℝ) - 1) / d) * (β * c ^ (1 / (d : ℝ)) + ∫ b, b * c ^ (1 / (d : ℝ)) / (b + c ^ (1 / (d : ℝ))) ∂m)

/-- The density of the statement file agrees with that of the library on `[0,∞)`. -/
theorem bernsteinDensity_eq {d : ℕ} (hd : 0 < d) {m : Measure ℝ} [IsFiniteMeasure m] (hm : ∀ᵐ b ∂m, 0 < b) (β c : ℝ)
    (hc : 0 ≤ c) : bernsteinDensity d β m c = Sec4.bernstein d β m c :=
  (Sec4.bernstein_eq_profile hd.ne' hm β hc).symm

/-- **Theorem 4.11, convexity.** Let `d ≥ 1`, let `m` be a finite measure on `(0,∞)`, and let `β` be any real number. The function above is an
energy density. On every closed domain its energy is strongly convex with the constant `-2 (β + m(0,∞))` for `HK` and with the constant
`-2 m(0,∞)` for `SHK`. -/
theorem bernstein_convex (hd : 0 < d) (hΩ : IsClosed Ω) (m : Measure ℝ) [IsFiniteMeasure m] (hm : ∀ᵐ b ∂m, 0 < b)
    (β : ℝ) :
    IsDensity (bernsteinDensity d β m) ∧
      StronglyConvex hkDistance (energy (Ω := Ω) (bernsteinDensity d β m)) (-2 * (β + m.real univ)) ∧
      StronglyConvex shkDistance (sphereEnergy (Ω := Ω) (bernsteinDensity d β m)) (-2 * m.real univ) := by
  have := hΩ.completeSpace_coe
  have : SigmaFinite (lebesgue Ω) := sigmaFinite_subdomainReference hΩ.measurableSet volume
  have he := bernsteinDensity_eq hd hm β
  have hF := Sec4.isEnergyDensity_bernstein hd.ne' hm β
  have key := Sec4.ex_bernstein_relaxedEnergy (volume : Measure (EuclideanSpace ℝ (Fin d))) hΩ
    (by simpa only [finrank_euclideanSpace, Fintype.card_fin] using hd) m hm β
  simp only [finrank_euclideanSpace, Fintype.card_fin] at key
  refine ⟨isDensity_congr he hF, ?_, ?_⟩
  · rw [show energy (Ω := Ω) (bernsteinDensity d β m) = energy (Sec4.bernstein d β m) from funext (energy_congr he)]
    exact strongly_iff.2 key.1
  · rw [show sphereEnergy (Ω := Ω) (bernsteinDensity d β m) = sphereEnergy (Sec4.bernstein d β m) from
      funext fun ν ↦ energy_congr he ν.toHKMeasure]
    exact strongly_iff.2 key.2

/-- **Theorem 4.11, sharpness.** Let `d ≥ 1`, and let `Ω` be closed with nonempty interior. If the energy above is weakly `λ`-convex for `SHK`,
then `λ ≤ -2 m(0,∞)`. The paper states this for convex domains of diameter larger than `π/2`. `necessary_condition` needs neither. -/
theorem bernstein_sharp (hd : 0 < d) (hΩ : IsClosed Ω) (hint : (interior Ω).Nonempty) (m : Measure ℝ) [IsFiniteMeasure m]
    (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) {lam : ℝ}
    (h : WeaklyConvex shkDistance (sphereEnergy (Ω := Ω) (bernsteinDensity d β m)) lam) :
    lam ≤ -2 * m.real univ := by
  have hF := Sec4.isEnergyDensity_bernstein hd.ne' hm β
  have h0 : slopeZero (Sec4.bernstein d β m) = ((-(β + m.real univ) : ℝ) : EReal) := Sec4.slopeZero_bernstein hd.ne' hm β
  have h1 : slopeInf (Sec4.bernstein d β m) = ((-β : ℝ) : EReal) := Sec4.slopeInf_bernstein hd.ne' hm β
  rw [show sphereEnergy (Ω := Ω) (bernsteinDensity d β m) = sphereEnergy (Sec4.bernstein d β m) from
    funext fun ν ↦ energy_congr (bernsteinDensity_eq hd hm β) ν.toHKMeasure] at h
  have key := (necessary_condition hd hΩ hint (isDensity_congr (fun _ _ ↦ rfl) hF)
    (h0.trans_ne (EReal.coe_ne_bot _)) h).2.1
  rw [h0, h1, EReal.toReal_coe, EReal.toReal_coe] at key
  linarith

/-- **Theorem 6.1, existence, uniqueness and contraction.** Let `Ω` be closed and convex with nonempty interior, possibly unbounded.
If the energy density `E` has a finite `E'(0⁺)` and satisfies the criterion with the constant `λ`, the energy has an `EVI_λ` flow for `HK` on all
finite measures. -/
theorem hk_flow (hΩ : IsClosed Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {E : ℝ → ℝ} (hE : IsDensity E)
    (h0 : slopeZero E ≠ ⊥) {lam : ℝ} (hLMS : LMSCondition d lam E) :
    ∃ S : ℝ → HKMeasure Ω → HKMeasure Ω, IsFlow hkDistance (energy E) lam S := by
  have := hΩ
  have := hΩ.completeSpace_coe
  have he : (((slopeZero E).toReal : ℝ) : EReal) ≤ Sec2.slopeZero E := EReal.coe_toReal_le h0
  obtain ⟨S, hS, hu, hc, -⟩ := Sec6.hk_main_euclidean (Ω := Ω) volume hconv hint (isEnergyDensity hE) he
    (lam := lam) (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hLMS)
  exact ⟨S, isFlow_of hS hu hc⟩

/-- **Theorem 7.1, existence and uniqueness, with the contraction that follows from the `EVI`.** Let `Ω` be as in Theorem 6.1. If the energy
density `E` has a bounded derivative and satisfies the criterion with the constant `Λ`, the energy has an `EVI` flow for `SHK` on all
probability measures, with the constant `Λ - 2 E'(∞)`. -/
theorem shk_flow (hΩ : IsClosed Ω) (hconv : Convex ℝ Ω) (hint : (interior Ω).Nonempty) {E : ℝ → ℝ} (hE : IsDensity E)
    (h0 : slopeZero E ≠ ⊥) (hinf : slopeInf E ≠ ⊤) {Lam : ℝ} (hLMS : LMSCondition d Lam E) :
    ∃ S : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      IsFlow shkDistance (sphereEnergy E) (Lam - 2 * (slopeInf E).toReal) S := by
  have := hΩ
  have := hΩ.completeSpace_coe
  have he : (((slopeZero E).toReal : ℝ) : EReal) ≤ Sec2.slopeZero E := EReal.coe_toReal_le h0
  have hL : Sec2.slopeInf E ≤ (((slopeInf E).toReal : ℝ) : EReal) := EReal.le_coe_toReal hinf
  obtain ⟨S, hS, hu, hc, -⟩ := Sec7.shk_main_euclidean (Ω := Ω) volume hconv hint (isEnergyDensity hE) he hL
    (Λ := Lam) (by rw [finrank_euclideanSpace, Fintype.card_fin]; exact hLMS)
  exact ⟨S, isFlow_of hS hu hc⟩

/-- **Theorem 8.7 and Corollary 8.13.** Let `E(c) = ∑ αᵢ c^(pᵢ)` with `αᵢ > 0` and `pᵢ > 1`, let `P` be the largest exponent and `A = P 2^(P+1)`.
Let `Ω` be closed and convex with nonempty interior in `ℝ^d`, bounded or not. There is a semigroup `S` on all probability measures over `Ω` with:
* `S t` is continuous for each `t`, and so is each trajectory in time;
* the energy never increases along a trajectory, and it is finite at every positive time: `φ(S t ν) ≤ 3 φ(w) + SHK(ν,w)²/t` for
  every `t > 0` and every `w` of finite energy with `SHK(ν,w)² < 1/A`;
* once the energy is at most `c`, the trajectory satisfies the EVI with the constant `-A c` for all observers of energy at most `c`;
* a continuous curve whose energy is at most `c` at all times and that satisfies these inequalities for this `c` is a trajectory of `S`. -/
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
  intro P A φ
  have := hΩ
  have := hΩ.completeSpace_coe
  have : SigmaFinite (lebesgue Ω) := sigmaFinite_subdomainReference hΩ.measurableSet volume
  obtain ⟨S, F, hS, hF, hcont, -, hbound, hshift⟩ := Sec8.sub_powers_measure_data (Ω := Ω) hconv hint hα hp
  obtain ⟨S', -, -, -, hdecr, -, hbase, -, hS', -⟩ := Sec8.sub_powers_unbdd_euclidean (Ω := Ω) volume hconv hint
    (fun i ↦ (hα i).le) hp ⟨Classical.arbitrary ι, hα _⟩ (P := P) fun i ↦ Finset.le_sup' p (Finset.mem_univ i)
  have hnn (ν : SHKMeasure Ω) : 0 ≤ φ ν :=
    Sec8.powerRelaxedEnergy_nonneg (lebesgue Ω) (fun i ↦ (hα i).le) (fun i ↦ (hp i).le) ν.toHKMeasure
  have hlam {c : ℝ} (hc : 0 ≤ c) : Sec8.powerLam P c = -(A * c) := Sec8.powerLam_of_nonneg P hc
  refine ⟨F, fun ν ↦ hF.zero ν (mem_univ ν), fun s t hs ht ν ↦ hF.semigroup ν (mem_univ ν) s hs t ht, ?_, ?_,
    ?_, fun ν t ht ↦ hF.enters ν (mem_univ ν) t ht, fun ν w hw hd t ht ↦ hbound ν w hw hd t ht, ?_, ?_⟩
  · intro t ht ν ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 (hcont t ht).1 ν ε hε
    exact ⟨δ, hδ, fun ν' h' ↦ h ν' h'⟩
  · exact fun ν ↦ continuousCurveOn_iff.2 (hF.continuous_time ν (mem_univ ν))
  · intro ν a b ha hab
    by_cases hν : φ (F a ν) < ⊤
    · have h1 : F b ν = S (b - a) (F a ν) := by
        rw [← hF.agrees (F a ν) hν (b - a) (sub_nonneg.2 hab), ← hF.semigroup ν (mem_univ ν) a ha (b - a) (sub_nonneg.2 hab),
          sub_add_cancel]
      have h2 := hdecr (F a ν) hν 0 (b - a) le_rfl (sub_nonneg.2 hab)
      rw [← hS' S hS (F a ν) hν 0 le_rfl, ← hS' S hS (F a ν) hν (b - a) (sub_nonneg.2 hab)] at h2
      rw [h1]
      exact h2.trans_eq (congrArg φ (hS (F a ν) hν).1)
    · exact le_top.trans_eq (not_lt_top_iff.1 hν).symm
  · intro ν s c hs hνc w hw a b ha hab
    rcases hs.eq_or_lt with rfl | hs
    · have h0 : F 0 ν = ν := hF.zero ν (mem_univ ν)
      rw [h0] at hνc
      have hν : ν ∈ Sec2.dom φ := lt_of_le_of_lt hνc (EReal.coe_lt_top c)
      have hc : 0 ≤ c := EReal.coe_nonneg.1 ((hnn ν).trans hνc)
      have hS0 : φ (S 0 ν) ≤ (c : EReal) := by rw [(hS ν hν).1]; exact hνc
      have h := (hS ν hν).2.evi c hS0 w hw a b ha hab
      rw [hlam hc] at h
      have he : ∀ r, 0 ≤ r → F (0 + r) ν = S r ν := fun r hr ↦ by rw [zero_add]; exact hF.agrees ν hν r hr
      have hint' : (∫ r in a..b, ((φ (F (0 + r) ν)).toReal + -(A * c) / 2 * shkDistance (F (0 + r) ν) w ^ 2)) =
          ∫ r in a..b, ((φ (S r ν)).toReal + -(A * c) / 2 * shkDistance (S r ν) w ^ 2) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hab.le] at hr
          simp only [he r (ha.trans hr.1)]
      unfold EVI
      beta_reduce
      rw [hint', he a ha, he b (ha.trans hab.le)]
      exact h
    · exact hshift ν s hs c hνc w hw a b ha hab
  · intro c u hu huc hevi t ht
    have h0 : u 0 ∈ Sec2.dom φ := lt_of_le_of_lt (huc 0 le_rfl) (EReal.coe_lt_top c)
    have hc : 0 ≤ c := EReal.coe_nonneg.1 ((hnn (u 0)).trans (huc 0 le_rfl))
    have hb : Sec8.IsBaseSolution φ c (Sec8.powerLam P c) u := by
      refine ⟨continuousCurveOn_iff.1 hu, huc, ?_⟩
      rw [hlam hc]
      exact hevi
    rw [hbase c u hb t ht, hF.agrees (u 0) h0 t ht, hS' S hS (u 0) h0 t ht]

end EVIFlows
