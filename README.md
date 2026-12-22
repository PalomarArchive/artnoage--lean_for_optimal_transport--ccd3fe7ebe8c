# Convex energies and EVI flows in Hellinger–Kantorovich geometry: Lean 4 proofs

The Hellinger–Kantorovich distance `HK` compares finite measures on a closed convex domain $\Omega\subset\mathbb R^d$ by combining optimal transport with creation and annihilation of mass. On the probability measures it induces the spherical distance `SHK`. An internal energy $\int_\Omega E(\rho)\,dx$ has a well-behaved gradient flow if it is geodesically $\lambda$-convex. The flow is then described by an evolution variational inequality (EVI).

This branch proves seven theorems from the paper *Convex energies and EVI flows in Hellinger–Kantorovich geometry* ([arXiv:2611.40057](https://arxiv.org/abs/2611.40057)). They answer two questions. Which internal energies are $\lambda$-convex for `SHK`? Do the flows exist on unbounded domains?

## The theorems

| Lean name (namespace `EVIFlows`) | Paper | Statement |
| --- | --- | --- |
| `necessary_condition` | Theorem 3.13 | If $E'(0^+)$ is finite and the energy is $\lambda$-convex for `SHK`, then $E'$ is bounded and $\lambda\le2(E'(0^+)-E'(\infty))$. |
| `rigidity` | Theorem 3.16 | On a compact convex domain of diameter larger than $\pi/2$ and for $0<q<1$, the energy $-\int\rho^q$ is $\lambda$-convex for `SHK` for some $\lambda$ exactly if $d=1$ and $\frac13\le q\le\frac12$, or $d=2$ and $q=\frac12$. |
| `bernstein_convex` | Theorem 4.11 | $E(c)=-c^{(d-1)/d}f(c^{1/d})$ with $f(s)=\beta s+\int\frac{bs}{b+s}\,dm(b)$ gives convex energies in every dimension, with constant $-2(\beta+\lvert m\rvert)$ for `HK` and $-2\lvert m\rvert$ for `SHK`. |
| `bernstein_sharp` | Theorem 4.11 | The constant for `SHK` cannot be improved. |
| `hk_flow` | Theorem 6.1 | On closed convex domains, bounded or not, the EVI flow for `HK` exists from every finite measure if $E'(0^+)$ is finite and $E$ satisfies the convexity criterion of Liero, Mielke and Savaré. It is unique and contracts at the rate $\lambda$. |
| `shk_flow` | Theorem 7.1 | The same for `SHK` from every probability measure, if moreover $E'$ is bounded. |
| `powers_flow` | Theorem 8.7, Corollary 8.13 | Sums of powers with exponents above one are not $\lambda$-convex for `SHK`. They still have a continuous semigroup on all probability measures that satisfies an EVI on each energy sublevel. |

[`Challenge.lean`](Challenge.lean) has all definitions and the exact statements. It imports only Mathlib. [`Solution.lean`](Solution.lean) proves the same statements from the library [`EVIPaper`](EVIPaper).

## What was known

| Part | Status |
| --- | --- |
| Flows on compact convex domains (`hk_flow` and `shk_flow` for bounded $\Omega$) | Known: [Laschos and Mielke](https://arxiv.org/abs/2207.09815). Proved again here. Four steps of the earlier proof needed a correction, see Section 5 of the paper. |
| Convexity of $-\int\rho^q$ in the listed cases (one direction of `rigidity`) | Known: Laschos and Mielke, Proposition A.1. The paper adds that there are no other cases on large domains. |
| Which energies are $\lambda$-convex for `HK` | Known: [Liero, Mielke and Savaré](https://arxiv.org/abs/2208.14299), Theorems 7.2 and 7.5. The library proves their criterion. `hk_flow` and `shk_flow` have it as a hypothesis on $E$. |
| Uniqueness and contraction for a given EVI flow | Known: [Muratori and Savaré](https://arxiv.org/abs/1810.03939). Proved again here. |
| EVI on energy sublevels | The notion is known: [Liero, Mielke, Tse and Zhu](https://arxiv.org/abs/2504.20400), [Mielke and Sumners](https://arxiv.org/abs/2605.10463). A theory for the spherical Hellinger distance by Mielke, Savaré and Tse is announced. We have not seen it. |

The other parts are results of the paper. This branch makes no further claim of priority.

## Differences from the paper

* The paper defines `HK` by the logarithmic entropy-transport problem. `Challenge.lean` uses plans on the cone over $\Omega$. The library proves that the two agree ([`LETValue.lean`](EVIPaper/Found/E/LETValue.lean)).
* `necessary_condition` and `bernstein_sharp` hold on every closed domain with nonempty interior, for $d\ge1$. The paper's theorems assume a convex domain of diameter larger than $\pi/2$. In `bernstein_convex` and `bernstein_sharp` the number $\beta$ may be negative.
* Theorems 6.1, 7.1 and 8.7 also say that the flows are limits of flows on bounded domains, with rates, and Theorem 8.7 treats the minimizing movement scheme. Corollary 8.13 also gives an $L^P$ density at positive times. These parts are proved in the library but are not among the seven statements.
* The formulas for the derivative of $E$ in Theorem 4.11 are not among the statements either.

## Check it

Lean 4.35.0 and Mathlib v4.35.0 are pinned. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
echo 'import Solution
#print axioms EVIFlows.powers_flow' > /tmp/ax.lean && lake env lean /tmp/ax.lean
```

The only `sorry`s are the seven in `Challenge.lean`. The proofs depend on `propext`, `Classical.choice` and `Quot.sound`.

## About this branch

`EVIPaper` contains here only the 525 modules that the seven theorems need. They are unchanged. The [`main`](https://github.com/artnoage/lean_for_optimal_transport) branch has the whole library, the source of the paper and further projects.

## How it was made

Author: Vaios Laschos. The proofs and the Lean code were produced by three AI assistants, Claude (Anthropic), Codex (OpenAI) and Gemini (Google), working under his direction and checking one another. He chose the questions, decided what goes into the paper, read the proofs and takes responsibility for the results. No independent human expert has reviewed the formalization. The licence is [CC0 1.0](LICENSE).
