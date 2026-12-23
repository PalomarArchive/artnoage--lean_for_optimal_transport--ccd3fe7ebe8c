# Convex energies and EVI flows in Hellinger–Kantorovich geometry: Lean 4 proofs

The Hellinger–Kantorovich distance `HK` compares finite measures on a closed domain $\Omega\subset\mathbb R^d$ by combining optimal transport with creation and annihilation of mass. On the probability measures it induces the spherical distance `SHK`. Under suitable assumptions, geodesic $\lambda$-convexity of an internal energy $\int_\Omega E(\rho)\,dx$ gives a well-behaved gradient flow, described by an evolution variational inequality (EVI). Throughout, $E$ is convex on $[0,\infty)$ and continuous at zero, with $E(0)=0$. A singular part of the measure counts with the weight $E'(\infty)$.

This branch proves seven theorems from the paper *Convex energies and EVI flows in Hellinger–Kantorovich geometry* ([arXiv:2611.40057](https://arxiv.org/abs/2611.40057)). They answer two questions. Which internal energies are $\lambda$-convex for `SHK`? Do the flows exist on unbounded domains?

## The theorems

All theorems except `bernstein_convex` require that $\Omega$ has nonempty interior in $\mathbb R^d$, as the paper does. Without it Lebesgue measure on $\Omega$ can vanish, and the statements can fail. The first, third and fourth theorem require $d\ge1$. "Weakly" convex means convex along at least one geodesic between any two measures of finite energy, and "strongly" convex means along every one.

| Lean name (namespace `EVIFlows`) | Paper | Statement |
| --- | --- | --- |
| `necessary_condition` | Theorem 3.13 | Let $\Omega$ be closed with nonempty interior, and $d\ge1$. If $E'(0^+)$ is finite and the energy is weakly $\lambda$-convex for `SHK`, then $E'$ is bounded and $\lambda\le2(E'(0^+)-E'(\infty))$. |
| `rigidity` | Theorem 3.16 | On a compact convex domain with nonempty interior and diameter larger than $\pi/2$, and for $0<q<1$, the energy $-\int\rho^q$ is weakly $\lambda$-convex for `SHK` for some $\lambda$ exactly if $d=1$ and $\frac13\le q\le\frac12$, or $d=2$ and $q=\frac12$. In these cases it is strongly $0$-convex. |
| `bernstein_convex` | Theorem 4.11 | Let $m$ be a finite measure on $(0,\infty)$ with total mass $\lvert m\rvert$, and $\beta\in\mathbb R$. Then $E(c)=-c^{(d-1)/d}f(c^{1/d})$ with $f(s)=\beta s+\int\frac{bs}{b+s}\,dm(b)$ gives strongly semiconvex energies on every closed domain in every dimension $d\ge1$, with constant $-2(\beta+\lvert m\rvert)$ for `HK` and $-2\lvert m\rvert$ for `SHK`. |
| `bernstein_sharp` | Theorem 4.11 | Let $\Omega$ be closed with nonempty interior, and $d\ge1$. If the same energy is weakly $\lambda$-convex for `SHK`, then $\lambda\le-2\lvert m\rvert$. |
| `hk_flow` | Theorem 6.1 | On closed convex domains with nonempty interior, bounded or not, the EVI flow for `HK` exists from every finite measure if $E'(0^+)$ is finite and $E$ satisfies the convexity criterion of Liero, Mielke and Savaré with the constant $\lambda$. It is unique and contracts at the rate $\lambda$. |
| `shk_flow` | Theorem 7.1 | The same for `SHK` from every probability measure, if moreover $E'$ is bounded. The rate is $\Lambda-2E'(\infty)$ if the criterion holds with $\Lambda$. |
| `powers_flow` | Theorem 8.7, Corollary 8.13 | Let $E(c)=\sum\alpha_ic^{p_i}$ with $\alpha_i>0$ and $p_i>1$. On closed convex domains with nonempty interior, bounded or not, there is a continuous semigroup on all probability measures that satisfies an EVI on each energy sublevel. By `necessary_condition`, these energies are not weakly $\lambda$-convex for `SHK` for any $\lambda$ on such a domain if $d\ge1$. |

[`Challenge.lean`](Challenge.lean) has all definitions and the exact statements. It imports only Mathlib. [`Solution.lean`](Solution.lean) proves the same statements from the library [`EVIPaper`](EVIPaper).

## What was known

| Part | Status |
| --- | --- |
| Flows on compact convex domains (`hk_flow` and `shk_flow` for bounded $\Omega$) | Known: [Laschos and Mielke](https://arxiv.org/abs/2207.09815). Proved again here. Four steps of the earlier proof needed a correction, see Section 5 of the paper. |
| Convexity of $-\int\rho^q$ in the listed cases (one direction of `rigidity`) | Known: Laschos and Mielke, Proposition A.1. The paper adds that there are no other cases on compact convex domains with nonempty interior and diameter larger than $\pi/2$. |
| Which energies are $\lambda$-convex for `HK` | Known: [Liero, Mielke and Savaré](https://arxiv.org/abs/2208.14299), Theorems 7.2 and 7.5. The library proves that their criterion implies convexity. `hk_flow` and `shk_flow` have it as a hypothesis on $E$. |
| Uniqueness and contraction for a given EVI flow | Known: [Muratori and Savaré](https://arxiv.org/abs/1810.03939). Proved again here. |
| EVI on energy sublevels | The notion is known: [Liero, Mielke, Tse and Zhu](https://arxiv.org/abs/2504.20400), [Mielke and Sumners](https://arxiv.org/abs/2605.10463). A theory for the spherical Hellinger distance by Mielke, Savaré and Tse is announced. We have not seen it. |

The other parts are results of the paper. This branch makes no further claim of priority.

## Differences from the paper

* The paper defines `HK` by the logarithmic entropy-transport problem. `Challenge.lean` uses plans on the cone over $\Omega$. The library proves that the two agree ([`LETValue.lean`](EVIPaper/Found/E/LETValue.lean)).
* `necessary_condition` and `bernstein_sharp` hold on every closed domain with nonempty interior, for $d\ge1$. The paper's theorems assume a convex domain of diameter larger than $\pi/2$. In `bernstein_convex` and `bernstein_sharp` the number $\beta$ may be negative.
* Theorems 6.1, 7.1 and 8.7 also say that the flows are limits of flows on bounded domains, with rates, and Theorem 8.7 treats the minimizing movement scheme. These parts are proved in the library but are not among the seven statements. Corollary 8.13 also gives an $L^P$ density at positive times. `powers_flow` does not state this separately: it follows from the finite energy.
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
