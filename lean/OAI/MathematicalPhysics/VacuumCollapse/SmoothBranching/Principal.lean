module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TipEnds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalConclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureStatement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews

/-!
# Principal theorems: statements

Theorems A (full visibility and smooth passage), B (incoming radiation;
same Cauchy family as A), C (smooth passage through the whole horizon).

## Conventions

* For `Data` d=(h,k), `WideOpen j` refers to the relative weighted topology
  in Theorem A (in particular, the set consists of smooth vacuum data).
  See `Launch.Wide` and `Launch.WideNorm`.
* We model M by an open subset M in an ambient smooth manifold N with
  a metric g, with data surface marked by σ : ℝ³ → N. `HasDev ... d`
  means there is a maximal globally hyperbolic development of d, with
  indicated properties. Like the manuscript we can think of it as *the*
  development. `Lor.MG` requires the universal property for competitors,
  not just maximality against further extension; the marked development
  is unique up to unique isometry. See `Causal.Dev`.
* The regions for the passages and the completion at future null infinity
  are modeled in this same manifold. In particular, our sky has the round
  Bondi frame and last cut specified in A; see `Causal.Sky.API` and
  `Causal.Sky.Frame` for precise definitions with low regularity.
* `FutureConclusion`, in contrast, quantifies over other manifolds. See
  `Future.Statement`. “Common open set of full measure”: one such set
  crosses the retained panels of the smooth passage; another such set
  distinguishes the continuum many possible futures. One can take their
  intersection (`Typical.inter`); in particular in C one uses observers
  which cross smooth panels of the creased horizon.
* `NewsConclusion u` states that there is a nonempty open set of smooth
  Schwartz incoming news (openness as in Theorem B). For each such news
  field there is d ∈ u; its MG development admits a marked past boundary
  making it a universal smooth retarded solution for that field.
  Compactly supported pulses in the set are dense, and give solutions
  with an early Minkowskian past. See `Launch.News` for the precise statement.

## Symbols

In the existential clauses below we have:

* P extension through full horizon
* h, B, D, F unphysical metric, ordinary completion of M, larger completion,
  sky data
* c physical horizon cylinder
* γ the two emitters (a: initial parameters)

`Causal.Conclusion` has most of the individual clauses. See `Tip.Ends`
also for the sense in which the horizon is entire and the emitters end
at the tip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

/-- Theorem A, items 1–4, for one development, with the extensions, sky,
cylinder and emitters shown. -/
structure FeaturesA (r : ℕ) {N : Mfd 4} (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (h : Lor N) (B D : Set N) (F : Sky N) (c : Cylinder N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop where
  complete : g.PastComplete M
  causal : CausalConclusionA r g M σ P h B D F c a γ
  ends : g.Ends M P D
  future : FutureConclusion g M (g.launch σ)

def Visibility (r : ℕ) : DevPred :=
  fun _ g M σ => ∃ P h B D F c a γ, FeaturesA r g M σ P h B D F c a γ

/-- Theorem C, conclusions for one development. -/
structure FeaturesC {N : Mfd 4} (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (h : Lor N) (B D : Set N) (F : Sky N) : Prop where
  complete : g.PastComplete M
  causal : CausalConclusionC g M σ P h B D F
  ends : g.Ends M P D
  future : FutureConclusion g M (g.launch σ)

def ThroughCreases : DevPred :=
  fun _ g M σ => ∃ P h B D F, FeaturesC g M σ P h B D F

/-- Full visibility and smooth passage & incoming radiation (Theorems A & B). -/
def PrincipalAB : Prop :=
  ∀ r : ℕ, r ≥ 100 →
    ∃ j₀ : ℕ, ∀ j ≥ j₀,
      ∃ u : Set Data, WideOpen j u ∧ u.Nonempty ∧
        (∀ d ∈ u, HasDev (Visibility r) d) ∧
        NewsConclusion u

/-- Smooth passage through the whole horizon (Theorem C).
In particular one may use the same j for A and C, taking the larger threshold. -/
def PrincipalC : Prop :=
  ∃ j₀ : ℕ, ∀ j ≥ j₀,
    ∃ u : Set Data, WideOpen j u ∧ u.Nonempty ∧
      (∀ d ∈ u, HasDev ThroughCreases d) ∧
      NewsConclusion u

/-- Incoming news whose retarded solution gives an example of a conclusion.
This holds for all the news in the open set as in `NewsConclusion`, since for
each such news it gives a datum from u, which satisfies `HasDev`. -/
def HasRadiation (conclusion : DevPred) (f : News) : Prop :=
  ∃ (N : Mfd 4) (g : Lor N) (M : Set N) (σ : V 3 → N),
    g.MG M σ ∧ g.Retarded M f ∧ conclusion N g M σ

/-- Indeed these are *second* open sets: one datum cannot furnish both kinds of
development (and likewise for one news). -/
def DistinctFamilies : Prop :=
  ∀ r : ℕ, r ≥ 100 →
    (∀ d : Data, HasDev (Visibility r) d → ¬ HasDev ThroughCreases d) ∧
    (∀ f : News, HasRadiation (Visibility r) f → ¬ HasRadiation ThroughCreases f)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
