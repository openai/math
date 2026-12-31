module

public import OAI.NumberTheory.Langlands.EN.SunMap.SunDefs
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Reference lists and minimization

A cost on a generic cone is a height minus a sum over finitely many places
of solar pairings with reference points, times place weights. An augmented
cost allows multiple references per place (total weight at most the place
weight), and also generic references. The variable in these costs is the point
defining the ray directions.

Abstract definitions here do not mention registers; applications include
Paper 7 Wv:pressure:references, Wv:pressure:minimization, Wflag:sec:EN1,
and Paper 1 realization:variational.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

section Base

variable {V X : Type} [MetricSpace X] [Zero X]
variable {Y : V → Type} [∀ v, MetricSpace (Y v)] [∀ v, Zero (Y v)]

/-- Cost for a finite set of places (one reference each). -/
def baseCost (wt : V → ℝ) (height : X → EReal) (R : ∀ v, SunMap X (Y v))
    (s : Finset V) (z : ∀ v, Y v) (x : X) : EReal :=
  height x - ↑(∑ v ∈ s, wt v * (R v).J x (z v))

/-- Convexity condition on a height. -/
def CostConvex (wt : V → ℝ) (height : X → EReal) (R : ∀ v, SunMap X (Y v)) : Prop :=
  ∀ s z, EGeoConvex (baseCost wt height R s z)

end Base

/-- Quadratically augmented objective. -/
def obj {X : Type} [Dist X] [Zero X] (f : X → EReal) (x : X) : EReal :=
  f x + ↑(dist x 0 ^ 2 / 2 : ℝ)

/-- HN minimizer: minimize after adding half the squared norm. -/
def hn {X : Type} [Dist X] [Zero X] (f : X → EReal) : X :=
  letI : Nonempty X := ⟨0⟩
  Classical.epsilon fun x => ∀ y, obj f x ≤ obj f y

/-- Where to take a reference: generic or local. -/
inductive RefSite (V : Type) : Type where
  | gen
  | loc (v : V)
  deriving DecidableEq

/-- Shape of a reference list. The validity constraint on the weights is a
separate predicate. -/
structure RefSpec (V : Type) where
  ι : Type
  [fintype : Fintype ι]
  site : ι → RefSite V
  w : ι → ℝ

attribute [instance] RefSpec.fintype

variable {V X : Type} [MetricSpace X] [Zero X]
variable {Y : RefSite V → Type} [∀ p, MetricSpace (Y p)] [∀ p, Zero (Y p)]

/-- Indices with reference at a given site. -/
def RefSpec.fiber (S : RefSpec V) (p : RefSite V) : Finset S.ι := by
  classical
  exact Finset.univ.filter (fun i => S.site i = p)

/-- Capacity constraint on a list. -/
structure RefSpec.Valid (S : RefSpec V) (wt : V → ℝ) : Prop where
  nonneg (i : S.ι) : 0 ≤ S.w i
  le (v : V) : ∑ i ∈ S.fiber (.loc v), S.w i ≤ wt v

/-- Hypotheses on place weights, height and sun maps. Completeness, cone
and CAT(0) hypotheses are imposed separately. At the generic site (typically
`SunMap.id`) we need concavity of the pairing in the first argument. -/
structure GoodHeight (wt : V → ℝ) (height : X → EReal) (R : ∀ p, SunMap X (Y p)) : Prop where
  wt_nonneg (v : V) : 0 ≤ wt v
  nonneg (x : X) : 0 ≤ height x
  zero : height 0 = 0
  lsc : LowerSemicontinuous height
  hom (x : X) {c : ℝ} (hc : 0 < c) : height (dilate c x) = ↑c * height x
  convex : CostConvex wt height (fun v => R (.loc v))
  concaveGen (z : Y .gen) : GeoConcaveOn Set.univ (fun x => (R .gen).J x z)

/-- Sum of weighted losses. -/
def lossSum (R : ∀ p, SunMap X (Y p)) (S : RefSpec V) (z : ∀ i, Y (S.site i)) (x : X) : ℝ :=
  ∑ i, S.w i * (R (S.site i)).J x (z i)

/-- Augmented cost. -/
def augCost (height : X → EReal) (R : ∀ p, SunMap X (Y p)) (S : RefSpec V)
    (z : ∀ i, Y (S.site i)) (x : X) : EReal :=
  height x - ↑(lossSum R S z x)

end OAI.NumberTheory.Langlands.EN
