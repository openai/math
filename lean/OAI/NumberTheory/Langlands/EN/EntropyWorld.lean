module

public import OAI.NumberTheory.Langlands.EN.CostDefs
public import OAI.NumberTheory.Langlands.EN.Solar.SolarDefs

/-!
# A generic geometry with local geometries and height

A `World K V` is raw data. `WorldLaw W` is the basic height axiom system.
See also `GoodWorld W` (including projection and control) and replication
symmetries. Compare Paper 7 wave-spaces Wv:interface:geometry,
Paper 1 specifications realization:ordinary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

/-- Entropy geometry with places (data only). -/
structure World (K : LabelKit) (V : Type) where
  gen : Geo K
  loc : V → Geo K
  sun (v : V) : Solar gen (loc v)
  wt : V → ℝ
  height {A : Lab K} : State gen A → EReal

variable {K : LabelKit} {V : Type}

/-- Height and convexity axioms. -/
class WorldLaw (W : World K V) : Prop where
  cone : IsCone W.gen
  wt_nonneg (v : V) : 0 ≤ W.wt v
  height_nonneg {A} (x : State W.gen A) : 0 ≤ W.height x
  height_zero (A : Lab K) : W.height (0 : State W.gen A) = 0
  height_lsc (A : Lab K) : LowerSemicontinuous (fun x : State W.gen A => W.height x)
  height_hom {A} (x : State W.gen A) {c : ℝ} (hc : 0 < c) :
    W.height (dilate c x) = ↑c * W.height x
  height_push {A B} (e : Gate A B) (x) : W.height (push e x) = W.height x
  height_tens {A B} (x : State W.gen A) (y : State W.gen B) :
    W.height (x ⊗ₑ y) = W.height x + W.height y
  height_warm {A} (x : State W.gen A) (t : ℝ) : W.height (warm x t) = W.height x
  convex (A : Lab K) : CostConvex W.wt W.height (fun v => (W.sun v).atLab A)

attribute [instance] WorldLaw.cone

namespace World

variable (W : World K V) {A : Lab K}

/-- Geometry of a reference at a given site. -/
abbrev geo : RefSite V → Geo K
  | .gen => W.gen
  | .loc v => W.loc v

/-- Either a local solar map or the identity map. -/
def sunAt : (p : RefSite V) → Solar W.gen (W.geo p)
  | .gen => .id _
  | .loc v => W.sun v

/-- Reference lists of a given shape. -/
abbrev Refs (S : RefSpec V) (A : Lab K) := (i : S.ι) → State (W.geo (S.site i)) A

/-- Unaugmented cost (one reference per place). -/
def localCost (s : Finset V) (z : ∀ v, State (W.loc v) A) (x : State W.gen A) : EReal :=
  baseCost W.wt W.height (fun v => (W.sun v).atLab A) s z x

/-- Cost with references. -/
def cost (S : RefSpec V) (z : W.Refs S A) (x : State W.gen A) : EReal :=
  augCost W.height (fun p => (W.sunAt p).atLab A) S z x

/-- HN minimizer with references. -/
def minimizer (S : RefSpec V) (z : W.Refs S A) : State W.gen A :=
  hn (W.cost S z)

end World
end OAI.NumberTheory.Langlands.EN
