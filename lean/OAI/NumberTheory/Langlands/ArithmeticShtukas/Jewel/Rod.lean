module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Gusset

/-! Seed-through-year indicators of admissible gate contacts. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications DG Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F : Face} {m : S.Records} {n : T.Records}

namespace Rod

variable (x U F m)
abbrev hall := (x.venue U .direct F m).C
abbrev hedge := (x.lot U F m).hedge
abbrev net := (hedge U x F m).grove.graph
abbrev gen : (net U x F m).Rep (hall U x F m).Obj :=
  Graph.Rep.row ((x.scene U F m).gen .direct) (0 : Idle)

abbrev core := (x.lot U F m).core.graph.Obj
abbrev kern (v : core U x F m) := (x.lot U F m).includeGraph.obj v

variable {x U F m}

abbrev Spoke (θ : hall U x F m ⟶ hall V y F n)
    (v : (net U x F m).Obj) (w : (net V y F n).Obj) :=
  θ.h.obj ((gen U x F m).obj v) ≅ (gen V y F n).obj w

abbrev Rule (θ : hall U x F m ⟶ hall V y F n) :=
  ∀ v w, Spoke θ v w → Prop

inductive Self : Rule (𝟙 (hall U x F m)) where
  | refl (v) : Self v v (DMap.objId _ _)

inductive Row {n : S.Records} (θ : hall U x F m ⟶ hall U x F n) :
    Rule θ where
  | clone (H : (x.stage U).Includes F m F n)
      (e : (gen U x F m).post θ.h ≅ (gen U x F n).pre H.graph)
      (v) : Row θ v (H.graph.obj v) (Graph.Rep.isoAt e v)

abbrev Wing {b : U.Branch V} (k : Shift x b y) (θ : hall U x F m ⟶ hall V y F n) :=
  (k.projector F m n).Gusset .direct (x.screen U F m) (y.screen V F n) θ

inductive Fly {b : U.Branch V} (k : Shift x b y)
    (θ : hall U x F m ⟶ hall V y F n) : Rule θ where
  | via (H : Wing k θ) (v : core U x F m) :
      Fly k θ (kern _ _ _ _ v) (kern _ _ _ _ (H.v (v, 0)).1) (H.chi (v, 0))

end Rod

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
