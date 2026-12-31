module

public import OAI.NumberTheory.Langlands.ActionA.Functor
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict

/-!
# Joining shapes

For the law joining theorem we phrase the shape of the desired joint diagram
via a weak universal property. The proof thus applies in particular to the
syntactically free construction with one-way joining arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A B C D K : Ac.{0}} [Tensor A]
  {S : ActionA C A} {U : ActionA B A} {V : ActionA D A}

/-- Target shape for joining two diagrams. -/
structure ModCocone (F : ModFun S U) (G : ModFun S V) where
  cat : Ac.{0}
  action : ActionA cat A
  left : ModFun U action
  right : ModFun V action
  bridge : ModTrans (F.seq left) (G.seq right)

namespace ModCocone

variable {F : ModFun S U} {G : ModFun S V} (J : ModCocone F G)

def edge (X : C) : Mor (J.left (F X)) (J.right (G X)) :=
  J.bridge.app X

/-- Extending a diagram across the join up to isomorphism. -/
structure Lift (P : AF B K) (Q : AF D K) (t : AT (F.toAF.seq P) (G.toAF.seq Q)) where
  lift : AF J.cat K
  left : AI (J.left.toAF.seq lift) P
  right : AI (J.right.toAF.seq lift) Q
  edge : ∀ X,
    lift.map (J.edge X) ≫ₐ (right.app (G X)).hom =
      (left.app (F X)).hom ≫ₐ t.app X

/-- The weak universal property needed of a shape. -/
structure Good : Prop where
  span : ∀ Z : J.cat, ∃ X Y, Nonempty (IsoA Z (bip (J.left X) (J.right Y)))
  extends_diagram : ∀ {K : Ac.{0}} (P : AF B K) (Q : AF D K)
    (t : AT (F.toAF.seq P) (G.toAF.seq Q)), Nonempty (J.Lift P Q t)

variable [Tensor K]

def restrict (i : TFun K A) :
    ModCocone (F.restrict i) (G.restrict i) where
  cat := J.cat
  action := J.action.restrict i
  left := J.left.restrict i
  right := J.right.restrict i
  bridge := {
    toAT := J.bridge.toAT
    natural_move := by
      intro X a
      change J.action.map _ (i.map (aid a)) ≫ₐ _ = _
      rw [i.map_aid]
      exact J.bridge.natural_move X (i a)
  }

theorem Good.restrict {J : ModCocone F G} (h : J.Good) (i : TFun K A) :
    (J.restrict i).Good where
  span := h.span
  extends_diagram P Q t := by
    rcases h.extends_diagram P Q t with ⟨L, l, r, e⟩
    exact ⟨L, l, r, e⟩

end ModCocone
end OAI.NumberTheory.Langlands.ActionA
