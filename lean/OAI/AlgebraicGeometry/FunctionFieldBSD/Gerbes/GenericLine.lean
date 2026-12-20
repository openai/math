module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Gerb
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Stalk

/-! # The generic obstruction -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]

/-- There is a charged line at the generic point. -/
def Gerb.GenericLine (g : X.Gerb) : Prop :=
  ∃ L, TL.curv L = (X.fromSpecStalk (genericPoint X)).gerbMap g

private lemma gen (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

lemma Gerb.GenericLine.pull {g : Y.Gerb} (h : g.GenericLine) (f : X ⟶ Y) [IsDominant f] :
    (f.gerbMap g).GenericLine := by
  rw [GenericLine, ← gen f] at h
  obtain ⟨L,hL⟩ := h
  refine ⟨(Spec.map (f.stalkMap _)).tlMap L, ?_⟩
  rw [Hom.curv_tlMap, hL, ← Hom.gerbMap_comp, SpecMap_stalkMap_fromSpecStalk,
    Hom.gerbMap_comp]

end AlgebraicGeometry.Scheme
