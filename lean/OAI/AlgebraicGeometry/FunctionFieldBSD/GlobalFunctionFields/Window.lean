module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base

/-! # Opens and covers for the base curve -/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- An open and the complementary places -/
structure Window (B : Base) where
  U : Scheme.{0}
  j : U ⟶ B.X
  [imm : IsOpenImmersion j]
  η : Sp B.K ⟶ U
  triangle : η ≫ j = B.η.hom
  ends : Finset B.V
  mem_ends (v : B.V) : v ∈ ends ↔ v.x ∉ Set.range j

attribute [instance] Window.imm

/-- Finite covers, allowing differing constant fields. -/
structure BaseCover (B C : Base) where
  hom : B.X ⟶ C.X
  [finite : IsFinite hom]
  [flat : Flat hom]
  map : C.K →+* B.K
  cart : IsPullback B.η.hom (Sp.map map) hom C.η.hom

attribute [instance] BaseCover.finite BaseCover.flat

/-- A map on opens compatible with the base cover. -/
structure OverCover {B C : Base} (f : BaseCover B C) (s : Window B) (t : Window C) where
  hom : s.U ⟶ t.U
  cart : IsPullback s.j hom f.hom t.j

end OAI.AlgebraicGeometry.FunctionFieldBSD
