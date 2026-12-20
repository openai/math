module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QC

/-! Pullback on Additive group cohomology. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.EtO
open _root_.AlgebraicGeometry CategoryTheory

abbrev ab (X : Scheme.{0}) := (EtO X).toAbSh

variable {X Y Z : Scheme.{0}}

abbrev arrow (f : X ⟶ Y) : (ab Y).Arrow (ab X) where
  base := EtSite.map f
  app x := (x.mapO f).toAddMonoidHom
  map := (map f).good

lemma arrow_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    arrow (f ≫ g) = (arrow f).comp (arrow g) :=
  AbSh.Arrow.ext (EtSite.map_comp ..) fun x =>
    heq_of_eq (congrArg RingHom.toAddMonoidHom (x.mapO_comp f g))

lemma arrow_id : arrow (𝟙 X) = .id _ :=
  AbSh.Arrow.ext EtSite.map_id fun x =>
    heq_of_eq (congrArg RingHom.toAddMonoidHom x.mapO_id)

end OAI.NumberTheory.Transcendence.EtO
