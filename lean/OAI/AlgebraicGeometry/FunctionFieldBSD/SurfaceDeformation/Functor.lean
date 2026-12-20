module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Plane

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Deformation

variable {X Y S : Scheme.{0}}

lemma raw_comp (f : X ⟶ Y) (g : Y ⟶ S) (u : S.Raw) :
    (f ≫ g).rawMap u = f.rawMap (g.rawMap u) := by rw [Scheme.Hom.comp_rawMap]; rfl

lemma line_comp (f : X ⟶ Y) (g : Y ⟶ S) (L : S.Line) :
    (f ≫ g).lineMap L = f.lineMap (g.lineMap L) := by rw [Scheme.Hom.comp_lineMap]; rfl

lemma coord_comp {R : Type} [CommRing R] (f : X ⟶ Y) (g : Y ⟶ Sp R) (a : R) :
    (f ≫ g).spCoord a = f.rawMap (g.spCoord a) := raw_comp f g (Sp.raw a)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
