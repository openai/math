module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesRep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open AlgebraicGeometry CategoryTheory

namespace LineBundle

variable {R : Type} [CommRing R] {X : Sch R} (L : LineBundle X)

theorem frames_properties :
    Smooth L.framesProj.scheme.left ∧
    Surjective L.framesProj.scheme.left ∧
    IsAffineHom L.framesProj.scheme.left := by
  exact L.frames_properties_impl

instance : Smooth L.framesProj.scheme.left := L.frames_properties.1
instance : Surjective L.framesProj.scheme.left := L.frames_properties.2.1
instance : IsAffineHom L.framesProj.scheme.left := L.frames_properties.2.2

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
