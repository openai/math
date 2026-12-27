module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesRep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {R : Type} [CommRing R] {X Y : Sch R}

namespace LineBundle

variable (L : LineBundle X)

theorem vector_square (u : Y ⟶ X) :
    Sch.PtPullback (L.vectorPull u) (L.pull u).vectorProj L.vectorProj u := by
  exact Props.vector_pb L u

theorem vector_properties :
    Smooth L.vectorProj.scheme.left ∧
    Surjective L.vectorProj.scheme.left ∧
    IsAffineHom L.vectorProj.scheme.left := by
  exact Props.vector_properties L

instance : Smooth L.vectorProj.scheme.left := L.vector_properties.1
instance : Surjective L.vectorProj.scheme.left := L.vector_properties.2.1
instance : IsAffineHom L.vectorProj.scheme.left := L.vector_properties.2.2

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
