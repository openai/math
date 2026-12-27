module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.RealizeLoom
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry

/-!
# Certification of the realization on diagram cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

private theorem eq_realize (D : Dia (QP R)) (b : R →+* Qbar) :
    D.realize b = (D.allot b).val := by
  rfl

theorem Dia.loom_realize (D : Dia (QP R)) (b : R →+* Qbar) :
    D.Loom b (D.realize b) := eq_realize D b ▸ (D.allot b).property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
