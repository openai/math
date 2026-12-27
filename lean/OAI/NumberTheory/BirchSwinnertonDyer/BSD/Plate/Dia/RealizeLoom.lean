module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite

/-!
# Choosing a realization on total Betti cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

local notation "incl" => qbarComplex.toRingHom

structure Loom (X : Rzn ((D.pt (arch b)).B ℚ)) : Prop where
  graded : X.Graded
  weave : D.Weave b X
  per (x) : x ∈ X.D ↔
    (D.pt (arch b)).inflate ℂ x ∈ Set.range ((D.bc b).per incl)

private theorem exists_loom : ∃ X, D.Loom b X := by
  have ft : (D.pt (arch b)).FiniteType := fun i => (D.X i).finiteType_pt _
  obtain ⟨X,g,w,r⟩ := D.weave_period b ((D.bc b).per incl)
    ((D.bc b).per_bc incl) (ft.finite_self ℚ)
  exact ⟨X,g,w,r⟩

noncomputable opaque allot : {X // D.Loom b X} := ⟨_,(D.exists_loom b).choose_spec⟩

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
