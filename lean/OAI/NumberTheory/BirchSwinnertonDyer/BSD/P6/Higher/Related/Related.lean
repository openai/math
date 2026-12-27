module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# The examples have the same H¹ periods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology

open Common Three89 Function CategoryTheory

namespace Related

private theorem via_bc {R : Type} [CommRing R] (X : QP R) (b : R →+* Qbar) (i z) :
    (X.realizeN b i).Period z ↔ ((X.bc b).realizeN (.id _) i).Period z :=
  let h := X.hom_bc_seatN b (.id _) i
  ⟨h.period_of_inj injective_id, h.period_of_surj surjective_id⟩

private theorem via_iso {R : Type} [CommRing R] (X Y : QP R) (e : X ≅ Y)
    (b : R →+* Qbar) (i z) :
    (X.realizeN b i).Period z ↔ (Y.realizeN b i).Period z := by
  have h := e.hom.hom_seat_slice b i
  have bij := (e.hom.B (arch b) ℚ).bijective_iff_slice.mp (e.hom.B_bijective _ _) i
  exact ⟨h.period_of_surj bij.2, h.period_of_inj bij.1⟩

theorem via_geometric_iso {k : Type} [Field k] (A B : AV k) (b : k →+* Qbar)
    (e : (A.bc b).toGS ≅ (B.bc b).toGS) (i z) :
    (A.qp.realizeN b i).Period z ↔ (B.qp.realizeN b i).Period z := by
  rw [via_bc, via_bc B.qp]
  exact via_iso _ _ (QP.isoMk ((GS.forgetSpace _).mapIso e)) _ _ _

local notation "ι" => algebraMap ℚ Qbar

theorem period0 (j z) :
    (E.qp.realizeN ι j).Period z ↔ (F0.qp.realizeN ι j).Period z :=
  via_geometric_iso _ _ ι (Classical.choice iso0) _ _

theorem period1 (j z) :
    (E.qp.realizeN ι j).Period z ↔ (F1.qp.realizeN ι j).Period z :=
  via_geometric_iso _ _ ι (Classical.choice iso1) _ _

end Related

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
