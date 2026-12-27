module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Attach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MixedConj

/-!
# Structural properties of realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

theorem realize_rationalF : (D.realize b).RationalF := by
  exact (D.loom_realize b).weave.rationalF (D.loom_realize b).per
    ((D.bc b).MHS_F_le_span qbarComplex.toRingHom)

theorem realize_acts_fixer : (D.realize b).Acts (fixer b) := by
  exact (D.loom_realize b).weave.acts_fixer

theorem bar_realize :
    (D.realize b).H.Into (D.realize b).H.swap
      (changeV (starRingEnd ℂ)) := by
  exact (D.loom_realize b).weave.bar

theorem isRealOp_conj (hb : (starRingEnd ℂ).comp (arch b) = arch b) :
    (D.realize b).IsRealOp ((D.ptConj hb).hom.B ℚ).overQ := by
  exact (D.loom_realize b).weave.conj hb (fun _ _ => D.MH_F_conj hb)

theorem hom_bc_seat (a : R →+* S) (t : S →+* Qbar) :
    (D.realize (t.comp a)).Hom ((D.bc a).realize t)
      LinearMap.id (seat t) := by
  exact D.attachBC a t

variable {D} {E : Dia (QP R)} {k : ℤ}

theorem Hom.hom_seat (f : D.Hom E k) (b : R →+* Qbar) :
    (E.realize b).Hom (D.realize b)
      ((f.pt (arch b)).B ℚ).overQ (seat b) := by
  exact f.attachHom b

end Dia

theorem QP.hom_unit_seat (X : QP R) (b : R →+* Qbar) :
    Rzn.unit.Hom (X.realize b)
      (LinearMap.toSpanSingleton ℚ _ (bOne (X.pt (arch b)) ℚ)) (seat b) := by
  exact X.attachOne b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
