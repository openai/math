module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Unary
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Binary
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.API
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Reading
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Initial
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Finish
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Upgrade
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.SelMoment

/-!
# OpStep provider

Combining unary interpolation with the transverse upgrade and
extension to all words.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC GrAssign

public theorem opStepTheorem
    [AssignTheorem] [CoupledPlane.API] [Label.ColumnShift.API]
    [UnaryService] [BinaryService] [GaugeOp.SecService]
    [Chart.FreeTheory] [Op.LiftService] [XY.ReadingService]
    [PathFacts] [AmpleFacts] :
    OpStepTheorem := by
  constructor
  intro _ u C D
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _
    F _ _ _ _ _ _ β S _ s P w L hu hs hw hp hl
  obtain ⟨A,ha,d⟩ := AssignTheorem.exists_assign hu hs hw hp hl
  have pv n := (hp.valid n).plane
  have law n := (hw.seq.plane.stage n).law
  obtain ⟨Q,minim,norm,c,m⟩ :=
    UnaryService.interp ha.setup_letter hl.coupled.sel_det d
  have comm E : Q.Comm (L.event E) :=
    c _ (fun _ => L.event_commute ..) (ha.keeps_letter E)
  have read : Q.ReadLetter w.cen := by
    refine ⟨hw.cen,hw.scalars_cen,minim,norm,fun p a v hv hz => ?_⟩
    exact (hw.cen.transverse p).reading ha.setup_letter
      (fun _ => comm _) (fun _ => hl.coupled.letter_integral p _)
      (m v hv) (fun _ _ _ ht h =>
        ha.letter_transverse hw hl
          (fun n => (pv n).fine (law n)) (fun n => (pv n).integral_point (law n))
          comm (m v hv) a ht h hz) d minim.reflects hv
  obtain ⟨R,xr,rich⟩ := read.extend
  choose p xp valid int using fun n => (pv n).extend (law n)
  exact ⟨A,p,R,ha.opStep hl xp xr m hw valid int rich⟩

end OAI.NumberTheory.BSD.RADCOM.C11
