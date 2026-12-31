module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
public import OAI.NumberTheory.Langlands.TensorSq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeTensor

/-!
# Arithmetic forms as input for the envelope, with tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Bundle

theorem d_strip {A B : R.Bundle} {U U' : A.Cut} {V V' : B.Cut}
    (leU : U ≤ U') (leV : V ≤ V')
    (hu : A.Rational U) (hU : A.Rational U')
    (hv : B.Rational V) (hV : B.Rational V') :
    (A.tensor B).d (U.tensor V' ⊔ U'.tensor V) + (A.tensor B).d (U.tensor V)
      = (A.tensor B).d (U.tensor V') + (A.tensor B).d (U'.tensor V) := by
  have h₁ : hU.subbundle.Rational (U'.incl.pull U) := by
    rw [← hU.subbundle_map]; exact hu.pull _ _
  have h₂ : hV.subbundle.Rational (V'.incl.pull V) := by
    rw [← hV.subbundle_map]; exact hv.pull _ _
  have h := d_cross h₁ h₂
  simp only [← (hU.ses.right hV.subbundle).d_push, ← (hV.ses.left A).d_push] at h
  simp only [Mor.push_sup, Sb.push_tensor, Mor.aid_push] at h
  simpa only [Mor.push_top, Mor.push_pull,
    Sb.range_incl, inf_eq_left.mpr leU, inf_eq_left.mpr leV] using h

end Bundle


namespace Form

variable {X Y : R.G} (L : Form X) (M : Form Y)

theorem d_tensor {U : Sb X} {V : Sb Y} (hu : L.d U ≠ ⊥) (hv : M.d V ≠ ⊥) :
    (L.tensor M).d (U.tensor V) =
      R.rank U.obj * M.d V + L.d U * R.rank V.obj := by
  rw [tensor, Bundle.d_form, Bundle.d_tensor (L.rep.d_ne_bot.mp hu) (M.rep.d_ne_bot.mp hv),
    add_comm, EReal.mul_comm (M.rep.d V)]
  rfl

theorem d_strip {U U' : Sb X} {V V' : Sb Y}
    (leU : U ≤ U') (leV : V ≤ V')
    (hu : L.d U ≠ ⊥) (hU : L.d U' ≠ ⊥)
    (hv : M.d V ≠ ⊥) (hV : M.d V' ≠ ⊥) :
    (L.tensor M).d (U.tensor V' ⊔ U'.tensor V) + (L.tensor M).d (U.tensor V)
      = (L.tensor M).d (U.tensor V') + (L.tensor M).d (U'.tensor V) := by
  simp only [tensor, Bundle.d_form]
  exact Bundle.d_strip leU leV (d_ne_bot.mp hu) (d_ne_bot.mp hU)
    (d_ne_bot.mp hv) (d_ne_bot.mp hV)

end Form

/-- Arithmetic proto-system with all forms as symbols. -/
@[instance_reducible]
def protoTensor (R : Arith) : ProtoTensor R.toGen where
  toProtoAdd := R.protoAdd
  unit := R.unit.form
  tensor := Form.tensor
  lunit _ := by exact (Form.respects ..).mpr (Form.reframe_tLUnit ..)
  runit _ := by exact (Form.respects ..).mpr (Form.reframe_tRUnit ..)

  braid _ _ := by exact (Form.respects ..).mpr (Form.reframe_tBraid ..)
  assoc _ _ _ := by exact (Form.respects ..).mpr (Form.reframe_tAssoc ..)
  distrib _ _ _ := by exact (Form.respects ..).mpr (Form.reframe_bipTensor ..)
  d_rect L M _ _ := Form.d_tensor L M
  d_strip L M _ _ _ _ := Form.d_strip L M

namespace Form

variable {X Y Z W : R.G} {L : Form X} {M : Form Y} {N : Form Z} {T : Form W}

theorem Segment.tensor {q : Sq X Y} {r : Sq Z W}
    (h : L.Segment M q) (k : N.Segment T r) :
    (L.tensor N).Segment (M.tensor T) (q.tensor r) :=
  segment_iff_sat.mpr (R.protoTensor.sat_tensor h.sat k.sat)

theorem Interval.tensor (h : L.Interval M) (k : N.Interval T) :
    (L.tensor N).Interval (M.tensor T) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.tensor k).interval

end Form

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
