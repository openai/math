module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Generic
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

/-! Horizontal register cuts K, I. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Lodge
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {W : Coh} {R : Type*} [Fintype R] [AddCommGroup R]
variable {L : Lodge W R} {v : W.Place}
namespace Good

open Coh
variable (l : L.Good v)
include l

lemma len_X : len L.X = W.r L.sep * L.theta := by
  rw [theta, mul_div_cancel₀ _ l.sep.pos.ne']

variable [BackAPI]

omit [BackAPI] in
lemma theta_nonneg : 0 ≤ L.theta := div_nonneg (by simpa using len_mono (bot_le : ⊥ ≤ L.X)) l.sep.pos.le

lemma theta_le : L.theta ≤ 1 :=
  (div_le_one l.sep.pos).mpr (by simpa using len_mono l.regular.le)

lemma shift_on (r) :
    L.shift r :ₒ W.H (L.pkt * L.sep) ⟶ W.H (L.pkt * L.sep) :=
  W.Harr_on (l.on r)

lemma shift_iso (r) : (L.shift r).Iso :=
  W.iso_Harr (l.iso r)

lemma shift_zero : L.shift 0 = (W.H (L.pkt * L.sep)).id := by
  rw [shift, l.zero, Harr_id]

lemma shift_add (r s) : L.shift (r+s) = L.shift r ⊚ L.shift s := by
  rw [shift, l.add, W.Harr_comp ((l.on s).2.trans (l.on r).1.symm)]
  rfl

lemma len_K [W.Strict] (r) :
    len (L.K r) = W.r (L.pkt * L.sep) * L.theta := by
  have a := l.shift_on r
  have x := l.regular.le
  rw [K, (l.shift_iso r).mono.len_map (by wt), Cut.len_mul le_rfl x,
    Ob.len_full, rk_H, l.len_X, ← mul_assoc, ← r_mul]

lemma map_shift_K (s r) :
    (L.shift s).map (L.K r) = L.K (s + r) := by
  rw [K, K, l.shift_add, Arr.map_comp]

variable [W.Metric] [W.TensorCompat]

omit [BackAPI] in
lemma register_U : W.Register L.U :=
  (l.pkt.mul l.sep).mul l.even.register

variable [W.Strict]

lemma regular_K (r) : W.Regular (L.pkt * L.sep) (L.K r) :=
  (l.pkt.bundle.regular_full.mul l.regular).map (l.pkt.mul l.sep).bundle (l.on r)

lemma regular_I (r) : W.Regular L.U (L.I r) :=
  l.even.regular_sum (l.pkt.mul l.sep).bundle fun _ => l.regular_K _

lemma len_I (r) : len (L.I r) = W.r L.U * L.theta := by
  rw [I, U, l.even.len_sum_avg (fun _ => (l.regular_K _).le)]
  simp_rw [l.len_K]
  rw [Finset.expect_const Finset.univ_nonempty, r_mul W (_*_)]
  ring

end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Lodge
