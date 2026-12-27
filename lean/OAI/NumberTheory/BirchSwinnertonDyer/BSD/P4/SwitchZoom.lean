module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Offset

/-!
# Scaling switch conditions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.P4

variable {I : Type}

lemma WW.shift_radius_le (x : Wrd I) (d : ℝ) :
    (x.shift d).radius ≤ x.radius + |d| := by
  rw [WW.radius_le, WW.all_shift]
  exact ⟨add_nonneg x.radius_nonneg (abs_nonneg _), fun a t h =>
    (abs_add_le ..).trans <| add_le_add_left (((x.radius_le _).mp le_rfl).2 a t h) _⟩

lemma WrdCtrl.shift_cutoff {α : Type*} {u : α → ℝ} {x : α → Wrd I} {d : α → ℝ}
    (hx : WrdCtrl u x) (hd : Lin u d) :
    WrdCtrl u (fun i => (x i).shift (d i)) := by
  refine ⟨?_, (hx.radius.add hd.abs).of_le' ?_⟩
  · simpa using hx.bare
  · intro i
    exact (abs_of_nonneg (WW.radius_nonneg _)).le.trans (WW.shift_radius_le ..)

namespace Spoke

variable {l : Letter} {w w' : Spoke} {d a b : ℝ}

lemma Zoom.check_canSwitch (h : Zoom (Real.exp d) w w') :
    w'.CanSwitch (a+d) (b+d) ↔ w.CanSwitch a b := by
  unfold CanSwitch
  apply forall_congr'; intro g
  apply forall_congr'; intro t
  rw [h.apply, mul_pos_iff_of_pos_left h.pos, add_right_comm a d,
    mul_left_comm, Real.exp_add, mul_comm _ (Real.exp d),
    mul_le_mul_iff_of_pos_left h.pos, add_le_add_iff_right]

lemma Zoom.check_canReverse (h : Zoom (Real.exp d) w w') :
    w'.CanReverse (a+d) (b+d) ↔ w.CanReverse a b := by
  unfold CanReverse
  apply forall_congr'; intro g
  apply forall_congr'; intro t
  rw [h.apply, mul_pos_iff_of_pos_left h.pos, add_sub_right_comm,
    Real.exp_add, mul_comm _ (Real.exp d),
    mul_le_mul_iff_of_pos_left h.pos, add_le_add_iff_right]

lemma Zoom.check_canShift (h : Zoom (Real.exp d) w w') :
    w'.CanShift l (a+d) (b+d) ↔ w.CanShift l a b := by
  unfold CanShift
  split
  · exact h.check_canReverse
  · exact h.check_canSwitch

variable {x y : Wrd Unit}

lemma Zoom.move_switch (h : Zoom (Real.exp d) w w') (s : w.Switch x y) :
    w'.Switch (x.shift d) (y.shift d) := by
  induction s with
  | base => exact .base _
  | ins k => exact .ins (h.check_canShift.mpr k)
  | mul _ _ r t => exact .mul r t

lemma Zoom.check_switch (h : Zoom (Real.exp d) w w') :
    w'.Switch (x.shift d) (y.shift d) ↔ w.Switch x y := by
  have e : Zoom (Real.exp (-d)) w' w := by simpa [Real.exp_neg] using h.symm
  refine ⟨fun g => ?_,h.move_switch⟩
  simpa [WW.shift_shift] using e.move_switch g

@[simp] lemma charge_shift_cutoff (w : Spoke) (x : Wrd I) (d : ℝ) :
    w.charge (x.shift d) = w.charge x := by simp [WW.shift_eq_map]

@[simp] lemma switchFee_shift_cutoff (w : Spoke) (x : Wrd I) (d : ℝ) :
    w.switchFee (x.shift d) = w.switchFee x := by simp [WW.shift_eq_map]

end Spoke
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
