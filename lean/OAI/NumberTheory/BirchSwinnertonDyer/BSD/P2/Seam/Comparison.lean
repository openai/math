module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Pad

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open Set

namespace Seam

theorem exists_null_thick (F : Level) (g : F.G) {b c M d : ℝ} (hbc : b ≤ c) (hM : 0 ≤ M)
    (hd : M * (c-b) / F.degree < d) :
    ∃ p : Seam, 0 ≤ p ∧ p ∈ nulls Seam ∧ p.AtLevel F ∧ p.mu ≤ d ∧
      ∀ z : TimeAxis, z.t ∈ Icc b c → F.res z.g = g → M ≤ p z := by
  have hc : Continuous (fun x => M * (c+x-(b-x)) / F.degree) := by fun_prop
  have hz : M * (c+0-(b-0)) / F.degree < d := by simpa using hd
  obtain ⟨x,hx,hx'⟩ := (frequently_gt_nhds (0 : ℝ)).and_eventually
    (hc.continuousAt.eventually (gt_mem_nhds hz)) |>.exists
  let p := M • colPlateau F g (b-x) b c (c+x)
  have hp : 0 ≤ p := smul_nonneg hM (colPlateau_nonneg _ _ _ _ _ _)
  have hpF : p.AtLevel F := (colPlateau_atLevel ..).smul _
  let r := d - p.mu
  have hr : 0 < r := by
    refine sub_pos.mpr (lt_of_le_of_lt ?_ hx')
    unfold p
    rw [toProfile_smul, Profile.mu_smul, colPlateau_mu, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (plateau_mu_le (by linarith) b c) hM)
      (Nat.cast_nonneg _)

  refine ⟨_, add_nonneg (pad_nonneg (-p) r 0) hp, ?_, (pad_atLevel hpF.neg r 0).add hpF, ?_, ?_⟩
  · simpa using pad_nulls (-p) r 0
  · rw [toProfile_add, Profile.mu_add]
    exact (add_le_add_left (pad_mu (-p) r 0 hr) _).trans_eq (sub_add_cancel ..)
  · intro z hz hg
    refine le_trans ?_ (show p z ≤ _ from le_add_of_nonneg_left (pad_nonneg (-p) r 0 z))
    simp only [p, toProfile_smul, Profile.smul_apply, colPlateau_apply, _root_.ite_eq_left hg]
    rw [trPlateau.one (by linarith) (by linarith) hz, mul_one]

theorem exists_comparison (F : Level) {w ε : ℝ} (hw : 0 < w) (hε : Real.exp (w / 2) < 1 + ε) :
    ∃ p : Seam, 0 ≤ p ∧ p ∈ nulls Seam ∧ p.AtLevel F ∧ p.mu ≤ (1+ε)*w/F.degree ∧
      ∀ z : TimeAxis, |z.t| ≤ w / 2 → F.res z.g = 1 → 1 ≤ p z ∧ z.R⁻¹ ≤ p z := by
  have hd : Real.exp (w / 2) * (w / 2 - -(w / 2)) / F.degree < (1+ε)*w/F.degree := by
    rw [show w / 2 - -(w / 2) = w by ring]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hε hw) (Nat.cast_pos.mpr F.degree_pos)
  obtain ⟨p,hp,hp₀,hpF,hpm,h⟩ :=
    exists_null_thick F 1 (by linarith) (Real.exp_pos _).le hd
  refine ⟨p,hp,hp₀,hpF,hpm,fun z hz hg => ?_⟩
  have h' := h z (abs_le.mp hz) hg
  refine ⟨(Real.one_le_exp (by positivity)).trans h', le_trans ?_ h'⟩
  rw [TimeType.R, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr ((neg_le_abs z.t).trans hz)

theorem exists_comparison_small (F : Level) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w < η ∧
      ∃ p : Seam, 0 ≤ p ∧ p ∈ nulls Seam ∧ p.AtLevel F ∧ p.mu ≤ (1+ε)*w/F.degree ∧
        ∀ z : TimeAxis, |z.t| ≤ w / 2 → F.res z.g = 1 → 1 ≤ p z ∧ z.R⁻¹ ≤ p z := by
  obtain ⟨w,hw,h⟩ := exists_between
    (lt_min hη (Real.log_pos (by linarith : 1 < 1 + ε)))
  obtain ⟨hwη, hwε⟩ := lt_min_iff.mp h
  exact ⟨w,hw,hwη,exists_comparison F hw ((Real.lt_log_iff_exp_lt (by positivity)).mp
    (by linarith))⟩

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
