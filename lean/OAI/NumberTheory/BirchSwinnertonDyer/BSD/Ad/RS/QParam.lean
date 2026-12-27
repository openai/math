module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface
public import Mathlib.Analysis.Complex.Periodic

/-! # The exponential parameter -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open Function.Periodic
open scoped Real

def high (h : ℝ) : Set ℂ := {z | h < z.im}

variable {h k d : ℝ} {z w : ℂ}

@[simp] lemma mem_high : z ∈ high h ↔ h < z.im := Iff.rfl
lemma high_subset (hk : h ≤ k) : high k ⊆ high h := fun _ hz ↦ hk.trans_lt hz
lemma open_high : IsOpen (high h) := isOpen_lt continuous_const Complex.continuous_im
lemma nonempty_high : (high h).Nonempty := ⟨⟨0,h+1⟩, by simp⟩
lemma convex_high : Convex ℝ (high h) := convex_halfSpace_gt Complex.imLm.isLinear h
lemma connected_high : IsConnected (high h) := convex_high.isConnected nonempty_high

lemma ét_qParam (hd : d ≠ 0) (z : ℂ) : ÉtAt (qParam d) z := by
  rw [étAt_complex]
  refine ⟨differentiable_qParam.analyticAt _,?_⟩
  unfold qParam
  rw [((((hasDerivAt_id' z).const_mul _).div_const _).cexp).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero
    (mul_ne_zero Complex.two_pi_I_ne_zero one_ne_zero) (by exact_mod_cast hd))


lemma qParam_eq (hd : d ≠ 0) :
    qParam d z = qParam d w ↔ ∃ n : ℤ, w = z + n * d := by
  constructor
  · intro he
    obtain ⟨m,hm⟩ := qParam_left_inv_mod_period hd z
    obtain ⟨n,hn⟩ := qParam_left_inv_mod_period hd w
    rw [he,hn] at hm
    refine ⟨m-n, ?_⟩
    rw [Int.cast_sub,sub_mul,← add_sub_assoc,← hm,add_sub_cancel_right]
  · rintro ⟨n,rfl⟩
    symm
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,?_⟩
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp

def rad (d h : ℝ) := Real.exp (-2 * π * h / d)
lemma rad_pos : 0 < rad d h := Real.exp_pos _
lemma antitone_rad (hd : 0 < d) : StrictAnti (rad d) := by
  intro h k hk
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_neg_left hk
    (by nlinarith [Real.pi_pos])) hd)

lemma tendsto_rad (hd : 0 < d) : Tendsto (rad d) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg
    (show -2 * π < 0 by nlinarith [Real.pi_pos])).atBot_div_const hd)


lemma qParam_mem (hd : 0 < d) : qParam d z ∈ ball 0 (rad d h) ↔ z ∈ high h :=
  mem_ball_zero_iff.trans (norm_qParam_lt_iff hd _ _)

lemma image_qParam (hd : 0 < d) :
    qParam d '' high h = ball 0 (rad d h) \ {0} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(qParam_mem hd).mpr hz,qParam_ne_zero _⟩
  · rintro ⟨hw,hne⟩
    have he := qParam_right_inv hd.ne' (show w ≠ 0 from hne)
    exact ⟨_, (qParam_mem hd).mp (he.symm ▸ hw), he⟩

lemma qParam_closed (hd : 0 < d) :
    qParam d z ∈ closedBall 0 (rad d h) ↔ h ≤ z.im := by
  rw [mem_closedBall_zero_iff,norm_qParam]
  exact (antitone_rad hd).le_iff_ge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
