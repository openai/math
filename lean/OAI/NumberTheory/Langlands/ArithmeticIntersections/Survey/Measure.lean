module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Tiny
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BenchSurvey
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Size estimates on single payload scale -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey

open Search Real Filter _root_.Topology

variable {g n : ℕ}

abbrev Z (n : ℕ) : ℝ := N n
lemma Zp : 0 < Z n := by exact_mod_cast N_pos n
lemma Z1 : 1 ≤ Z n := by exact_mod_cast N_pos n

structure Size (p : Cfg g n) : Prop where
  eq : p.c = 1
  le' (i) : 2 * p.s i ≤ Z n

namespace Size

variable {p : Cfg g n} (s : Size p)

lemma one (p : Cfg g n) (i) : 1 ≤ p.s i := by
  unfold Cfg.s Search.scale
  exact_mod_cast one_le_pow₀ (show (1:ℕ) ≤ Search.B n from B_pos _)

include s

lemma le (i) : p.s i ≤ Z n := by
  linarith [p.s_pos i,s.le' i]

lemma age_le : p.y0 ≤ 1 / Z n ^ 5 := by
  rw [Cfg.y0,s.eq,one_mul]
  have := Zp (n := n)
  change p.s 0 / Z n ^ 6 ≤ _
  field_simp
  exact s.le _

lemma v_bounds (i : Fin g) :
    1 / Z n ^ 4 ≤ p.v i.succ ∧ p.v i.succ ≤ 1 / Z n ^ 3 := by
  have := Zp (n := n)
  rw [Cfg.v,ite_eq_right i.succ_ne_zero]
  change _ ≤ p.s i.succ / Z n ^ 4 ∧ _
  constructor
  · exact div_le_div_of_nonneg_right (one ..) (by positivity)
  · change p.s i.succ / Z n ^ 4 ≤ _
    field_simp
    exact s.le _


lemma delta : 2*p.δ ≤ 1 / Z n := by
  have z := Zp (n := n)
  change 2 * (p.s 0 / Z n^2) ≤ _
  field_simp
  exact s.le' 0

lemma age_le' : p.y0 ≤ 1 / Z n^2 :=
  s.age_le.trans (one_div_le_one_div_of_le (pow_pos Zp _) (pow_le_pow_right₀ Z1 (by decide)))

lemma meter (i) : p.v i ≤ 1 / Z n := by
  have z := Zp (n := n)
  refine Fin.cases ?_ (fun j => (s.v_bounds j).2.trans ?_) i
  · rw [Cfg.v,ite_eq_left rfl]
    have h : 1 / Z n ^ 5 ≤ 1 := by
      rw [div_le_one (pow_pos z _)]
      exact one_le_pow₀ Z1
    exact (mul_le_of_le_one_right p.δ_pos.le (s.age_le.trans h)).trans
      ((by linarith [p.δ_pos] : p.δ ≤ 2*p.δ).trans s.delta)
  · exact one_div_le_one_div_of_le z (le_self_pow₀ Z1 (by decide))

end Size

lemma B_large : Tendsto B atTop atTop := by
  rw [show B = _ from funext B_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma Z_large : Tendsto Z atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  rw [show N = _ from funext N_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide)).comp B_large

lemma poly_small (k : ℕ) :
    Tendsto (fun n => (B n : ℝ) ^ k / Z n) atTop (𝓝 0) := by
  simp only [Z,N_eq,Nat.cast_pow,Nat.cast_ofNat]
  exact (tendsto_pow_const_div_const_pow_of_one_lt _ (by norm_num)).comp B_large

lemma tolerance_small : Tendsto tolerance atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/100)).comp Z_large

lemma tolerance_large : Tendsto (fun n => tolerance n * Z n) atTop atTop := by
  refine ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < -(1/100) + 1)).comp Z_large).congr
    (fun n => ?_)
  simp [Function.comp,rpow_add Zp,tolerance]

lemma sizes (g : ℕ) :
    ∀ᶠ x in (fuel g).W.f, Size ((fuel g).cfg x) := by
  refine (fuel g).eventually_W.mpr (Eventually.of_forall (fun j => ?_))
  have h : ∀ᶠ n in atTop, ∀ i, 2 * scale n (j i) ≤ Z n := by
    rw [eventually_all]
    intro i
    filter_upwards [(poly_small (10*(j i+1))).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
    rw [div_le_iff₀ Zp] at hn
    unfold scale
    push_cast; linarith
  filter_upwards [h.filter_mono UFrame.omega_le_atTop] with n hn
  exact ⟨rfl,hn⟩

lemma indices (g : ℕ) : Tendsto (fun x => x.2) (fuel g).W.f atTop := (fuel g).W_n_top

lemma tiny (g : ℕ) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ x in (fuel g).W.f, Bench.Tiny ((fuel g).cfg x) w := by
  filter_upwards [sizes g,
    (indices g).eventually (Z_large.eventually (eventually_ge_atTop 2)),
    (indices g).eventually (Z_large.eventually (eventually_ge_atTop (1/w))),
    (indices g).eventually (tolerance_large.eventually (eventually_ge_atTop (max 2 w))),
    (indices g).eventually (tolerance_small.eventually (gt_mem_nhds zero_lt_one))]
    with x s two span big small
  rw [mul_comm] at big
  have z : 0 < Z x.2 := Zp
  change Bench.Tiny (n := x.2) _ _
  refine ⟨hw,by rw [s.eq]; norm_num, Real.rpow_pos_of_pos z _, small, s.delta, ?_, ?_,
    fun i => (s.meter i).trans ?_, s.meter _, two⟩
  · apply le_trans (mul_le_mul_of_nonneg_left s.age_le' hw.le)
    change w * (1 / Z x.2^2) ≤ _ * (1 / Z x.2)
    field_simp
    exact le_trans (le_max_right ..) big
  · rw [div_le_iff₀ z,mul_comm]
    exact (div_le_iff₀ hw).mp span
  · change 1 / Z x.2 ≤ _
    field_simp
    exact le_trans (le_max_left ..) big

lemma fine (g : ℕ) {r : ℝ} (hr : 0 < r) {V : Ax g → ℝ} (hv : ∀ i, 0 < V i) :
    ∀ᶠ x in (fuel g).W.f, Bench.Fine ((fuel g).cfg x) r V := by
  have h : ∀ᶠ n in atTop, ∀ i, 1 / Z n ≤ r * V i := by
    rw [eventually_all]
    exact fun i => (tendsto_const_nhds.div_atTop Z_large).eventually (ge_mem_nhds (mul_pos hr (hv i)))
  filter_upwards [sizes g, (indices g).eventually h,
    (indices g).eventually (tolerance_small.eventually (ge_mem_nhds hr))] with x s low tol
  exact ⟨hv,tol, fun i => (s.meter i).trans (low i)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
