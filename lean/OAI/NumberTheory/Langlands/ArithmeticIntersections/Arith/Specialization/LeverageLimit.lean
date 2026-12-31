module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Leverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Cut degree from leverage at one place

P1 realization:Q:leverage, going beyond the finite-degree quantitative
certificate (`Leverage`) used in Q:realize.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Filter Topology
variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
  (A : R.Bundle) [Coherent R]

/-- The modified net of Y is its original d plus X allowance minus a
nonnegative penalty, bounded below by t times either signed rank difference,
above by t times distance. -/
private lemma net_bill (X : A.Cut) {t : ℝ} (ht : 0 ≤ t) (Y : A.Cut) :
    ∃ p : ℝ,
      (s.strip 0 (2*t/v.weight) A X).form.rep.degree.net t Y =
        A.d Y + ↑(t*rk X - p) ∧
      0 ≤ p ∧ t*(rk Y - rk X) ≤ p ∧ t*(rk X - rk Y) ≤ p ∧ p ≤ t*dist Y X := by
  let sp' := s.sp 0 (2*t/v.weight) A
  let j := rk (sp' Y ⊓ sp' X)
  have ht' : 0 ≤ 2*t/v.weight := div_nonneg (by positivity) v.weight_pos.le
  have rk' (Z) : rk (sp' Z) = 2*t*rk Z := by
    rw [rk_sp, width, sub_zero, max_eq_left ht', mul_div_cancel₀ _ v.weight_pos.ne']
  have hx : j ≤ 2*t*rk X := (rk_mono inf_le_right).trans_eq (rk' X)
  have hy : j ≤ 2*t*rk Y := (rk_mono inf_le_left).trans_eq (rk' Y)
  refine ⟨t*rk X + t*rk Y - j, ?_, by linarith, by linarith, by linarith, ?_⟩
  · rw [Degree.net, Bundle.degree_apply]
    change (s.strip _ _ _ _).form.d Y - _ = _
    rw [strip, s.d_grow, min_eq_left ht', mul_zero, zero_add, Place.len,
      mul_div_cancel₀ _ v.weight_pos.ne']
    change A.d Y + ↑j - _ = _
    rw [add_sub_assoc, ← EReal.coe_sub]
    congr 2
    ring
  · have hl : sp' (Y ⊓ X) ≤ sp' Y ⊓ sp' X :=
      le_inf (s.sp_mono _ _ A inf_le_left) (s.sp_mono _ _ A inf_le_right)
    have h : 2*t*rk (Y ⊓ X) ≤ j := (rk' _).symm.trans_le (rk_mono hl)
    rw [show dist Y X = rdist Y X from rfl, rdist, gap, gap, inf_comm X Y]
    linarith

/-- Leverage limit for visible cuts, without density nor trimming hypotheses.
Use parameter t and window [0,2t/w]. -/
theorem tendsto_leveraged (X : A.Cut) (hx : A.Visible X) :
    Tendsto (fun t => (s.leveraged A X t : EReal)) atTop (𝓝 (A.d X)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ha.trans_le (by simpa using s.d_le_leveraged A ht X X)
  intro a ha
  obtain ⟨k, hk, hk'⟩ := EReal.exists_between_coe_real ha
  obtain ⟨ε, hε, hclose⟩ := Metric.eventually_nhds_iff.mp (Coherent.usc A X _ hk)
  obtain ⟨C, hC⟩ := Coherent.bounded A
  obtain ⟨W, hw, hdist⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
  rw [dist_comm] at hdist
  let d := (A.d W).toReal
  have hd : (d : EReal) = A.d W :=
    EReal.coe_toReal (A.degree.ne_top W) (Bundle.d_ne_bot.mpr hw)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((2*C-k-d)/(ε/2))] with t ht ht'
  refine lt_of_le_of_lt ?_ hk'
  rw [EReal.coe_le_coe_iff, leveraged, sub_le_iff_le_add]
  apply Degree.profit_le
  intro Y
  by_cases h : dist Y X < ε
  · obtain ⟨p, he, hp, -⟩ := s.net_bill A X ht Y
    rw [he, EReal.coe_add]
    exact add_le_add (hclose h).le (EReal.coe_le_coe_iff.mpr (by linarith))
  -- Y far from X. Supermodularity with W. Sup and inf between them
  -- must pay at least t times rank span; W pays little by proximity.
  obtain ⟨pw, ew, _, _, _, hw'⟩ := s.net_bill A X ht W
  obtain ⟨pu, eu, _, hu, -⟩ := s.net_bill A X ht (W ⊔ Y)
  obtain ⟨pl, el, _, _, hl, -⟩ := s.net_bill A X ht (W ⊓ Y)
  have g := (s.strip 0 (2*t/v.weight) A X).form.rep.degree.net_supermod t W Y
  rw [ew, ← hd, ← EReal.coe_add, eu, el] at g
  apply (EReal.addLECancellable_coe (d + (t*rk X - pw))).add_le_add_iff_left.mp
  refine g.trans ((add_le_add (add_le_add_left (hC _) _) (add_le_add_left (hC _) _)).trans ?_)
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [div_le_iff₀ (by positivity)] at ht'
  have j : ε/2 + dist W X ≤ dist W Y := by
    rw [dist_comm W Y]
    linarith [dist_triangle Y W X]
  rw [show dist W Y = rdist W Y from rfl, rdist_eq] at j
  linarith only [ht', hu, hl, hw', mul_le_mul_of_nonneg_left j ht]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
