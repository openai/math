module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Log value of the cosine zeta

We need the exponential zeta at 1, away from the trivial phase. After
multiplying the series by 1 − z (z is the phase), there is a summable
majorant uniform on |z| ≤ 1 and s real in [1,2]. Approach the edge via
s ↓ 1 or via |z| → 1 (at s = 1, where inside the disk we have log).
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass

open Complex HurwitzZeta Filter Set Topology
open scoped ComplexConjugate

private def b (n : ℕ) (s : ℝ) := ((n : ℝ) ^ s)⁻¹

private def term (n : ℕ) (q : ℂ × ℝ) : ℂ :=
  q.1 ^ (n + 2) * ↑(b (n + 1) q.2 - b (n + 2) q.2)

/-- (1 - z) times the series. -/
private def D (q : ℂ × ℝ) : ℂ :=
  q.1 - ∑' n, term n q

private theorem D_eq {z L : ℂ} {s : ℝ} (hs : s ≠ 0)
    (h : HasSum (fun n => z ^ n * b n s) L) :
    D (z, s) = (1 - z) * L := by
  have B0 : b 0 s = 0 := by simp [b, Real.zero_rpow hs]
  have B1 : b 1 s = 1 := by simp [b]
  have i := ((hasSum_nat_add_iff' 1).mpr h).mul_left z
  have j := (hasSum_nat_add_iff' 2).mpr h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, B0, B1, ofReal_zero,
    ofReal_one, mul_zero, add_zero, pow_one, mul_one, sub_zero, zero_add] at i j
  have k : HasSum (fun n => term n (z, s)) _ := (i.sub j).congr_fun (fun n => by
    simp only [term, ofReal_sub, pow_succ]
    ring)
  rw [D, k.tsum_eq]
  ring

private theorem bound {x s : ℝ} (hx : 1 ≤ x) (hs : s ∈ Icc 1 2) :
    |(x ^ s)⁻¹ - ((x + 1) ^ s)⁻¹| ≤ 2 * (1 / x ^ 2) := by
  have hp : 0 < x := by linarith
  have hp' : 0 < x ^ s := by positivity
  have hnn := Real.rpow_le_rpow hp.le (show x ≤ x + 1 by linarith) (zero_le_one.trans hs.1)
  rw [abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ (by positivity) hp').mpr hnn))]
  calc
    _ = (x ^ s)⁻¹ * (1 - (x / (x + 1)) ^ s) := by
      rw [Real.div_rpow hp.le (by positivity), mul_sub, mul_one, ← mul_div_assoc,
        inv_mul_cancel₀ hp'.ne', one_div]
    _ ≤ (x ^ s)⁻¹ * (1 - (x / (x + 1)) ^ 2) := by
      gcongr
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (by rw [div_le_one (by positivity)]; linarith) hs.2
    _ ≤ (x ^ s)⁻¹ * (2 / x) := by
      gcongr
      field_simp
      linarith
    _ ≤ x⁻¹ * (2 / x) := by
      gcongr
      exact Real.self_le_rpow_of_one_le hx hs.1
    _ = _ := by ring

private def zone : Set (ℂ × ℝ) := Metric.closedBall 0 1 ×ˢ Icc 1 2

private theorem cont : ContinuousOn D zone := by
  apply continuousOn_fst.sub
  apply continuousOn_tsum _ (((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow
    (p := 2)).mpr (by decide))).mul_left 2)
  · rintro n ⟨z, s⟩ ⟨hz, hs⟩
    rw [term, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    have h := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) (n := n + 2)
    apply (mul_le_of_le_one_left (abs_nonneg _) h).trans
    unfold b
    rw [show n + 2 = n + 1 + 1 from rfl, Nat.cast_add (n + 1), Nat.cast_one]
    exact bound (by exact_mod_cast Nat.succ_pos n) hs
  · intro n
    apply Continuous.continuousOn
    unfold term b
    fun_prop (disch := intros; first | positivity | left; positivity)

private theorem at_edge {X : Type} [TopologicalSpace X] {s : Set X} {x : X}
    (hx : x ∈ closure s) (f : X → ℂ × ℝ) (hf : Continuous f)
    (hm : MapsTo f (closure s) zone) (g : X → ℂ) (hg : ContinuousAt g x)
    (he : EqOn (D ∘ f) g s) : D (f x) = g x := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hc := (cont.comp hf.continuousOn hm _ hx).mono subset_closure
  refine tendsto_nhds_unique hc (hg.continuousWithinAt.tendsto.congr' ?_)
  exact eventually_nhdsWithin_of_forall (fun y hy => (he hy).symm)

private theorem from_disk {z : ℂ} (hz : ‖z‖ ≤ 1) (hs : 1 - z ∈ slitPlane) :
    D (z, 1) = (1 - z) * -log (1 - z) := by
  refine at_edge (s := Metric.ball 0 1) ?_ (fun t => (t, 1)) (by fun_prop)
    ?_ (fun t => (1 - t) * -log (1 - t)) ?_ ?_
  · rw [closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.mpr hz
  · rw [closure_ball _ one_ne_zero]
    exact fun _ ht => ⟨ht, le_rfl, by norm_num⟩
  · have h : ContinuousAt (fun t => 1 - t) z := by fun_prop
    exact h.mul (h.clog hs).neg
  · intro t ht
    refine D_eq one_ne_zero ((hasSum_taylorSeries_neg_log
      (mem_ball_zero_iff.mp ht)).congr_fun ?_)
    simp [b, div_eq_mul_inv]

variable {a : UnitAddCircle}
private abbrev z (a : UnitAddCircle) : ℂ := AddCircle.toCircle a

private theorem hz (a : UnitAddCircle) : ‖z a‖ ≤ 1 := by simp [z]

private theorem from_right (ha : a ≠ 0) :
    D (z a, 1) = (1 - z a) * expZeta a 1 := by
  refine at_edge (s := Ioc 1 2) ?_ (fun s => (z a, s)) (by fun_prop)
    ?_ (fun s => (1 - z a) * expZeta a s) ?_ ?_
  · rw [closure_Ioc (by norm_num)]
    exact ⟨le_rfl, by norm_num⟩
  · rw [closure_Ioc (by norm_num)]
    exact fun _ ht => ⟨mem_closedBall_zero_iff.mpr (hz a), ht⟩
  · exact continuousAt_const.mul (((differentiable_expZeta_of_ne_zero ha).continuous.comp
      continuous_ofReal).continuousAt)
  · clear ha
    induction a using Quotient.inductionOn with | _ r =>
    intro s hs
    refine D_eq (ne_of_gt (one_pos.trans hs.1)) ((hasSum_expZeta_of_one_lt_re r
      (show 1 < re ↑s from hs.1)).congr_fun fun n => ?_)
    rw [b, ofReal_inv, ofReal_cpow (by positivity), ofReal_natCast, div_eq_mul_inv]
    congr 1
    rw [z, AddCircle.toCircle_apply_mk, Circle.coe_exp, ← exp_nat_mul, div_one]
    push_cast
    congr 1
    ring

private theorem re_z (a : UnitAddCircle) : 0 ≤ (1 - z a).re :=
  sub_nonneg.mpr ((re_le_norm _).trans (hz a))

private theorem slit (ha : a ≠ 0) : 1 - z a ∈ slitPlane := by
  rcases (re_z a).lt_or_eq with h|h
  · exact Or.inl h
  right
  intro hi
  have e : z a = 1 := (sub_eq_zero.mp (Complex.ext h.symm hi)).symm
  exact ha (AddCircle.injective_toCircle one_ne_zero (by
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext e))

theorem exponential_one (ha : a ≠ 0) :
    expZeta a 1 = -log (1 - AddCircle.toCircle a) :=
  mul_left_cancel₀ (slitPlane_ne_zero (slit ha))
    ((from_right ha).symm.trans (from_disk (hz a) (slit ha)))

theorem cosine_one (ha : a ≠ 0) :
    cosZeta a 1 = -↑(Real.log ‖(1 : ℂ) - AddCircle.toCircle a‖) := by
  have h := log_conj _ ((arg_lt_pi_iff.mpr (Or.inl (re_z a))).ne)
  rw [z, map_sub, map_one] at h
  rw [cosZeta_eq, exponential_one ha, exponential_one (neg_ne_zero.mpr ha),
    AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, h,
    ← neg_add, add_conj, log_re, ofReal_mul, ofReal_ofNat]
  ring

theorem completed_zero (ha : a ≠ 0) :
    completedHurwitzZetaEven a 0 = -↑(Real.log ‖(1 : ℂ) - AddCircle.toCircle a‖) := by
  rw [← cosine_one ha, cosZeta, Function.update_of_ne one_ne_zero, Gammaℝ_one, div_one,
    ← completedHurwitzZetaEven_one_sub, sub_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass
