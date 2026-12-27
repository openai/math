module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinEuler
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Zeta
open Common ArtinRep Complex Filter
open scoped Topology

variable {s : ℂ}

private lemma analytic (w : ℂ) :
    AnalyticAt ℂ (fun z => z * (z-1) * completedRiemannZeta₀ z + 1) w :=
  ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
    (differentiable_completedZeta₀.analyticAt w)).add analyticAt_const

def Z : MFunc :=
  .ofEntire (fun w => w * (w-1) * completedRiemannZeta₀ w + 1)
    analytic
    ⟨0, by simp⟩

lemma Z_eq (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Z s = s * (s-1) * completedRiemannZeta s := by
  change _ * completedRiemannZeta₀ _ + _ = _
  rw [completedRiemannZeta_eq]
  have := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

/-- Trivial-type completion. -/
lemma xi_triv : xi (triv ℚ) = Z := by
  apply MFunc.continuation_eq
  intro w hw
  -- Euler product
  have hL : (triv ℚ).euler.L w = riemannZeta w := by
    simp_rw [Euler.L, triv_D]
    exact riemannZeta_eulerProduct_tprod hw
  have h0 := ne_zero_of_one_lt_re hw
  have h1 : w ≠ 1 := by rintro rfl; simp at hw
  rw [Z_eq h0 h1]
  simp [raw, Y, arch, hL, riemannZeta_def_of_ne_zero h0]
  have := Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hw)
  field_simp

private def term (n : ℕ) (s : ℂ) := ((↑((n:ℝ) + 1) : ℂ)) ^ (-s)
private def pair (n : ℕ) (s : ℂ) := term (2*n) s - term (2*n+1) s
private def eta (s : ℂ) := ∑' n, pair n s

private lemma pair_bound (n : ℕ) {σ M : ℝ} (hσ : 0 < σ) (hs : σ < s.re) (hM : ‖s‖ < M) :
    ‖pair n s‖ ≤ M * ((n:ℝ)+1)^(-σ-1) := by
  let U := Set.Ici ((n:ℝ)+1)
  let f := fun x : ℝ => (x:ℂ)^(-s)
  have d (x:ℝ) (hx : (n:ℝ)+1 ≤ x) : HasDerivAt f (-s * (x:ℂ)^(-s-1)) x := by
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    simpa using ((hasDerivAt_id' (x:ℂ)).cpow_const (c := -s) (.inl hx0)).comp_ofReal
  have b (x:ℝ) (hx : (n:ℝ)+1 ≤ x) : ‖deriv f x‖ ≤ M * ((n:ℝ)+1)^(-σ-1) := by
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [(d x hx).deriv, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, neg_re, one_re]
    refine mul_le_mul hM.le ?_ (by positivity) ((norm_nonneg _).trans hM.le)
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hx (show -s.re - 1 ≤ 0 by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith))
  have hn := n.cast_nonneg (α := ℝ)
  have hx : (((2*n:ℕ)+1:ℕ):ℝ) + 1 ∈ U := by dsimp [U]; simp; linarith
  have hy : ((2*n:ℕ):ℝ) + 1 ∈ U := by dsimp [U]; simp; linarith
  have h := (convex_Ici _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (d x hx).differentiableAt) b hx hy
  rwa [show ((2*n:ℕ):ℝ)+1 - (((2*n+1:ℕ):ℝ)+1) = -1 by push_cast; ring, norm_neg, norm_one, mul_one] at h

private lemma eta_good (hs : 0 < s.re) :
    HasSum (fun n => pair n s) (eta s) ∧ AnalyticAt ℂ eta s := by
  obtain ⟨σ, hσ, hs⟩ := exists_between hs
  obtain ⟨M, hM⟩ := exists_gt ‖s‖
  let U := {w : ℂ | σ < w.re ∧ ‖w‖ < M}
  have hu : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hb : Summable (fun n : ℕ => M * ((n:ℝ)+1)^(-σ-1)) := by
    have h : Summable (fun n : ℕ => (n:ℝ)^(-σ-1)) := Real.summable_nat_rpow.mpr (by linarith)
    simpa using ((summable_nat_add_iff 1).mpr h).mul_left M
  refine ⟨(hb.of_norm_bounded (fun n => pair_bound n hσ hs hM)).hasSum, ?_⟩
  refine (differentiableOn_tsum_of_summable_norm hb ?_ hu
    (fun n w hw => pair_bound n hσ hw.1 hw.2)).analyticAt (hu.mem_nhds ⟨hs,hM⟩)
  intro n
  have h (m) : Differentiable ℂ (term m) := by
    unfold term
    exact (differentiable_const _).cpow differentiable_id.neg fun _ => .inl (by rw [ofReal_re]; positivity)
  exact ((h _).sub (h _)).differentiableOn

private lemma eta_right (hs : 1 < s.re) : eta s = (1 - (2:ℂ)^(1-s)) * riemannZeta s := by
  have ht : HasSum (fun n => term n s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simpa [term, cpow_neg, one_div] using
      ((summable_nat_add_iff 1).mpr (summable_one_div_nat_cpow.mpr hs)).hasSum
  have ho : HasSum (fun n => term (2*n+1) s) ((2:ℂ)^(-s) * riemannZeta s) := by
    refine (ht.mul_left _).congr_fun ?_
    intro n
    have h := mul_cpow_ofReal_nonneg (a := 2) (b := (n:ℝ)+1) (by norm_num) (by positivity) (-s)
    unfold term
    push_cast at h ⊢
    rw [← h]; ring_nf
  have he : Summable (fun n => term (2*n) s) :=
    ht.summable.comp_injective (i := fun n => 2*n) (by intro i j hij; dsimp at hij; omega)
  have h := (HasSum.even_add_odd (f := fun n => term n s) he.hasSum ho).unique ht
  rw [(eta_good (zero_lt_one.trans hs)).1.unique (he.hasSum.sub ho),
    sub_eq_add_neg (1:ℂ) s, cpow_add _ _ (by norm_num), cpow_one]
  linear_combination h

private lemma eta_eq (hs : 0 < s.re) :
    s * (s-1) * eta s = Z s * (Gammaℝ s)⁻¹ * (1 - (2:ℂ)^(1-s)) := by
  have ha : AnalyticOnNhd ℂ (fun w : ℂ => w * (w-1) * eta w) {w | 0 < w.re} :=
    fun w hw => (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (eta_good hw).2
  have d : Differentiable ℂ (fun w : ℂ => (2:ℂ)^(1-w)) :=
    (differentiable_const _).cpow ((differentiable_const _).sub differentiable_id)
      fun _ => .inl (by norm_num)
  have hb : AnalyticOnNhd ℂ
      (fun w : ℂ => Z w * (Gammaℝ w)⁻¹ * (1 - (2:ℂ)^(1-w))) {w | 0 < w.re} :=
    fun w _ => ((analytic w).mul (differentiable_Gammaℝ_inv.analyticAt w)).mul
      (analyticAt_const.sub (d.analyticAt w))
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_halfSpace_re_gt _).isPreconnected (z₀ := 2) (by simp) ?_ hs
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2:ℂ).re by norm_num))] with w hw
  have hn := ne_zero_of_one_lt_re hw
  rw [eta_right hw, riemannZeta_def_of_ne_zero hn, Z_eq hn (by rintro rfl; simp at hw),
    div_eq_mul_inv]
  ring

private lemma eta_pos {x : ℝ} (hx : 0 < x) : 0 < (eta x).re := by
  have h (n : ℕ) : 0 < (pair n x).re := by
    have ht (m) : (term m x).re = ((m:ℝ)+1)^(-x) := by
      rw [term, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_re]
    rw [pair, sub_re, ht, ht, sub_pos]
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by simp) (neg_neg_of_pos hx)
  have he := hasSum_re (eta_good (s := x) hx).1
  rw [← he.tsum_eq]
  exact he.summable.tsum_pos (fun n => (h n).le) 0 (h 0)

lemma Z_ne {x : ℝ} (hx : 0 < x) (hx' : x < 1) : Z x ≠ 0 := by
  intro hz
  have hn0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hn1 : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx'.ne)
  have he := eta_eq (s := x) hx
  rw [hz, zero_mul, zero_mul] at he
  replace he := (mul_eq_zero.mp he).resolve_left (mul_ne_zero hn0 hn1)
  simpa [he] using eta_pos hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Zeta
