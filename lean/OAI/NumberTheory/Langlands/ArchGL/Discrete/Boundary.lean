module

public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Rep
import OAI.Analysis.Langlands.InversionAE
import OAI.NumberTheory.Langlands.HilbRep.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Boundary functional for discrete series

The boundary distribution is a limit of coherent vectors coming to the real point 0
from both sides, suitably rescaled. The stabilizer (lower Borel) acts there on the limit
by an explicit character.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Analysis.Langlands

open Two Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable (k : ℕ)

/-- Integration weight, with sign chosen to get the desired parity. -/
@[expose] def weight (x : ℝ) : ℂ :=
  (↑(x / |x|) : ℂ)^(k+1) * (Real.sqrt |x| : ℂ)^k

/-- Boundary functional. -/
@[expose] def boundary (v : H) : ℂ := ∫ x, weight k x * v x

/-- Integrability condition for the boundary functional. -/
@[expose] def FiniteWeight (v : H) : Prop :=
  Integrable (fun x => weight k x * v x)

lemma boundary_smul (c : ℂ) (v : H) :
    boundary k (c • v) = c * boundary k v := by
  rw [boundary, boundary, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c v] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  ring

lemma boundary_zero_test (v : H) (hv : FiniteWeight k v)
    (h : ∀ t, boundary k ((rep k).ρ (upper t) v) = 0) : v = 0 := by
  have H' : (fun x => weight k x * v x) =ᵐ[volume] (fun x => 0) := by
    apply ae_eq_of_angFT_eq hv (integrable_zero ..)
    funext t
    change _ = angFT (fun _ : ℝ => (0 : ℂ)) t
    rw [angFT_zero_left, ← h t, angFT_eq_integral, ← mul_one (upper t),
      ← torus_one, rho_mir]
    apply integral_congr_ae
    filter_upwards [coe_mir 1 t v] with x hx
    rw [hx]
    simp [factor]
    ring
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
  have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [H', hz] with x hx hx'
  have : weight k x ≠ 0 := by simp [weight, hx']
  exact (mul_eq_zero.mp hx).resolve_left this

private def scale (t : ℝˣ) : ℂ :=
  ((Real.sqrt |(t:ℝ)| : ℂ) / (t:ℝ))^(k+1)

private def oneSide (g : G) (t : ℝˣ) (x : ℝ) : ℂ :=
  scale k t * wave k (g * torus t) x

private lemma root_mul {a t x : ℝ} (h : 0 < a*t*x) :
    (Real.sqrt |t| / t) * Real.sqrt |a*t| =
      (a / Real.sqrt |a|) * (x / |x|) := by
  obtain ⟨⟨ha,ht⟩,hx⟩ := show (a ≠ 0 ∧ t ≠ 0) ∧ x ≠ 0 by simpa using h.ne'
  rw [div_mul_eq_mul_div, div_mul_div_comm, div_eq_div_iff ht (by simp [ha,hx])]
  calc
    _ = (Real.sqrt |a*t|)^2 * |x| := by
      rw [abs_mul, Real.sqrt_mul (abs_nonneg _)]
      ring
    _ = a*t*x := by rw [Real.sq_sqrt (abs_nonneg _), ← abs_mul, abs_of_pos h]
    _ = _ := by ring

private def amp (g : G) (t : ℝˣ) : ℂ :=
  (D g / (Real.sqrt |D g| : ℂ)) / den (g * torus t)

private lemma oneSide_active (g : G) (t : ℝˣ) (x : ℝ) (h : 0 < D g * t * x) :
    oneSide k g t x =
      (amp g t)^(k+1) * weight k x * exp (-z (g * torus t) * x) := by
  have ht : D (torus t) = t := by rw [D, torus_det]
  rw [oneSide, scale, wave, D_mul, ht, ite_eq_left h,
    show D g * t * x = |D g * t| * |x| by rw [← abs_mul, abs_of_pos h],
    Real.sqrt_mul (abs_nonneg _), ofReal_mul, amp, weight]
  have hr := congrArg ofReal (root_mul h)
  push_cast at hr ⊢
  suffices ∀ a b c d e r s : ℂ, a*b = r*s →
      a^(k+1) * (b * (b*c)^k / d^(k+1) * e) =
      (r/d)^(k+1) * (s^(k+1) * c^k) * e by exact this _ _ _ _ _ _ _ hr
  intro a b c d e r s hrs
  rw [div_pow, ← mul_assoc (_ / _) _ _, div_mul_eq_mul_div (r ^ _), ← mul_pow, ← hrs]
  ring

private lemma oneSide_inactive (g : G) (t : ℝˣ) (x : ℝ) (h : ¬ 0 < D g * t * x) :
    oneSide k g t x = 0 := by
  have ht : D (torus t) = t := by rw [D, torus_det]
  rw [oneSide, wave, D_mul, ht, ite_eq_right h, mul_zero]

private def both (g : G) (t : ℝˣ) (x : ℝ) :=
  oneSide k g t x + oneSide k g (-t) x

private def active (g : G) (t : ℝˣ) (x : ℝ) : ℝˣ :=
  if 0 < D g * t * x then t else -t

private lemma both_active (g : G) (t : ℝˣ) {x : ℝ} (hx : x ≠ 0) :
    let u := active g t x
    0 < D g * u * x ∧
    both k g t x = (amp g u)^(k+1) * weight k x * exp (-z (g * torus u) * x) := by
  have hn : D g * t * x ≠ 0 := mul_ne_zero (mul_ne_zero (D_ne g) t.ne_zero) hx
  dsimp only
  rw [both, active]
  split
  next h =>
    refine ⟨h, ?_⟩
    rw [oneSide_active _ _ _ _ h, oneSide_inactive, add_zero]
    simpa using h.le
  next h =>
    have h' : 0 < D g * ↑(-t) * x := by simpa using (lt_of_le_of_ne (not_lt.mp h) hn)
    exact ⟨h', by rw [oneSide_inactive _ _ _ _ h, zero_add, oneSide_active _ _ _ _ h']⟩

private def seqT (n : ℕ) : ℝˣ := Units.mk0 (1 / (n+1 : ℝ)) (by positivity)

private lemma active_tendsto (g : G) (x : ℝ) :
    Tendsto (fun n => (active g (seqT n) x : ℝ)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  apply tendsto_one_div_add_atTop_nhds_zero_nat.congr
  intro n
  change (seqT n : ℝ) = _
  rw [active]
  have : 0 < (seqT n : ℝ) := by show 0 < 1 / (n+1 : ℝ); positivity
  split <;> simp [abs_of_pos this]

variable {g : G} (hg : g 0 1 = 0)
include hg

private lemma diag :
    D g = g 0 0 * g 1 1 ∧ g 1 1 ≠ 0 := by
  have e : D g = g 0 0 * g 1 1 := by rw [D_formula, hg]; ring
  exact ⟨e, right_ne_zero_of_mul (e ▸ D_ne g)⟩

omit hg in
private lemma den_mul_torus (g : G) (u : ℝˣ) :
    den (g * torus u) = g 1 1 + (g 1 0 : ℂ) * (u:ℝ) * I := by
  simp [den, Matrix.mul_apply, Fin.sum_univ_two]

private lemma both_tendsto {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n => both k g (seqT n) x) atTop
      (𝓝 (((g 0 0 : ℂ) / Real.sqrt |D g|)^(k+1) * weight k x)) := by
  let u := fun n => active g (seqT n) x
  have hu : Tendsto (fun n => ((u n : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using (active_tendsto g x).ofReal
  have hden : Tendsto (fun n => den (g * torus (u n))) atTop (𝓝 (g 1 1 : ℂ)) := by
    simp_rw [den_mul_torus]
    simpa using (((hu.const_mul (g 1 0 : ℂ)).mul_const I).const_add (g 1 1 : ℂ))
  have hdn : (g 1 1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (diag hg).2
  have ha : Tendsto (fun n => amp g (u n)) atTop (𝓝 ((g 0 0 : ℂ) / Real.sqrt |D g|)) := by
    have e : (D g / (Real.sqrt |D g| : ℂ)) / g 1 1 = (g 0 0 : ℂ) / Real.sqrt |D g| := by
      rw [div_right_comm, (diag hg).1, ofReal_mul, mul_div_cancel_right₀ _ hdn]
    rw [← e]
    exact tendsto_const_nhds.div hden hdn
  have hz : Tendsto (fun n => z (g * torus (u n))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n => num (g * torus (u n))) atTop (𝓝 0) := by
      simpa [num, Matrix.mul_apply, Fin.sum_univ_two, hg] using hu.const_mul (g 0 0 : ℂ)
    simpa [z] using! hnum.div hden hdn
  simp_rw [fun n => (both_active k g (seqT n) hx).2]
  simpa using ((ha.pow (k+1)).mul_const (weight k x)).mul
    (hz.neg.mul_const (x : ℂ)).cexp

private lemma both_bound : ∃ C : ℝ, ∀ (t : ℝˣ) (x : ℝ), x ≠ 0 →
    ‖both k g t x‖ ≤ C * ‖weight k x‖ := by
  refine ⟨(‖D g / (Real.sqrt |D g| : ℂ)‖ / |g 1 1|)^(k+1), fun t x hx => ?_⟩
  let u := active g t x
  obtain ⟨hu, he⟩ := both_active k g t hx
  rw [he, norm_mul, norm_mul, norm_pow]
  have hb : |g 1 1| ≤ ‖den (g * torus u)‖ := by
    simpa [den_mul_torus] using abs_re_le_norm (den (g * torus u))
  have he' : ‖exp (-z (g * torus u) * x)‖ ≤ 1 := by
    have : D (torus u) = u := by rw [D, torus_det]
    rw [norm_exp, Real.exp_le_one_iff, neg_mul, neg_re, neg_nonpos, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero,
      z_re, D_mul, this, div_mul_eq_mul_div]
    exact div_nonneg hu.le (normSq_nonneg _)
  refine (mul_le_of_le_one_right (by positivity) he').trans ?_
  rw [amp, norm_div]
  have : 0 < |g 1 1| := abs_pos.mpr (diag hg).2
  gcongr

omit hg in
private def packets (n : ℕ) : H :=
  scale k (seqT n) • e k (torus (seqT n)) + scale k (-seqT n) • e k (torus (-seqT n))

omit hg in
private lemma packets_ae (g : G) (n : ℕ) :
    (show H from (rep k).ρ g (packets k n)) =ᵐ[volume] both k g (seqT n) := by
  let a := fun t : ℝˣ => e k (g * torus t)
  have h (t : ℝˣ) : (scale k t • a t : H) =ᵐ[volume] oneSide k g t := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [coe_e k (g * torus t)] with x hx
    change scale k t * e k (g * torus t) x = _
    rw [hx]
    rfl
  rw [packets, map_add, map_smul, map_smul, rho_e, rho_e]
  exact (Lp.coeFn_add ..).trans ((h _).add (h _))

private lemma packets_tendsto {v : H} (hv : FiniteWeight k v) :
    Tendsto (fun n => ⟪(rep k).ρ g (packets k n), v⟫_ℂ) atTop
      (𝓝 (((g 0 0 : ℂ) / Real.sqrt |D g|)^(k+1) * boundary k v)) := by
  obtain ⟨C,hC⟩ := both_bound k hg
  let V := fun n => (show H from (rep k).ρ g (packets k n))
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  unfold FiniteWeight at hv
  change Tendsto (fun n => ⟪V n, v⟫_ℂ) _ _
  simp_rw [L2.inner_def, boundary, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (L2.integrable_inner (V n) v).aestronglyMeasurable)
    (hv.norm.const_mul C) (fun n => ?_) ?_
  · filter_upwards [packets_ae k g n, hn] with x hx hx'
    change V n x = _ at hx
    rw [hx, norm_mul, ← mul_assoc]
    exact (norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (hC _ x hx') (norm_nonneg _))
  · filter_upwards [ae_all_iff.mpr (packets_ae k g), hn] with x hx hx'
    change ∀ n, V n x = _ at hx
    simp_rw [hx]
    have h := (both_tendsto k hg hx').inner (𝕜 := ℂ) (tendsto_const_nhds (x := v x))
    simpa [RCLike.inner_apply', weight, mul_assoc, mul_left_comm, mul_comm] using h

omit hg in
private lemma packets_tendsto_one {v : H} (hv : FiniteWeight k v) :
    Tendsto (fun n => ⟪packets k n, v⟫_ℂ) atTop (𝓝 (boundary k v)) := by
  have h := packets_tendsto k (g := 1) (by simp) hv
  have h' := h.congr (f₂ := fun n => ⟪packets k n, v⟫_ℂ)
    (fun n => congrArg (fun w : H => ⟪w,v⟫_ℂ) ((rep k).ρ_one _))
  simpa using h'

omit hg in
lemma boundary_limit : ∃ P : ℕ → H, ∀ v, FiniteWeight k v →
    Tendsto (fun n => ⟪P n, v⟫_ℂ) atTop (𝓝 (boundary k v)) :=
  ⟨packets k, fun _ => packets_tendsto_one k⟩

lemma boundary_lower {v : H} (hv : FiniteWeight k v) (hv' : FiniteWeight k ((rep k).ρ g v)) :
    boundary k ((rep k).ρ g v) =
      ((Real.sqrt |D g| : ℂ) / g 0 0)^(k+1) * boundary k v := by
  have h := packets_tendsto k hg hv'
  simp_rw [(unitary k).inner] at h
  obtain ⟨hd,_⟩ := diag hg
  have ha := left_ne_zero_of_mul (hd ▸ D_ne g)
  rw [tendsto_nhds_unique (packets_tendsto_one k hv) h,
    ← mul_assoc, ← mul_pow, div_mul_div_cancel₀ (ofReal_ne_zero.mpr ha),
    div_self (by simpa using D_ne g), one_pow, one_mul]

end OAI.NumberTheory.Langlands.ArchGL.Discrete
