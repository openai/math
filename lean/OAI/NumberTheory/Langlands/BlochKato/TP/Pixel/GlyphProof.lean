module

import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.LieInstance

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
public import Mathlib.Analysis.Matrix.Normed

/-!
# Pixel: Lipschitz Rotor movement

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open scoped Matrix.Norms.Operator NNReal
open Real

private theorem root_bound {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (x : A)
    {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) (hs : d ≤ δ)
    (h : ∀ k : ℕ, k * d ≤ 2*δ → ‖x^k-1‖ ≤ 1/2) :
    δ * ‖x-1‖ ≤ d := by
  by_contra! bad
  obtain ⟨n,large,small⟩ : ∃ n : ℕ, 1 < n * ‖x-1‖ ∧ n * d ≤ 2 * δ := by
    rcases hd.eq_or_lt with e | e
    · subst d
      obtain ⟨n,h⟩ := exists_nat_gt (1 / ‖x-1‖)
      exact ⟨n,(div_lt_iff₀ (pos_of_mul_pos_right bad hδ.le)).mp h, by linarith⟩
    refine ⟨⌈δ/d⌉₊, ?_, ?_⟩
    · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (norm_nonneg _))
      rw [div_mul_eq_mul_div,lt_div_iff₀ e]
      linarith
    · have := Nat.ceil_lt_add_one (div_nonneg hδ.le e.le)
      nlinarith [div_mul_cancel₀ δ e.ne']

  have ineq : ‖∑ k ∈ Finset.range n, (x^k - 1)‖ ≤ n * (1/2) := by
    refine (norm_sum_le _ _).trans ?_
    have step (k) (hk : k ∈ Finset.range n) : ‖x^k - 1‖ ≤ 1/2 :=
      h k (le_trans (mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Finset.mem_range.mp hk).le) hd) small)
    simpa using Finset.sum_le_sum step
  have i := (norm_mul_le _ (x-1)).trans (mul_le_mul_of_nonneg_right ineq (norm_nonneg _))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, sub_mul, geom_sum_mul,
     smul_mul_assoc, one_mul, ← Nat.cast_smul_eq_nsmul ℝ] at i
  have j : ‖(n:ℝ) • (x-1)‖ ≤ 1/2 + n * (1/2) * ‖x-1‖ := by
    refine le_trans ?_ (add_le_add (h n small) i)
    simpa using norm_sub_le (x^n-1) (x^n-1 - (n:ℝ) • (x-1))
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at j
  linarith

variable {J : Type} [Fintype J]

private lemma entry (A : Matrix J J ℝ) (i j : J) : |A i j| ≤ ‖A‖ := by
  change ‖A i j‖₊ ≤ ‖A‖₊
  rw [Matrix.linfty_opNNNorm_def]
  exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.single_le_sum
    (fun k _ => (zero_le : 0 ≤ ‖A i k‖₊)) (Finset.mem_univ j))


variable {K : Type} [Group K] [TopologicalSpace K]
  {p : ℕ} [Fact p.Prime] [DecidableEq J] {R : Rotor K p J} {l : LieQuotient K}

private lemma stepBound (s : R.Sound) (ls : R.Lesser l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : TimeGroup K) (X : LieAlg l.G) (d : ℝ),
      l.proj z.2 = X.exp → |z.1.toAdd| + ‖X‖ ≤ d → d ≤ δ →
      δ * ‖R.X z - 1‖ ≤ d := by
  choose pre hpre using l.proj_surjective
  let m k := R.U (pre k)
  have mm (k) : m (l.proj k) = R.U k := ls _ _ (hpre _)
  have cm : Continuous m := by
    apply l.isQuotientMap_proj.continuous_iff.mpr
    have e : m ∘ l.proj = R.U := funext mm
    rw [e]
    exact s.U_continuous
  let f (q : ℝ × LieAlg l.G) := exp (R.rate * q.1) • m q.2.exp
  have cf : Continuous f :=
    (continuous_const.mul continuous_fst).rexp.smul
      (cm.comp (LieAlg.continuous_exp.comp continuous_snd))
  have f0 : f 0 = 1 := by
    have m1 : m 1 = 1 := by simpa [s.U_one] using mm 1
    simp [f,m1]
  obtain ⟨r,r0,w⟩ := Metric.continuous_iff.mp cf 0 (1/2) (by norm_num)

  refine ⟨r/3, by positivity, ?_⟩
  intro z X d e bound small
  refine root_bound _ (by positivity) ((by positivity : 0 ≤ |z.1.toAdd| + ‖X‖).trans bound) small ?_
  intro k kd
  have id : R.X z ^ k = f ((z^k).1.toAdd, k • X) := by
    let mon : TimeGroup K →* Matrix J J ℝ := ⟨⟨R.X,s.X_one⟩,s.X_mul⟩
    rw [show R.X z ^ k = R.X (z^k) from (map_pow mon _ _).symm,s.X_time]
    dsimp only [f]
    rw [← mm]
    simp [LieAlg.exp_nsmul,e]
  rw [id,← f0, ← dist_eq_norm]
  apply le_of_lt
  apply w
  rw [dist_zero_right,Prod.norm_def]
  dsimp only
  rw [show (z^k).1.toAdd = k • z.1.toAdd by simp, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ,norm_smul,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs]
  calc
    _ ≤ (k:ℝ) * d := by
      apply max_le
      · gcongr
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans bound
      · gcongr
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans bound
    _ < r := by linarith


variable [CompactSpace K]

private theorem g (s : R.Sound) (ls : R.Lesser l) (i j : J) :
    Letter l (fun z => R.X z i j) := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn s.U_continuous.continuousOn
  have b0 : 0 ≤ B := (norm_nonneg _).trans (b 1 trivial)
  obtain ⟨δ,hδ,w⟩ := stepBound s ls
  let C := max (max 1 |R.rate|) (max B (2*B/δ))
  have rate : |R.rate| ≤ C := le_trans (le_max_right ..) (le_max_left ..)
  have bc : B ≤ C := le_trans (le_max_left ..) (le_max_right ..)
  have c0 := b0.trans bc
  have sup (x : TimeGroup K) (t : ℝ) (xt : |x.1.toAdd| ≤ t) :
      ‖R.X x‖ ≤ B * exp (C*t) := by
    rw [s.X_time, norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
    gcongr ?_ * exp ?_
    · exact b _ trivial
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
  refine ⟨C,(le_max_left ..).trans (le_max_left ..),?_,?_,?_⟩
  · exact (s.X_continuous.matrix_elem _ _)
  · intro x
    exact (entry _ _ _).trans ((sup x _ le_rfl).trans (by gcongr))
  intro x y X e

  let d := |x.1.toAdd - y.1.toAdd| + ‖X‖
  let t := max |x.1.toAdd| |y.1.toAdd|
  rw [abs_sub_comm]
  refine (entry (R.X y - R.X x) i j).trans ?_
  have dc : 2 * B ≤ C * δ := (div_le_iff₀ hδ).mp ((le_max_right ..).trans (le_max_right ..))
  rcases le_total δ d with h|h
  · calc
      _ ≤ B * exp (C*t) + B * exp (C*t) :=
        (norm_sub_le _ _).trans (add_le_add (sup y _ (le_max_right ..)) (sup x _ (le_max_left ..)))
      _ = (2*B) * exp (C*t) := by ring
      _ ≤ (C*d) * exp (C*t) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact dc.trans (mul_le_mul_of_nonneg_left h c0)
      _ = _ := mul_right_comm ..
  obtain ⟨z,ez,tz,nz⟩ : ∃ z : TimeGroup K, l.proj z.2 = X.exp ∧
      z.1.toAdd = y.1.toAdd - x.1.toAdd ∧
      ‖R.X y - R.X x‖ ≤ ‖R.X x‖ * ‖R.X z - 1‖ := by
    rcases e with e | e

    · refine ⟨x⁻¹*y,e,by simp [sub_eq_add_neg,add_comm],?_⟩
      have m := norm_mul_le (R.X x) (R.X (x⁻¹*y)-1)
      rwa [mul_sub,mul_one,← s.X_mul,mul_inv_cancel_left] at m
    · refine ⟨y*x⁻¹,e,by simp [sub_eq_add_neg],?_⟩
      rw [mul_comm]
      have m := norm_mul_le (R.X (y*x⁻¹)-1) (R.X x)
      rwa [sub_mul,one_mul,← s.X_mul,inv_mul_cancel_right] at m
  calc
    _ ≤ (B * exp (C*t)) * ‖R.X z-1‖ := nz.trans (mul_le_mul_of_nonneg_right
      (sup x _ (le_max_left ..)) (norm_nonneg _))
    _ ≤ ((C*δ) * exp (C*t)) * ‖R.X z-1‖ := by
      have : B ≤ C*δ := (by linarith : B ≤ 2*B).trans dc
      gcongr
    _ = C * exp (C*t) * (δ * ‖R.X z-1‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (w z X d ez (by rw [tz,abs_sub_comm]) h) (by positivity)

theorem glyphAPI : GlyphAPI K := ⟨fun s ls => g s ls⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

