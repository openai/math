module

public import OAI.NumberTheory.Langlands.AbsGal.Abs
import OAI.NumberTheory.Langlands.AbsGal.SafeRoot
import OAI.NumberTheory.Langlands.PadicIndices

/-!
# Break bound for root towers

Local-field ingredient of Paper 9 LOCAL Kummer comparison.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Langlands Ram Polynomial Finset

variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "L" => AlgClosure ℚ_[p]

private lemma get_poly (y : L) :
    ∃ P : L[X], (∀ n, ‖P.coeff n‖ ≤ 1) ∧ (∀ τ : AbsGal K, P.eval (τ y) = 0)
      ∧ (derivative P).eval y ≠ 0 := by
  classical
  let Q := (minpoly K y).map (algebraMap K L)
  have hd : (derivative Q).eval y ≠ 0 := by
    rw [show Q = _ from rfl, derivative_map, eval_map_algebraMap]
    exact (Algebra.IsSeparable.isSeparable K y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hq : Q ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨j,hj,hm⟩ := exists_max_image Q.support (fun j => ‖Q.coeff j‖)
    (nonempty_iff_ne_empty.mpr (by simpa))
  rw [mem_support_iff] at hj
  refine ⟨C (Q.coeff j)⁻¹ * Q, ?_, ?_, ?_⟩
  · intro i
    rw [coeff_C_mul]
    by_cases h : Q.coeff i = 0
    · simp [h]
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hj), mul_one]
    exact hm i (mem_support_iff.mpr h)
  · intro τ
    rw [eval_mul, show Q = _ from rfl, eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval,
      map_zero, mul_zero]
  · rw [derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hj) hd

private lemma depth_p : depth K (p : L) = 1 := by
  rw [← depth_uniformizer K, depth_eq_depth, ← map_natCast (algebraMap K L),
    norm_algebraMap'', norm_uniformizer_padic, Padic.norm_p]

private lemma torsion {ζ : L} (hpow : ζ ^ p = 1) (hne : ζ ≠ 1) :
    depth K (1 - ζ) ≤ 1 := by
  have hz : ‖ζ‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := p) hp.out.pos.ne' (by norm_num)
    rw [← norm_pow, hpow, norm_one, one_pow]
  have h (k : ℕ) : ‖(k : L) - ∑ i ∈ range k, ζ ^ i‖ ≤ ‖1 - ζ‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [geom_sum_succ, Nat.cast_succ,
        show ∀ s : L, k + 1 - (ζ * s + 1) = (k - s) * ζ + k * (1 - ζ) from fun _ => by ring]
      apply (IsUltrametricDist.norm_add_le_max ..).trans
      rw [norm_mul, norm_mul]
      refine max_le (mul_le_of_le_one_right (norm_nonneg _) hz |>.trans ih)
        (mul_le_of_le_one_left (norm_nonneg _) ?_)
      exact IsUltrametricDist.norm_natCast_le_one ..
  rw [← depth_p (p := p), depth_le_depth]
  simpa [geom_sum_eq hne, hpow] using h p

private lemma step {y : L} (hy : ‖y‖ ≤ 1) (P : L[X])
    (hc : ∀ j, ‖P.coeff j‖ ≤ 1) (hr : ∀ τ : AbsGal K, P.eval (τ y) = 0)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) {σ : AbsGal K} (hs : σ ∈ AbsGal.upper K u)
    (hbig : ((1 + (n : ℝ) : ℝ) : WithTop ℝ) + depth K (y * (derivative P).eval y)
      < ((u + 1 : ℝ) : WithTop ℝ))
    {x : L} (hx : x ^ (p^n) = y) (hxp : σ (x ^ p) = x ^ p) : σ x = x := by
  by_contra hn
  have hn0 : x ≠ 0 := by intro h; simp [h] at hn
  have hp0 := hp.out.pos
  have hxn : ‖x‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := p^n) (by positivity) (by norm_num)
    rwa [← norm_pow, hx, one_pow]
  let Q := expand L (p^n) P
  have hc' (j) : ‖Q.coeff j‖ ≤ 1 := by
    rw [show Q = _ from rfl, coeff_expand (by positivity)]
    split
    · exact hc _
    · simp
  have hr' (τ : AbsGal K) : Q.eval (τ x) = 0 := by
    unfold Q
    rw [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X,
      ← map_pow, hx, hr]
  apply hbig.not_ge
  apply (AbsGal.root_poly_cost hxn Q hc' hr' hu hs).trans
  have hz : depth K (1 - σ x / x) ≤ 1 := torsion
    (by rw [div_pow, ← map_pow, hxp, div_self (pow_ne_zero _ hn0)])
    (by simpa [div_eq_iff hn0] using hn)
  have he : (x - σ x) * (derivative Q).eval x =
      (1 - σ x / x) * (p : L)^n * (y * (derivative P).eval y) := by
    unfold Q
    rw [expand_eq_comp_X_pow, derivative_comp, derivative_X_pow]
    simp only [eval_mul, eval_comp, eval_pow, eval_X, eval_C, Nat.cast_pow, hx]
    nth_rw 2 [← hx]
    rw [show x ^ (p^n) = x ^ (p^n - 1) * x by
      rw [← pow_succ, Nat.sub_add_cancel (by exact pow_pos hp0 _)]]
    field_simp
  rw [← depth_mul, he, depth_mul, depth_mul, depth_pow, depth_p, WithTop.coe_add]
  have he' : n • (1 : WithTop ℝ) = ↑(n : ℝ) := by
    rw [← WithTop.coe_one, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  rw [he', WithTop.coe_one]
  gcongr

private lemma root_bound_aux (y : L) (hy : ‖y‖ ≤ 1) :
    ∃ C : ℝ, ∀ (n : ℕ) {u : ℝ} (_ : 0 ≤ u) (_ : n + C ≤ u),
        ∀ σ ∈ AbsGal.upper K u, σ y = y → ∀ x : L, x ^ (p^n) = y → σ x = x := by
  by_cases hn : y = 0
  · subst y
    refine ⟨0, fun _ _ _ _ σ _ _ x hx => ?_⟩
    rw [show x = 0 by exact not_ne_iff.mp (fun h => pow_ne_zero _ h hx), map_zero]
  obtain ⟨P,hc,hr,hd⟩ := get_poly y
  have htop : depth K (y * (derivative P).eval y) ≠ ⊤ := by
    simpa using mul_ne_zero hn hd
  obtain ⟨D,hD⟩ := WithTop.ne_top_iff_exists.mp htop
  refine ⟨D+1, ?_⟩
  intro n u hu hnu σ hs hsy
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero, pow_one] at hx
    rwa [hx]
  | succ n ih =>
    intro x hx
    push_cast at hnu
    refine step hy P hc hr (n+1) hu hs ?_ hx (ih (by linarith) (x^p) ?_)
    · rw [← hD, ← WithTop.coe_add, WithTop.coe_lt_coe]
      push_cast
      linarith
    · rwa [← pow_mul, ← pow_succ']

public lemma root_bound (y : L) :
    ∃ C : ℝ, ∀ (n : ℕ) {u : ℝ} (_ : 0 ≤ u) (_ : n + C ≤ u),
        ∀ σ ∈ AbsGal.upper K u, σ y = y → ∀ x : L, x ^ (p^n) = y → σ x = x := by
  rcases le_total ‖y‖ 1 with hy | hy
  · exact root_bound_aux y hy
  obtain ⟨C,hC⟩ := root_bound_aux y⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy)
  refine ⟨C, fun n u hu hnu σ hs hsy x hx => ?_⟩
  apply inv_injective
  rw [← map_inv₀]
  exact hC n hu hnu σ hs (by rw [map_inv₀,hsy]) _ (by rw [inv_pow,hx])

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
