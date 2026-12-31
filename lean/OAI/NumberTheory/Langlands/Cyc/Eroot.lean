module

public import OAI.NumberTheory.Langlands.Cyc.Contact
import Mathlib.RingTheory.WittVector.Domain

/-!
# Polynomial approximation of normalized tags on the disk

For the Gauss-ray lemma. We need not (and do not) assert approximation
through a fixed bracket **simultaneously in all Witt digits** by
polynomials in the roots of `E`. Precision is modulo a bracket plus
an arbitrarily high p power. For normalizing `B`, we divide out `p`
on a formal polynomial identity to approximate `tail`; the geometric
series inverse then works uniformly on a disk away from the unit circle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open Polynomial AG

variable {p : ℕ} [Fact p.Prime]

/-- Compatible p-power roots of `E`. -/
def Eroot (n : ℕ) (x : K p) : AinfC p :=
  (Witt.frob ^ (-(n : ℤ))) (E x)

lemma Eroot_zero (x : K p) : Eroot 0 x = E x := by simp [Eroot]

lemma Eroot_frob (n : ℕ) (x : K p) :
    Witt.frob (Eroot (n + 1) x) = Eroot n x := by
  rw [Eroot, Eroot, show -(n : ℤ) = 1 + -((n + 1 : ℕ) : ℤ) by omega, zpow_add, zpow_one]
  rfl

lemma Eroot_pow (n : ℕ) (x : K p) : Eroot (n + 1) x ^ p = Eroot n x := by
  rw [← Eroot_frob n x, Eroot, E, Witt.frob_zpow_teichmuller, Witt.frob_teichmuller, map_pow]

lemma Eroot_pow_pow (n : ℕ) (x : K p) : Eroot n x ^ p ^ n = E x := by
  induction n with
  | zero => simp [Eroot_zero]
  | succ n ih => rw [pow_succ', pow_mul, Eroot_pow, ih]

private lemma coeff_div {a : AinfC p} (h : WittVector.constantCoeff a = 0) :
    (p : AinfC p) ∣ a := by
  simpa [WittVector.digit_zero_eq, show a.coeff 0 = 0 from h]
    using WittVector.dvd_sub_sum a 1

private lemma approx_sub (a : O p) (x : K p) (n : ℕ) :
    (p : AinfC p) ^ (n + 1) ∣ WittVector.teichmuller p (clip x - a) -
      (Eroot n x - (Witt.frob ^ (-(n : ℤ))) (WittVector.teichmuller p (1 + a))) ^ p ^ n := by
  let r := pfrobEquiv (O p) p ^ (-(n : ℤ))
  let b := r (clip x - a)
  have hb : b ^ p ^ n = clip x - a := by
    rw [← Witt.pfrobEquiv_pow_apply]
    simp only [b, r, zpow_neg, zpow_natCast]
    exact RingEquiv.apply_symm_apply (pfrobEquiv (O p) p ^ n) (clip x - a)
  rw [← hb, map_pow]
  apply dvd_sub_pow_of_dvd_sub
  apply coeff_div
  rw [map_sub, map_sub, Eroot, E, Witt.frob_zpow_teichmuller, Witt.frob_zpow_teichmuller]
  change b - (r (1 + clip x) - r (1 + a)) = 0
  rw [← map_sub, add_sub_add_left_eq_sub, sub_eq_zero]

theorem approx_teich_sub (a : O p) (n : ℕ) :
    ∃ P : Polynomial (AinfC p), ∀ x : K p,
      (p : AinfC p) ^ n ∣ WittVector.teichmuller p (clip x - a) - P.eval (Eroot n x) := by
  refine ⟨(X - C ((Witt.frob ^ (-(n : ℤ))) (WittVector.teichmuller p (1 + a)))) ^ p ^ n, ?_⟩
  intro x
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (approx_sub a x n)

/-- Formal divided polynomial producing `tail`. -/
private lemma div_poly (n : ℕ) :
    ∃ P : Polynomial (AinfC p),
      (∑ i ∈ Finset.range p, (X ^ p ^ n) ^ i) - ((X - 1) ^ p ^ n) ^ (p - 1) =
        (p : Polynomial (AinfC p)) * P := by
  let Q : Polynomial (AinfC p) :=
    (∑ i ∈ Finset.range p, (X ^ p ^ n) ^ i) - ((X - 1) ^ p ^ n) ^ (p - 1)
  change (p : Polynomial (AinfC p)) ∣ Q
  rw [← map_natCast (C (R := AinfC p)), C_dvd_iff_dvd_coeff]
  intro i
  apply coeff_div
  rw [← coeff_map]
  have hQ : Q.map WittVector.constantCoeff = 0 := by
    rw [← coe_mapRingHom]
    simp only [Q, map_sub, map_pow, map_one, map_sum]
    rw [sub_pow_char_pow, one_pow, sub_eq_zero]
    generalize (_ ^ p ^ n : Polynomial (O p)) = y
    by_cases hy : y = 1
    · simp [hy, (nat_psub p).ne']
    apply mul_right_cancel₀ (sub_ne_zero.mpr hy)
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel (Nat.Prime.one_lt Fact.out).le,
      sub_pow_char, one_pow]
  rw [hQ, coeff_zero]

private lemma tail_poly (n : ℕ) :
    ∃ P : Polynomial (AinfC p), P.eval 1 = 1 ∧ ∀ x : K p, Disk x →
      (p : AinfC p) ^ n ∣ (tail x).val - P.eval (Eroot n x) := by
  obtain ⟨P, hP⟩ := div_poly (p := p) n
  refine ⟨P, ?_, ?_⟩
  · have H := congrArg (evalRingHom 1) hP
    simp [map_sub] at H
    rw [zero_pow (pow_ne_zero n (Nat.Prime.ne_zero Fact.out)), zero_pow (nat_psub p).ne',
      sub_zero] at H
    exact mul_left_cancel₀ (WittVector.p_nonzero p (O p)) (H.symm.trans (mul_one _).symm)
  · intro x hx
    rw [← mul_dvd_mul_iff_left (WittVector.p_nonzero p (O p))]
    have H := congrArg (evalRingHom (Eroot n x)) hP
    simp only [map_sub, map_pow, map_sum, map_one, map_mul, map_natCast, coe_evalRingHom,
      eval_X, Eroot_pow_pow] at H
    rw [mul_sub, ← H, ← pow_succ', ← geom, hx.tail_spec, add_sub_right_comm,
      sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, dvd_neg, map_pow]
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
    simpa using approx_sub (0 : O p) x n

theorem approx_B (r : ℝ) (hr : r < 1) (d : ℝ) (n : ℕ) :
    ∃ P : Polynomial (AinfC p), ∀ x : K p, ‖x‖ ≤ r →
      B x - P.eval (Eroot n x) ∈ ideal p d ⊔ Ideal.span { (p : AinfC p) ^ n } := by
  rcases lt_or_ge r 0 with hr0|hr0
  · exact ⟨0, fun x hx => False.elim ((norm_nonneg x).not_gt (hx.trans_lt hr0))⟩
  obtain ⟨P, hP, hP'⟩ := tail_poly (p := p) n
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r ^ k < Real.exp (-d) :=
    exists_pow_lt_of_lt_one (Real.exp_pos _) hr
  let N := p ^ n * k
  let Q : Polynomial (AinfC p) :=
    (∑ i ∈ Finset.range p, (X ^ p ^ n) ^ i) * ∑ i ∈ Finset.range N, (1 - P) ^ i
  refine ⟨Q, fun x h => ?_⟩
  have hx : Disk x := h.trans_lt hr
  let I := ideal p d ⊔ Ideal.span { (p : AinfC p) ^ n }
  let f := Ideal.Quotient.mk I

  have fdiv {a b : AinfC p} (h : (p : AinfC p) ^ n ∣ a - b) : f a = f b :=
    Ideal.Quotient.eq.mpr ((le_sup_right : _ ≤ I) (Ideal.mem_span_singleton.mpr h))
  have fE : f ((Eroot n x - 1) ^ N) = 0 := by
    have hpow : f (WittVector.teichmuller p (clip x)) = f ((Eroot n x - 1) ^ p ^ n) := by
      apply fdiv
      apply dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
      simpa using approx_sub (0 : O p) x n
    rw [pow_mul, map_pow, ← hpow, ← map_pow, ← map_pow]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : _ ≤ I) ?_)
    rw [teich_mem, norm_pow_eq, hx.clip_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans hk.le
  have fnil : (1 - f (tail x).val) ^ N = 0 := by
    have hv : Eroot n x - 1 ∣ 1 - P.eval (Eroot n x) := by
      simpa [hP] using (dvd_sub_comm.mp (sub_dvd_eval_sub (Eroot n x) 1 P))
    have hv' := map_dvd f (pow_dvd_pow_of_dvd hv N)
    rwa [fE, map_pow, map_sub, map_one, ← fdiv (hP' x hx), zero_dvd_iff] at hv'

  apply Ideal.Quotient.eq.mp
  change f _ = f _
  simp only [Q, eval_mul, eval_finsetSum, eval_pow, eval_X, Eroot_pow_pow, eval_sub, eval_one]
  rw [← geom, ← B_mul]
  have hmul := geom_sum_mul_neg (1 - f (tail x).val) N
  rw [fnil, sub_zero, sub_sub_cancel, mul_comm] at hmul
  simp only [map_mul, map_sum, map_pow, map_sub, map_one, ← fdiv (hP' x hx)]
  rw [mul_assoc, hmul, mul_one]

lemma Eroot_add (n m : ℕ) (x : K p) : Eroot (n + m) x ^ p ^ m = Eroot n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, Eroot_pow, ih]

open Filter Topology

lemma eventually_Eroot {x : K p} (hx : Disk x) (n : ℕ) (d : ℝ) (m : ℕ) :
    ∀ᶠ y in 𝓝 x,
      Eroot n y - Eroot n x ∈ ideal p d ⊔ Ideal.span { (p : AinfC p)^m } := by
  have he : 0 < Real.exp (-d) ^ p ^ (n + m) := by positivity
  filter_upwards [Metric.eventually_nhds_iff_ball.mpr
      ⟨_,he,Set.Subset.rfl⟩, continuous_norm.continuousAt.eventually
      (gt_mem_nhds hx.norm_lt)] with y h hy
  have hxy : ‖y - x‖ < Real.exp (-d) ^ p ^ (n + m) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using h
  let r := pfrobEquiv (O p) p ^ (-((n + m : ℕ) : ℤ))
  let b := r (clip y - clip x)
  let c := WittVector.teichmuller p b
  have hc : c ∈ ideal p d := by
    apply teich_mem.mpr
    apply le_of_pow_le_pow_left₀ (n := p^(n + m))
      (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)) (Real.exp_pos _).le
    have hb : b ^ p ^ (n + m) = clip y - clip x := by
      rw [← Witt.pfrobEquiv_pow_apply]
      simp only [b, r, zpow_neg, zpow_natCast]
      exact RingEquiv.apply_symm_apply (pfrobEquiv (O p) p ^ (n + m)) _
    rw [← norm_pow_eq, hb]
    change ‖(clip y).val - (clip x).val‖ ≤ _
    rw [hx.clip_val, (show Disk y from hy).clip_val]
    exact hxy.le
  have hv : (p : AinfC p) ∣ Eroot (n + m) y - (Eroot (n + m) x + c) := by
    apply coeff_div
    rw [map_sub, map_add, Eroot, Eroot, E, E, Witt.frob_zpow_teichmuller,
      Witt.frob_zpow_teichmuller]
    change r (1 + clip y) - (r (1 + clip x) + r (clip y - clip x)) = 0
    rw [← map_add, add_assoc, add_sub_cancel, sub_self]
  rw [← Eroot_add n m y, ← Eroot_add n m x,
    ← sub_add_sub_cancel _ ((Eroot (n + m) x + c) ^ p ^ m)]
  apply Ideal.add_mem
  · apply Submodule.mem_sup_right
    rw [Ideal.mem_span_singleton]
    exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (dvd_sub_pow_of_dvd_sub hv m)
  · apply Submodule.mem_sup_left
    apply Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _)
    rwa [add_sub_cancel_left]

end OAI.NumberTheory.Langlands.Cyc
