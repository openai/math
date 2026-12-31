module

public import OAI.ArithmeticGeometry.Langlands.Sen.Zeta
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Power basis for the cyclotomic tower

The valuation of the cyclotomic uniformizer gives a coefficient bound
and the minimal polynomial.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

open IsUltrametricDist

private lemma norm_sub_one_le {n : ℕ} [NeZero n] {z w : QpBar p}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) :
    ‖z - 1‖ ≤ ‖w - 1‖ := by
  have hw' : ‖w‖ = 1 := by
    apply pow_left_strictMonoOn₀ (n := n) (NeZero.ne n) |>.injOn
      (show 0 ≤ ‖w‖ from norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
    beta_reduce
    rw [← norm_pow, hw.pow_eq_one, one_pow, norm_one]
  obtain ⟨i, -, rfl⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  clear hz
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show w ^ i * w - 1 = (w ^ i - 1)*w + (w-1) by ring]
    refine (norm_add_le_max ..).trans (max_le ?_ le_rfl)
    rwa [norm_mul, hw', mul_one]

public lemma primitive_norm_sub_one_pow {n : ℕ} {z : QpBar p}
    (hz : IsPrimitiveRoot z (p ^ (n+1))) :
    ‖z - 1‖ ^ (p ^ n * (p-1)) = (p : ℝ)⁻¹ := by
  have h : (cyclotomic (p ^ (n+1)) (QpBar p)).eval 1 = p := by
    simp [cyclotomic_prime_pow_eq_geom_sum hp.out, eval_finsetSum]
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod] at h
  have hp' : ‖(p : QpBar p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (QpBar p)), norm_algebraMap', Padic.norm_p]
  rw [← Nat.totient_prime_pow_succ hp.out, ← hz.card_primitiveRoots, ← Finset.prod_const,
      ← hp', ← h, norm_prod]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  have hw' := isPrimitiveRoot_of_mem_primitiveRoots hw
  rw [eval_sub, eval_X, eval_C, norm_sub_rev 1 w]
  exact le_antisymm (norm_sub_one_le p hz hw') (norm_sub_one_le p hw' hz)

public lemma zeta_norm_sub_one_pow (n : ℕ) :
    ‖zeta p (n+1) - 1‖ ^ (p ^ n * (p-1)) = (p : ℝ)⁻¹ :=
  primitive_norm_sub_one_pow p (zeta_primitive ..)

private lemma weight_ne {d i j : ℕ} {a b : ℚ_[p]} (hb : b ≠ 0)
    {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (hr : r ^ d = (p : ℝ)⁻¹)
    (hij : i < j) (hj : j < d) :
    ‖a‖ * r ^ i ≠ ‖b‖ * r ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  -- j=i+k+1
  intro h
  have he : ‖a/b‖ = r ^ (k+1) := by
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr hb)]
    apply mul_right_cancel₀ (pow_pos h0 i).ne'
    rw [h, add_assoc, pow_add _ i]
    ring
  apply (pow_lt_pow_right_of_lt_one₀ h0 h1 (show k+1 < d by omega)).not_ge
  rw [← he, hr, ← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one,
      neg_add_cancel, zpow_zero, he]
  exact pow_lt_one₀ h0.le h1 (by omega)

private lemma weight_bound {d : ℕ} {q : ℚ_[p][X]} (hd : q.natDegree < d)
    {x : QpBar p} (hx : ‖x‖ ^ d = (p : ℝ)⁻¹)
    (m : ℤ) (hq : ‖aeval x q‖ ≤ (p : ℝ) ^ m)
    (i : ℕ) : ‖q.coeff i‖ ≤ (p : ℝ) ^ m := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp'
  by_cases hi : q.coeff i = 0
  · rw [hi, norm_zero]; positivity
  have h0 : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne (by
    rintro e
    rw [← e, zero_pow (by omega)] at hx
    exact (inv_pos.mpr hp0).ne hx)
  have h1 : ‖x‖ < 1 := by
    by_contra! e
    exact (inv_lt_one_of_one_lt₀ hp').not_ge ((one_le_pow₀ e).trans hx.le)
  have hj {j} (hj : j ∈ q.support) : j < d := (le_natDegree_of_mem_supp _ hj).trans_lt hd
  have hi' := mem_support_iff.mpr hi
  rw [aeval_def, eval₂_eq_sum, sum_def] at hq
  rw [norm_sum_eq_sup'_of_pairwise_ne ⟨_, hi'⟩] at hq
  · have hh := (Finset.le_sup' _ hi').trans hq
    rw [norm_mul, norm_algebraMap', norm_pow] at hh
    have hlt := (mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ h0 h1 (hj hi')) (norm_pos_iff.mpr hi)).trans_le hh
    rw [hx, ← div_eq_mul_inv, div_lt_iff₀ hp0] at hlt
    rwa [Padic.norm_le_pow_iff_norm_lt_pow_add_one, zpow_add₀ hp0.ne', zpow_one]
  · intro j hj' k hk hjk
    simp only [norm_mul, norm_algebraMap', norm_pow]
    rcases lt_or_gt_of_ne hjk with h | h
    · exact weight_ne p (mem_support_iff.mp hk) h0 h1 hx h (hj hk)
    · exact (weight_ne p (mem_support_iff.mp hj') h0 h1 hx h (hj hj')).symm

public lemma coeff_bound_zeta {n : ℕ} (q : ℚ_[p][X])
    (hd : q.natDegree < p ^ n * (p-1)) (m : ℤ)
    (hq : ‖aeval (zeta p (n+1)) q‖ ≤ (p : ℝ) ^ m)
    (i : ℕ) : ‖q.coeff i‖ ≤ (p : ℝ) ^ m := by
  let t := taylor 1 q
  have ht := weight_bound p (q := t) (by rwa [natDegree_taylor])
    (zeta_norm_sub_one_pow p n) m (by simpa [t, taylor_apply, aeval_comp] using hq)
  have he : taylor (-1) t = q := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
  have hp' := hp.out.pos
  rw [← he, taylor_coeff, eval_eq_sum_range]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro j _
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, hasseDeriv_coeff, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)).trans (ht _)

public lemma minpoly_zeta (n : ℕ) :
    minpoly ℚ_[p] (zeta p (n+1)) = cyclotomic (p ^ (n+1)) ℚ_[p] := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp'
  symm
  apply minpoly.unique _ _ (cyclotomic.monic ..)
  · rw [← eval_map_algebraMap, map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr (zeta_primitive ..)
  intro q hm hq
  rw [degree_eq_natDegree (cyclotomic.monic _ _).ne_zero,
      degree_eq_natDegree hm.ne_zero]
  apply WithBot.coe_le_coe.mpr
  rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]
  by_contra! hd
  have h := coeff_bound_zeta p q hd (-1) (by rw [hq, norm_zero]; positivity) q.natDegree
  rw [hm.coeff_natDegree, norm_one, zpow_neg_one] at h
  exact (inv_lt_one_of_one_lt₀ hp').not_ge h

open IntermediateField

/-- Level n of the cyclotomic tower. -/
@[expose] public def level (n : ℕ) : IntermediateField ℚ_[p] (QpBar p) :=
  ℚ_[p]⟮zeta p n⟯

public lemma zeta_mem (n : ℕ) : zeta p n ∈ level p n :=
  mem_adjoin_simple_self _ _

public lemma level_mono : Monotone (level p) := by
  apply monotone_nat_of_le_succ
  intro n
  apply adjoin_simple_le_iff.mpr
  rw [← zeta_succ_pow]
  exact pow_mem (zeta_mem p _) _

public lemma level_expansion {n : ℕ} {y : QpBar p} (hy : y ∈ level p (n+1)) :
    ∃ q : ℚ_[p][X], q.natDegree < p ^ n * (p-1) ∧ aeval (zeta p (n+1)) q = y := by
  let z := zeta p (n+1)
  have hz : IsAlgebraic ℚ_[p] z := Algebra.IsAlgebraic.isAlgebraic _
  change y ∈ ℚ_[p]⟮z⟯.toSubalgebra at hy
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hz,
      Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨q, rfl⟩ := hy
  refine ⟨q % minpoly ℚ_[p] z, ?_, ?_⟩
  · exact (natDegree_mod_lt q (minpoly.natDegree_pos hz.isIntegral).ne').trans_eq
      (by rw [minpoly_zeta, natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out])
  · rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, minpoly.aeval,
        zero_mul, sub_zero]
    rfl

private lemma dpos (n : ℕ) : 0 < p ^ n * (p-1) :=
  Nat.mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt)

/-- Elements whose constant coefficient vanishes in the power basis. -/
private def vanishing (n : ℕ) : Submodule ℚ_[p] (QpBar p) where
  carrier := {y | ∃ q : ℚ_[p][X], q.natDegree < p ^ n * (p-1) ∧ q.coeff 0 = 0 ∧
    aeval (zeta p (n+1)) q = y}
  zero_mem' := ⟨0, by rw [natDegree_zero]; exact dpos p n, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨q, hd, hq, rfl⟩ ⟨s, he, hs, rfl⟩
    exact ⟨q+s, (natDegree_add_le ..).trans_lt (max_lt hd he),
      by rw [coeff_add, hq, hs, add_zero], map_add ..⟩
  smul_mem' := by
    rintro c _ ⟨q, hd, hq, rfl⟩
    exact ⟨c • q, (natDegree_smul_le ..).trans_lt hd,
      by rw [coeff_smul, hq, smul_zero], map_smul ..⟩

private lemma high_vanish {n : ℕ} {t : QpBar p}
    (ht : t ^ p ^ (n+1) = 1) (ht' : t ^ p ≠ 1) :
    t ∈ vanishing p n := by
  obtain ⟨k, -, rfl⟩ := (zeta_primitive p (n+1)).eq_pow_of_pow_eq_one ht
  let i := k % p ^ n
  let j := k / p ^ n
  have hz : zeta p (n+1) ^ (p ^ n) = zeta p 1 := by
    rw [Nat.add_comm, zeta_add_pow]
  rw [show k = i + p ^ n * j from (Nat.mod_add_div ..).symm, pow_add, pow_mul, hz] at ht' ⊢
  have hi : 0 < i := Nat.pos_of_ne_zero fun h ↦ ht' (by
    rw [h, pow_zero, one_mul, pow_right_comm, zeta_succ_pow, zeta_zero, one_pow])
  obtain ⟨q, hd, hq⟩ := level_expansion p (n := 0) (pow_mem (zeta_mem p 1) j)
  rw [pow_zero, one_mul] at hd
  rw [← hq, aeval_eq_sum_range, Finset.mul_sum]
  apply Submodule.sum_mem
  intro a ha
  rw [mul_smul_comm, ← hz, ← pow_mul, ← pow_add]
  apply Submodule.smul_mem
  have hlo : 0 < i + p ^ n * a := by omega
  have hhi : i + p ^ n * a < p ^ n * (p-1) := by
    rw [Finset.mem_range] at ha
    calc
      _ < p ^ n + p ^ n * a :=
        Nat.add_lt_add_right (Nat.mod_lt _ (pow_pos hp.out.pos _)) _
      _ = p ^ n * (1 + a) := by rw [mul_add, mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  exact ⟨X ^ (i + p ^ n * a), by rwa [natDegree_X_pow],
    by simp [coeff_X_pow, hlo.ne], by simp⟩

private lemma sub_vanish (g : Gp p) (hg : g (zeta p 1) = zeta p 1)
    {n : ℕ} {t : QpBar p} (ht : t ^ p ^ (n+1) = 1) :
    g t - t ∈ vanishing p n := by
  by_cases h : t ^ p = 1
  · obtain ⟨i, -, rfl⟩ := (zeta_primitive p 1).eq_pow_of_pow_eq_one
      (show t ^ p ^ 1 = 1 by rwa [pow_one])
    rw [map_pow, hg, sub_self]
    exact zero_mem _
  apply sub_mem _ (high_vanish p ht h)
  apply high_vanish
  · rw [← map_pow, ht, map_one]
  · rwa [← map_pow, ← map_one g, Ne, g.injective.eq_iff]

/-- Gap between 1 and the image of the difference operator. -/
public lemma level_gap (g : Gp p) (hg : g (zeta p 1) = zeta p 1)
    {n : ℕ} {y : QpBar p} (hy : y ∈ level p (n+1)) :
    (p : ℝ)⁻¹ < ‖g y - y - 1‖ := by
  have hv : g y - y ∈ vanishing p n := by
    obtain ⟨q, -, rfl⟩ := level_expansion p hy
    rw [aeval_eq_sum_range, map_sum, ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.smul_def, map_mul, g.commutes, ← Algebra.smul_def,
        ← Algebra.smul_def, ← smul_sub]
    apply Submodule.smul_mem
    apply sub_vanish p g hg
    rw [pow_right_comm, (zeta_primitive ..).pow_eq_one, one_pow]
  obtain ⟨q, hd, hc, hq⟩ := hv
  by_contra! h
  have hh := coeff_bound_zeta p (n := n) (q-1)
    ((natDegree_sub_le ..).trans_lt
      (max_lt hd (by rw [natDegree_one]; exact dpos p n))) (-1)
    (by rwa [map_sub, hq, map_one, zpow_neg_one]) 0
  rw [coeff_sub, hc, coeff_one_zero, zero_sub, norm_neg, norm_one, zpow_neg_one] at hh
  exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)).not_ge hh

end OAI.ArithmeticGeometry.Langlands.Sen
