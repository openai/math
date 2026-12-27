module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Warp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Multiplicative extraction of p-parts
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open BSD.Common
open scoped BSD.LocalNorm ComplexConjugate

variable (p : Nat.Primes)

private def pull : ℂ ≃+* AlgebraicClosure ℚ_[p] :=
  (Classical.choice (inferInstance : Nonempty (Warp p))).iso.symm

private def zcost : ℂ →*₀ ℝ where
  toFun z := ‖pull p z‖⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by intros; rw [map_mul, norm_mul, mul_inv]

/-- Extend the p-part function multiplicatively to all real numbers,
via noncanonical identification. -/
def cost : ℝ →*₀ ℝ :=
  (zcost p).comp Complex.ofRealHom.toMonoidWithZeroHom

private lemma cost_def (x : ℝ) : cost p x = zcost p x := rfl

private lemma zcost_def (z : ℂ) : zcost p z = ‖pull p z‖⁻¹ := rfl

lemma cost_nonneg (x : ℝ) : 0 ≤ cost p x := inv_nonneg.mpr (norm_nonneg _)

private lemma norm_nat (n : ℕ) :
    ‖(n : AlgebraicClosure ℚ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  simpa using norm_algebraMap (AlgebraicClosure ℚ_[p]) (n : ℚ_[p])

private lemma cost_norm_nat (n : ℕ) :
    cost p n = ‖(n : ℚ_[p])‖⁻¹ := by
  rw [cost_def, zcost_def, Complex.ofReal_natCast, map_natCast, norm_nat]

lemma cost_nat {n : ℕ} (hn : n ≠ 0) :
    cost p n = (p.val : ℝ) ^ n.factorization p.val := by
  rw [cost_norm_nat, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv, Nat.factorization_def n p.property]

lemma cost_one_of_coprime {n : ℕ} (h : p.val.Coprime n) : cost p n = 1 := by
  rw [cost_norm_nat, Padic.norm_natCast_eq_one_iff.mpr h, inv_one]

private lemma zcost_root {n : ℕ} [NeZero n] (hn : p.val.Coprime n)
    {z : ℂ} (hz : z ^ n = 1) (hne : z ≠ 1) : zcost p (1 - z) = 1 := by
  have H : (pull p z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  have e : ‖pull p z - 1‖ = 1 := by
    refine le_antisymm ?_ (le_of_not_gt fun h => hne ?_)
    · have ho : IsOfFinOrder (pull p z) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, H⟩
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ho.norm_eq_one])
    · apply (pull p).injective
      rw [map_one]
      exact root_eq_one ((norm_nat p n).trans (Padic.norm_natCast_eq_one_iff.mpr hn)) _ H h
  rw [zcost_def, map_sub, map_one, norm_sub_rev, e, inv_one]

lemma cost_root {n : ℕ} [NeZero n] (hn : p.val.Coprime n)
    {z : ℂ} (hz : z ^ n = 1) (hne : z ≠ 1) : cost p ‖1 - z‖ = 1 := by
  have hz' : (conj z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  have hne' : conj z ≠ 1 := by simpa using (starRingEnd ℂ).injective.ne hne
  have e : cost p ‖1 - z‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [cost_def, ← map_pow, ← Complex.mul_conj', map_mul,
      map_sub (starRingEnd ℂ), map_one,
      zcost_root p hn hz hne, zcost_root p hn hz' hne', mul_one, one_pow]
  nlinarith [cost_nonneg p ‖1 - z‖]

def tint : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue _).comp (f := (pull p).toRingHom) (pull p).injective

private lemma tint_def (z : ℂ) : tint p z = ‖pull p z‖ := rfl

lemma tint_na : IsNonarchimedean (tint p) := by
  intro x y
  simp only [tint_def, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma cost_tint (x : ℝ) : cost p x = (tint p x)⁻¹ := by
  rw [cost_def, zcost_def, tint_def]

lemma tint_nat {n : ℕ} (h : p.val.Coprime n) : tint p n = 1 := by
  rw [← Complex.ofReal_natCast]
  exact inv_eq_one.mp ((cost_tint p _).symm.trans (cost_one_of_coprime p h))

lemma tint_p : tint p p.val = (p.val : ℝ)⁻¹ := by
  rw [tint_def, map_natCast, norm_nat, Padic.norm_p]

lemma tint_root {n : ℕ} [NeZero n] (hn : p.val.Coprime n)
    {z : ℂ} (hz : z ^ n = 1) (hne : z ≠ 1) : tint p (z - 1) = 1 := by
  rw [← neg_sub, (tint p).map_neg]
  exact inv_eq_one.mp (zcost_root p hn hz hne)

lemma tint_int (z : ℤ) : tint p z ≤ 1 :=
  (tint_na p).apply_intCast_le_one (by simp) (map_one _) (tint p).map_neg

variable {ι : Type} [Fintype ι]

lemma tint_sum {f : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i, tint p (f i) ≤ r) :
    tint p (∑ i, f i) ≤ r := by
  cases isEmpty_or_nonempty ι
  · simpa
  · exact ((tint_na p).apply_sum_le_sup Finset.univ_nonempty).trans
      (Finset.sup'_le _ _ (fun i _ => hf i))

lemma tint_det [DecidableEq ι] (E : Matrix ι ι ℂ)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (he : ∀ i j, tint p (E i j) ≤ r i) :
    tint p E.det ≤ ∏ i, r i := by
  rw [Matrix.det_apply']
  refine tint_sum p (Finset.prod_nonneg fun i _ => hr i) (fun σ => ?_)
  rw [map_mul, map_prod, ← Equiv.prod_comp σ r]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => (tint p).nonneg _))
    (tint_int p _)).trans
    (Finset.prod_le_prod₀ (fun _ _ => (tint p).nonneg _) fun _ _ => he _ _)

lemma tint_det_one [DecidableEq ι] (E : Matrix ι ι ℂ)
    (he : ∀ i j, tint p (E i j) ≤ 1) : tint p E.det ≤ 1 := by
  simpa using tint_det p E (fun _ => 1) (fun _ => zero_le_one) he

lemma cost_abs (r : ℝ) : cost p |r| = cost p r := by
  rcases abs_choice r with e | e
  · rw [e]
  rw [e, cost_tint, cost_tint, Complex.ofReal_neg, (tint p).map_neg]

lemma cost_norm {z : ℂ} (h : conj z = z) : cost p ‖z‖ = (tint p z)⁻¹ := by
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp h
  rw [Complex.norm_real, Real.norm_eq_abs, cost_abs, cost_tint]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
