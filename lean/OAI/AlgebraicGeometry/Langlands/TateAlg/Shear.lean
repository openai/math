module

public import OAI.AlgebraicGeometry.Langlands.TateAlg.Distinguished
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateSplit

/-!
# Shearing to a distinguished strict series

For a strict series of norm one, assign weights `1, b, b^2, ...` to variables,
with `b` large so the weights of unit-coefficient monomials are distinct.
After shear each variable becomes distinguished in the zeroth variable with
degree given by its weight. Thus (normalizing the coefficient at the top
weight) the series itself becomes distinguished.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

namespace Shear

open ArithmeticGeometry.Langlands

private theorem weights_inj {b : ℕ} (hb : 0 < b) {n : ℕ} (f g : Fin n → ℕ)
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (h : ∑ i, f i * b ^ i.val = ∑ i, g i * b ^ i.val) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      pow_succ, ← mul_assoc, ← Finset.sum_mul] at h
    have h0 := congrArg (· % b) h
    simp [Nat.mod_eq_of_lt (hf _), Nat.mod_eq_of_lt (hg _)] at h0
    rw [h0] at h
    have ht : (fun i : Fin n => f i.succ) = (fun i => g i.succ) :=
      ih _ _ (fun _ => hf _) (fun _ => hg _) (Nat.eq_of_mul_eq_mul_right hb (add_left_cancel h))
    exact funext fun i => Fin.cases h0 (congrFun ht) i

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private abbrev Vars (n : ℕ) := Fin (n + 1)

private def sep (n : ℕ) : Vars n ≃ Fin n ⊕ Unit :=
  (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)

variable (K) {n : ℕ} (b : ℕ)

private def images : Vars n → TateAlg (Vars n) K :=
  Fin.cases (X 0) (fun i => X 0 ^ (b ^ i.succ.val) - X i.succ)

private lemma images_le (i : Vars n) : ‖images K b i‖ ≤ 1 := by
  induction i using Fin.cases with
  | zero => simp [images]
  | succ i =>
    simp only [images, Fin.cases_succ]
    exact NA.sub_le ((norm_pow_le ..).trans (by simp)) (by simp)

variable [CompleteSpace K]

private def twist : TateAlg (Vars n) K →ₐ[K] TateAlg (Vars n) K :=
  eval K (images K b) (fun _ => .of_norm_le_one (images_le ..))

private lemma twist_twice : (twist K (n := n) b).comp (twist K b) = AlgHom.id _ _ := by
  have h : Continuous (twist K (n := n) b) := continuous_eval ..
  refine algHom_ext_X (h.comp h) continuous_id fun i => ?_
  induction i using Fin.cases <;> simp [twist, images]

private def e : TateAlg (Vars n) K ≃ₐ[K] TateAlg Unit (TateAlg (Fin n) K) :=
  (AlgEquiv.ofAlgHom _ _ (twist_twice K b) (twist_twice K b)).trans (split K (sep n))

private lemma norm_e (x : TateAlg (Vars n) K) : ‖e K b x‖ = ‖x‖ := by
  change ‖split K (sep n) (twist K b x)‖ = _
  rw [norm_split]
  have h (y : TateAlg (Vars n) K) : ‖twist K b y‖ ≤ ‖y‖ :=
    norm_eval_le K _ _ (images_le K b) y
  refine le_antisymm (h x) ?_
  have hh : twist K b (twist K b x) = x := DFunLike.congr_fun (twist_twice K b) x
  simpa only [hh] using h (twist K b x)

private lemma distinguished_X (hb : 0 < b) (i : Vars n) :
    Distinguished (b ^ i.val) (e K b (X i)) := by
  change Distinguished _ (split K (sep n) (twist K b (X i)))
  rw [twist, eval_X]
  have hz : split K (sep n) (X 0) = X () := by
    simp [split_X, sep, Equiv.optionEquivSumPUnit, splitVar]
  induction i using Fin.cases with
  | zero =>
    simp only [images, Fin.cases_zero, hz, Fin.val_zero, pow_zero]
    simpa using Distinguished.X_pow (A := TateAlg (Fin n) K) 1
  | succ i =>
    have hs : split K (sep n) (X i.succ) =
        algebraMap (TateAlg (Fin n) K) _ (X i) := by
      simp [split_X, sep, Equiv.optionEquivSumPUnit, splitVar]
    rw [images, Fin.cases_succ, map_sub, map_pow, hz, hs, sub_eq_add_neg]
    refine (Distinguished.X_pow _).add (by simp) fun j hj => ?_
    have hj0 := (pow_pos hb _).trans_le hj
    simp [coeffOne, coeff_algebraMap, hj0.ne']

private def wt (d : Vars n →₀ ℕ) : ℕ := ∑ i, d i * b ^ i.val

private lemma distinguished_monomial (hb : 0 < b) (d : Vars n →₀ ℕ) :
    Distinguished (wt b d) (e K b (monomial d 1)) := by
  rw [← ofPoly_monomial, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [wt, map_prod, map_pow, ofPoly_X]
  induction (Finset.univ : Finset (Vars n)) using Finset.induction with
  | empty => simpa using Distinguished.one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact ((distinguished_X K b hb i).pow _).mul ih

variable {K}

/-- If the sole monomial of highest weight among unit coefficients has
coefficient `1`, the twisted series is distinguished. -/
private lemma distinguished (hb : 0 < b) (x : TateAlg (Vars n) K) (hx : ‖x‖ ≤ 1)
    (d : Vars n →₀ ℕ) (hd : coeff d x = 1)
    (ht : ∀ i, ‖coeff i x‖ = 1 → i ≠ d → wt b i < wt b d) :
    Distinguished (wt b d) (e K b x) := by
  classical
  obtain ⟨s, hs, hdmem⟩ : ∃ s : Finset (Vars n →₀ ℕ),
      dist (∑ i ∈ s, monomial i (coeff i x)) x < 1 ∧ d ∈ s := by
    exact ((Metric.tendsto_nhds.mp (hasSum_monomial x) 1 zero_lt_one).and
      (Filter.eventually_finset_mem_atTop d)).exists
  have close : ‖e K b x - e K b (∑ i ∈ s, monomial i (coeff i x))‖ < 1 := by
    rw [← map_sub, norm_e, ← dist_eq_norm_sub, dist_comm]
    exact hs
  refine Distinguished.close ?_ close
  rw [map_sum, ← Finset.add_sum_erase _ _ hdmem, hd]
  refine (distinguished_monomial K b hb d).add ?_ ?_
  · refine NA.sum_le zero_le_one (fun i _ => ?_)
    rw [norm_e, norm_monomial]
    exact (x.norm_coeff_le i).trans hx
  · intro j hj
    rw [map_sum]
    refine NA.sum_lt zero_lt_one fun i hi => ?_
    rcases ((x.norm_coeff_le i).trans hx).lt_or_eq with h | h
    · refine (norm_coeffOne_le ..).trans_lt ?_
      rw [norm_e, norm_monomial]; exact h
    · have hiw := ht i h (Finset.mem_erase.mp hi).1
      have eq : monomial i (coeff i x) = coeff i x • monomial i 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [eq, map_smul, LinearMap.map_smul_of_tower, norm_smul, h, one_mul]
      exact (distinguished_monomial K b hb i).high j (hiw.trans_le hj)

end Shear

open Shear in
theorem exists_distinguished {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {n : ℕ} {x : TateAlg (Fin (n + 1)) K} (hx : x ≠ 0) :
    ∃ (e : TateAlg (Fin (n + 1)) K ≃ₐ[K] TateAlg Unit (TateAlg (Fin n) K))
      (c : K) (m : ℕ), (∀ y, ‖e y‖ = ‖y‖) ∧ c ≠ 0 ∧ Distinguished m (e (c • x)) := by
  let s := {i | ‖x‖ ≤ ‖coeff i x‖}
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : s.Finite := x.finite_coeff_ge hp
  have hn : s.Nonempty := by
    obtain ⟨i, hi⟩ := x.exists_norm_coeff_eq
    exact ⟨i, hi.ge⟩
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℕ, 0 < b ∧ ∀ d ∈ s, ∀ i, d i < b := by
    refine ⟨(hs.toFinset.sup fun d => Finset.univ.sup d) + 1, Nat.succ_pos _, fun d hd i => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := ⇑d) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun d : Fin (n+1) →₀ ℕ => Finset.univ.sup d)
        (hs.mem_toFinset.mpr hd)))
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image s (wt b) hs hn
  have he := le_antisymm (x.norm_coeff_le d) hd
  have hc : coeff d x ≠ 0 := norm_pos_iff.mp (he.symm ▸ hp)
  refine ⟨e K b, (coeff d x)⁻¹, wt b d, norm_e K b, inv_ne_zero hc,
    distinguished b hb _ ?_ d ?_ ?_⟩
  · rw [norm_smul, norm_inv, he, inv_mul_cancel₀ hp.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc]
  · intro i hi hne
    rw [map_smul, norm_smul, norm_inv, he, inv_mul_eq_one₀ hp.ne'] at hi
    exact (hmax i hi.le).lt_of_ne fun h => hne
      (DFunLike.coe_injective (weights_inj hb _ _ (hb' i hi.le) (hb' d hd) h))

end OAI.AlgebraicGeometry.Langlands.TateAlg
