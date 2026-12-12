module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Summable
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Archimedean growth of sectors

If coefficients become absolutely summable after a linear degree penalty,
there is an archimedean estimate for every sector with that same penalty and
an additive constant per copy.
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real OAI.NumberTheory.Transcendence Arith

variable {K : Type} [Field K] [NumberField K]

namespace Price

/-- Control the archimedean norm using the ℓ¹ norm at each infinite place. -/
theorem arch_le_of_sum_le_exp {X : Type} [Fintype X] {T : X → K}
    (hT : T ≠ 0) {A : ℝ} (h : ∀ v : InfinitePlace K, ∑ x, v (T x) ≤ exp A) :
    arch T ≤ A := by
  calc
    _ ≤ ∑ v : InfinitePlace K, (Place.inf v).weight * A := Finset.sum_le_sum fun v _ => by
      gcongr
      · exact (Place.inf v).weight_pos.le
      rw [Real.log_le_iff_le_exp (archEu_pos v hT), archEu, finsum_eq_sum_of_fintype]
      apply le_trans _ (h v)
      exact sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => v.val.nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => v.val.nonneg _⟩
    _ = A := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]

end Price

namespace Activation.Arch

/-- Uniform arch estimate for tuples (injectively indexed by words) whose
entries are products and whose costs add. -/
theorem arch_words {B : Type} (f : B → K) (cost : B → ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun b => v (f b) * exp (-cost b)) :
    ∃ C : ℝ, ∀ (n : ℕ) {X : Type} [Finite X] (e : X → Fin n → B),
      Function.Injective e → ∀ d : ℝ, (∀ x, ∑ i, cost (e x i) = d) →
      ∀ T : X → K, (∀ x, T x = ∏ i, f (e x i)) → T ≠ 0 →
        Price.arch T ≤ n * C + d := by
  let F (v : InfinitePlace K) (b : B) := v (f b) * exp (-cost b)
  obtain ⟨C, hC⟩ := Set.finite_range (fun v => ∑' b, F v b) |>.bddAbove
  refine ⟨C, ?_⟩
  intro n X _ e he d hd T hT hn
  let := Fintype.ofFinite X
  apply Price.arch_le_of_sum_le_exp hn
  intro v
  have nn (b) : 0 ≤ F v b := mul_nonneg (v.val.nonneg _) (exp_nonneg _)
  rw [exp_add, ← div_le_iff₀ (exp_pos d), div_eq_mul_inv, ← exp_neg]
  calc
    _ = ∑ x, ∏ i, F v (e x i) := by
      simp_rw [F, Finset.prod_mul_distrib, ← map_prod, ← exp_sum, Finset.sum_neg_distrib,
        hd, Finset.sum_mul, hT]
    _ ≤ ∏ _i : Fin n, ∑' b, F v b := sum_pi_le _ (fun _ => nn) (fun _ => hs v) he _
    _ ≤ exp (n * C) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_nat_mul]
      exact pow_le_pow_left₀ (tsum_nonneg nn)
        ((hC (Set.mem_range_self v)).trans ((le_add_of_nonneg_right zero_le_one).trans
          (add_one_le_exp C))) _

end Activation.Arch
end OAI.NumberTheory.ExtendedRiemannHypothesis
