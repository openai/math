module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

/-!
# Consequences of scalar annihilation

One can bound pairings on some bounded translate from below,
at the cost of an upper bound (of slower growth) on all translates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

namespace Spectrum

open Analysis.Langlands

/-- Dual scalar annihilator bound at exponential growth rate c. -/
structure Silence (R : Spectrum ι) (c K : ℝ) : Prop where
  nn : 0 ≤ K
  dual {f : Age R.G} (hs : f.Scalar) (v : R.M.Space) (A B : ℝ) (hB : 0 ≤ B) :
    (∀ t, ⟪R.M.vec (f.slide t), v⟫ ≤ A + B * Real.exp (c * |t|)) →
      0 ≤ A + B * K

lemma silence (R : Spectrum ι) {c : ℝ} (hc : 0 ≤ c) : ∃ K, R.Silence c K := by
  obtain ⟨C, hC⟩ := R.valid.annihilates
  refine ⟨max 0 (C c), le_max_left .., ?_⟩
  intro f hs v A B hB h
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,p,t,hp,one,bd,sm⟩ := hC c hc f hs (ε / (‖v‖+1)) (by positivity)
  let w := ∑ i, p i • R.M.vec (f.slide (t i))
  have hw : -ε ≤ ⟪w, v⟫ := by
    have a := (lt_div_iff₀ (by positivity : 0 < ‖v‖+1)).mp sm
    change ‖w‖ * _ < ε at a
    linarith [neg_le_abs ⟪w,v⟫, abs_real_inner_le_norm w v, norm_nonneg w]

  have ub : ⟪w, v⟫ ≤ A + B * max 0 (C c) := by
    unfold w
    rw [sum_inner]
    calc
      _ ≤ ∑ i, (p i * A + B * (p i * Real.exp (c * |t i|))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [real_inner_smul_left, mul_left_comm B (p i), ← mul_add]
        exact mul_le_mul_of_nonneg_left (h _) (hp i)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, one, one_mul, ← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bd.trans (le_max_right ..)) hB)
  linarith

variable {K c : ℝ} {f : Age R.G}

/-- Discount bound: a better-than-expected estimate on the central
window is charged against the global cost. -/
lemma Silence.discount (S : R.Silence c K) (hc : 0 ≤ c) (hs : f.Scalar) (v : R.M.Space)
    {x A B : ℝ} (hB : 0 ≤ B) (hA : 2 * K ≤ Real.exp (c * A))
    (inside : ∀ t, |t| ≤ A → ⟪R.M.vec (f.slide t), v⟫ + x ≤ B * Real.exp (c * |t|))
    (outside : ∀ t, A < |t| → ⟪R.M.vec (f.slide t), v⟫ ≤ B * Real.exp (c * |t|)) :
    x ≤ 2 * K * B := by
  have := S.nn
  rcases le_total x 0 with hx | hx
  · exact hx.trans (by positivity)
  let p := x / Real.exp (c * A)
  have hp : 0 ≤ p := by unfold p; positivity
  have cost : 2 * K * p ≤ x := by
    apply (mul_le_mul_of_nonneg_right hA hp).trans
    unfold p
    exact le_of_eq (mul_div_cancel₀ _ (Real.exp_pos _).ne')
  have d : 0 ≤ -x + (B + p) * K := by
    apply S.dual hs v _ _ (by positivity)
    intro t
    rcases le_or_gt |t| A with ht | ht
    · linarith [inside t ht, mul_nonneg hp (Real.exp_pos (c * |t|)).le]

    · have tail : x ≤ Real.exp (c * |t|) * p := by
        calc
          _ = Real.exp (c * A) * p := (mul_div_cancel₀ _ (Real.exp_pos _).ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hc)) hp
      linarith [outside t ht]
  linarith

end Spectrum
end OAI.NumberTheory.Langlands.BlochKato.SR
