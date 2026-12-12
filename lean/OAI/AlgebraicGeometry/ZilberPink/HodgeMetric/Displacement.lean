module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Depth
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Perturbation

/-!
# Tiny displacements
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds Metric

lemma wink_near (A : Matrix n n ℂ) (h : 2 * Fintype.card n * ‖A - 1‖ ≤ 1) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ 2 := by
  have g (B) : ‖B‖ ≤ 2 * ‖A * B‖ := by
    have e := debit (A - 1) B
    rw [sub_mul,one_mul,norm_sub_rev] at e
    linarith [norm_sub_norm_le B (A*B),mul_le_mul_of_nonneg_right h (norm_nonneg B)]
  have i : Function.Injective (LinearMap.mul ℂ _ A) := by
    intro x y xy
    change A * x = A * y at xy
    simpa [mul_sub,xy,sub_eq_zero] using g (x-y)
  obtain ⟨B,e⟩ := LinearMap.surjective_of_injective i 1
  have u := IsUnit.of_mul_eq_one (a := A) B e
  refine ⟨u,(g _).trans ?_⟩
  rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u)]
  linarith [debit_one (n := n)]

lemma rim_clear {a} : Generous fun m K => ∀ {d : Depth} {t}, K * d.u ≤ t →
    ∀ {r : ℝ}, 0 < r → WithinBound ((d.tall t).jar m) r⁻¹ a → Real.exp (-t) < r := by
  start_wallet 1
  intro m K w d t ht r rp hr
  have t0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans d.one)).trans ht
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) rp]
  exact ((deep.use w) ht hr).trans_le (Real.exp_le_exp.mpr (by linarith))

theorem wink {q a s} : Generous fun m K =>
    ∀ {n : Type} [DecidableEq n] [Fintype n]
      {d : Depth} {t}, K * d.u ≤ t →
      WithinBound ((d.tall t).jar m) (Fintype.card n) q →
      ∀ {r : ℝ}, 0 < r → WithinBound ((d.tall t).jar m) r⁻¹ a →
      ∀ (f : ℂ → Matrix n n ℂ) (_ : f 0 = 1),
        (∀ z, ‖z‖ < r → DifferentiableAt ℂ f z ∧
          WithinBound ((d.tall t).jar m) (f z) s) →
        ∀ z, ‖z‖ ≤ Real.exp (-t) →
          ‖f z - 1‖ ≤ Real.exp (-t/2) ∧ IsUnit (f z) ∧ ‖(f z)⁻¹‖ ≤ 2 := by
  start_wallet 3
  intro m K w n _ _ d t ht hc r rp lr f e h z hz
  let R := ((d.tall t).scale : ℝ) ^ s.eval m
  have R0 : 0 ≤ R := pow_nonneg (d.tall t).scale.nonneg _
  have l : WithinBound ((d.tall t).jar m) R s := (abs_of_nonneg R0).le
  have v : ‖f z - 1‖ ≤ Real.exp (-t/2) := calc
    _ ≤ 2 * R / r * ‖z‖ := by
      simpa [e] using hol_move (y := z) (f := f) (x := 0) (r := r) (R := R)
        (fun y b => (h y (mem_ball_zero_iff.mp b)).1.differentiableWithinAt)
        (fun y b => (h y (mem_ball_zero_iff.mp b)).2.znorm.zup)
        (by rw [sub_zero]; exact hz.trans_lt ((rim_clear.use w) ht rp lr))
    _ ≤ Real.exp (t/2) * Real.exp (-t) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul ((deep.use w) ht (((WithinBound.fixed (x := (2:ℝ))).mul l).mul lr)).le
        hz (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf
  refine ⟨v,wink_near _ ((mul_le_mul ((deep.use w) ht
    ((WithinBound.fixed (x := (2:ℝ))).mul hc.castNat)).le v
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_)⟩
  rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
