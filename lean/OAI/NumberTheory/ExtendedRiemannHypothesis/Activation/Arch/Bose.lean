module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Summable
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff

/-!
# Product formula on a Bose system with budgets for the rows and taps

As an archimedean growth hypothesis we use weighted ℓ¹ bounds just on the
finitely many tap polynomials. The absolute summability lemma then lets us
use the product formula at pressure level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open Graded NumberField OAI.NumberTheory.Transcendence Arith

variable {K A L X : Type} [Field K] [Field A]

/-- Absolute value on integral coefficients. -/
@[expose] def normIntegral (v : InfinitePlace K) : MulRingNorm (𝓞 K) :=
  MulRingNorm.mulRingNormEquivAbsoluteValue.symm
    (v.val.comp RingOfIntegers.coe_injective)

variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)

/-- Dampen intercepts proportionally to budgets. -/
@[expose] def damp (c : ℝ) : Bose (𝓞 K) L X :=
  T.place (fun x => ⟨(T.row x).site, (T.row x).b - c * a x⟩)
    (fun i => ⟨(T.loc i).site, (T.loc i).b - c * b i⟩)

private def budget : Deg X T.I →+ ℝ :=
  (T.place (fun x => ⟨0, a x⟩) (fun i => ⟨0, b i⟩)).score 1

private theorem score_apply (d : Deg X T.I) (t : ℝ) :
    T.score t d =
      (d.2.sum (fun i n => n * (T.loc i).b) - d.1.sum (fun x n => n * (T.row x).b)) / t := rfl

private theorem score_damp (d : Deg X T.I) (c t : ℝ) :
    T.score t d - (damp T a b c).score t d = (c * budget T a b d) / t := by
  unfold budget
  erw [score_apply, score_apply, score_apply, div_one, ← sub_div]
  simp only [damp, Bose.place]
  congr 1
  simp_rw [mul_sub, mul_left_comm _ c, Finsupp.sum_sub, ← Finsupp.mul_sum]
  abel

variable [Finite L] [Finite X]

private theorem summable
    (h : ∀ v i l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap i l) < Real.exp (b i))
    (v : InfinitePlace K) :
    Summable (fun p : L × Deg X T.I =>
      v ((T.graded 1 1).coeff p.1 p.2) * Real.exp (-budget T a b p.2)) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite T.I
  let := Fintype.ofFinite L
  refine (summable_prod_of_nonneg ?_).mpr ⟨fun l => ?_, (hasSum_fintype _).summable⟩
  · exact fun _ => mul_nonneg (v.val.nonneg _) (Real.exp_nonneg _)
  have H := summable_weighted (normIntegral v) a b (fun i => T.tap i l) (fun i => h v i l)
  have formula (d : Deg X T.I) :
      budget T a b d = (∑ i, d.2 i * b i) - ∑ x, d.1 x * a x := by
    unfold budget
    erw [score_apply, div_one]
    simp only [Bose.place]
    rw [Finsupp.sum_fintype, Finsupp.sum_fintype] <;> simp
  simp_rw [formula, Bose.graded_coeff, Pi.one_apply, one_mul, MvPolynomial.coeff_coe,
    Bose.powers, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_apply, Pi.pow_apply]
  exact H

variable [NumberField K]

/-- Product formula estimate for a Bose system over algebraic integers satisfying weighted ℓ¹ budgets.

Here `M` is total weight of `s`, `c` the damping factor, `t` the scale converting
displayed intercepts to score units (by division), and `τ = M * c / t` the
thermal parameter. `r` and `q` should be (real) pressure in each case.

The conclusion is at the level of raw pressure: in the sensors application
this still includes the dummy terms. We will subtract these using that they
are insensitive to the common shift within a sensor. -/
theorem pf_bose
    (h : ∀ v j l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap j l) < Real.exp (b j))
    {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i) :
    let f := i.comp (algebraMap (𝓞 K) K)
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t τ : ℝ),
      M = ∑ v : s, v.val.place.weight → 0 < M →
      τ = M * c / t → 0 < τ →
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ),
      (((damp T a b c).map f).graded t 1).pressure H.toPrice = r →
      (∀ v P, ((T.map f).graded t 1).pressure (P : H.Sample i τ v.val).price = q v P) →
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  intro f
  obtain ⟨C, hC⟩ := pf_pressure pf _ _ (summable T a b h)
  refine ⟨C, ?_⟩
  intro s M c t τ hm hM hτ hτ' r q hr hq
  have coeff : ((T.map f).graded t 1).coeff =
      fun l d => f ((T.graded 1 1).coeff l d) := by
    funext l d
    have := T.graded_map_coeff t f 1 l d
    rw [map_one] at this
    exact this
  exact hC s M τ hm hM hτ'
    (((damp T a b c).map f).graded t 1)
    ((T.map f).graded t 1)
    (fun _ _ => rfl)
    coeff coeff
    (fun d => by
      change M * (T.score t d - (damp T a b c).score t d) = _
      rw [score_damp, hτ]
      ring)
    r q hr hq

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
