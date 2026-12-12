module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure

/-!
# Contracting a graded degree

If the view is retained on the remaining degrees, we can sum out a degree
provided its score covers any multiplier. This is the contraction used
to delete individual phases.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I Y J B : Type} [Field K] {v : AbsoluteValue K ℝ} {p : PlanePrice v}
  [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
  [TopologicalSpace K] [DiscreteTopology K]

/-- Degree contraction with diagonal factor.

The `HasSum` hypothesis just says the sum has finite support and the
expected value: we use the **discrete** topology on K. -/
public theorem Laws.contract [AddCommMonoid B] (law : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J) (r : Deg X I ≃+ Deg Y J × B)
    (u : Deg X I → K) (hu : a.degreeView.Pure u)
    (hl : b.label.center ≤ a.label.center)
    (hr : b.degreeView.comap (fun d => (r d).1) ≤ a.degreeView)
    (hsum : ∀ l e, HasSum (fun i => a.coeff l (r.symm (e, i)) * u (r.symm (e, i)))
      (b.coeff l e))
    (hscore : ∀ e i, u (r.symm (e, i)) ≠ 0 →
      b.score e + Real.log (v (u (r.symm (e, i)))) ≤ a.score (r.symm (e, i))) :
    b.pressure p ≤ a.pressure p := by
  classical
  -- First pay for and insert the scalar multiplier.
  let a' := { a with
    score := (b.score.comp (AddMonoidHom.fst ..)).comp r.toAddMonoidHom
    coeff := fun l d => a.coeff l d * u d }
  have h₁ : a'.pressure p ≤ a.pressure p := by
    rw [← add_zero (a.pressure p), ← EReal.coe_zero]
    refine law.diagonal a a' (.refl _) u hu ?_ le_rfl (fun _ _ => rfl) ?_
    · rfl
    · rintro d
      change u d ≠ 0 → b.score (r d).1 + Real.log (v (u d)) ≤ a.score d + 0
      simpa using hscore (r d).1 (r d).2
  -- Now apply the indicator kernel.
  apply le_trans _ h₁
  let U : L → Deg X I → Deg Y J → ℕ := fun _ d e => if (r d).1 = e then 1 else 0
  let φ := Nat.castRingHom K
  have hs (l) (e) : HasSum (fun d => a'.coeff l d * φ (U l d e)) (b.coeff l e) := by
    let f (i) := r.symm (e, i)
    have hi : Function.Injective f := fun _ _ h => (Prod.mk.inj (r.symm.injective h)).2
    refine (hi.hasSum_iff ?_).mp ?_
    · intro d hd
      have hne : (r d).1 ≠ e := fun h =>
        hd ⟨(r d).2, by simp [f, ← h]⟩
      simp [U, hne]
    · simpa [Function.comp_def, f, U, a'] using hsum l e
  have hf (l) (e) := (hs l e).summable.hasFiniteSupport_of_discreteTopology
  rw [← add_zero (a'.pressure p), ← EReal.coe_zero]
  refine law.kernel a' b φ (fun _ => p.ultra.apply_natCast_le_one (by simp) (by simp))
    U hl ?_ hf ?_ ?_
  · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => hr h.2.1) (fun _ _ _ h => h.2.2)
  · intro l e
    rw [← (hs l e).tsum_eq, tsum_eq_finsum (hf l e)]
  · intro l d e h
    by_cases h' : (r d).1 = e
    · change b.score e ≤ b.score (r d).1 + 0
      rw [h', add_zero]
    · simp [U, h'] at h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
