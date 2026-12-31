module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleState
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-!
# Scaling arithmetic evaluation spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Arith.Place.Scales

open _root_.MeasureTheory

variable [EvalSimplex] {R : Arith} {c d : {x : ℝ // 0 < x}}
variable {v : R.Place} {w : (R.scale c).Place} (h : v.Scales w d)

include h in
theorem exists_eval :
    ∃ g : v.Eval ≃ₜ w.Eval, MeasurePreserving g v.law w.law ∧
      ∀ e X, (g e).len X = d * e.len X := by
  let f (e : v.Eval) : (R.scale c).C → ℝ := fun X => d * e.len X
  obtain ⟨g, cont, mp, eq⟩ := EvalSimplex.unique w v.law f
    (continuous_pi fun X => continuous_const.mul (Eval.continuous_len v X))
    (fun e => (h.extremeState_iff _).mpr (EvalExtreme.isExtreme e))
    (fun X hx => by
      unfold f
      rw [integral_const_mul, v.integral_len ((h.isLocal_iff X).mp hx)]
      exact (h.len X).symm)
  have gl e X : (g e).len X = d * e.len X := congr_fun (eq e) X
  have inj : Function.Injective g := by
    intro e e' E
    exact Eval.ext fun X _ => mul_left_cancel₀ d.property.ne' (by erw [← gl, ← gl, E])
  have surj : Function.Surjective g := by
    intro x
    by_contra hn
    have ho := (isCompact_range cont).isClosed.isOpen_compl
    have hp := ho.measure_pos w.law ⟨x, hn⟩
    rw [← mp.measure_preimage ho.measurableSet.nullMeasurableSet] at hp
    simp at hp
  exact ⟨(Equiv.ofBijective g ⟨inj,surj⟩).toHomeomorphOfContinuousClosed cont cont.isClosedMap,
    mp, gl⟩

def eval : v.Eval ≃ₜ w.Eval := h.exists_eval.choose

theorem eval_mp : MeasurePreserving h.eval v.law w.law :=
  h.exists_eval.choose_spec.1

theorem eval_len (e : v.Eval) (X : R.C) :
    (h.eval e).len X = d * e.len X :=
  h.exists_eval.choose_spec.2 e X

end Arith.Place.Scales
end OAI.NumberTheory.Langlands.ArithmeticIntersections
