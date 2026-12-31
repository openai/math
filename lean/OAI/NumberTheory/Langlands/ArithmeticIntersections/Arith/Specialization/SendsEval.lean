module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.PrismSandwich

/-!
# Transporting specialization of bounded scores to a point evaluation
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} [Full R] [LMS.RevalueAPI.{0}] [EvalRank] {v : R.Place}
  (s : Specialization v) [s.Good] (e : v.Eval) {A : Row R.B}

theorem sends_eval {f : Score A.bdl.Cut} {x : v.Lat A.bdl} (hx : (s.prism A.bdl).Sends f x) :
    (s.prismEval e A).Sends f ⟨e.pt x⟩ := by
  have h := hx.sandwich
  apply Prism.Sandwich.sends
  constructor
  · intro a b hab
    change ((s.prismEval e A).strip _ _ _).val ≤ e.pt (A := A) x ⊔ shift 0 a
    simpa only [s.strip_prismEval _ _ hab.le, s.strip_prism _ hab.le, e.pt_sup, e.pt_shift, e.pt_zero]
      using e.pt_mono (A := A) (h.lo hab)
  · intro a b hab
    change (e.pt (A := A) x ⊔ shift 0 a) ⊓ shift 0 b ≤ ((s.prismEval e A).strip _ _ _).val
    simpa only [s.strip_prismEval _ _ hab.le, s.strip_prism _ hab.le, e.pt_inf, e.pt_sup, e.pt_shift,
      e.pt_zero] using e.pt_mono (A := A) (h.hi hab)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
