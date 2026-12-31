module

public import OAI.NumberTheory.Langlands.ExplicitRational
public import OAI.NumberTheory.Langlands.ExplicitData.ExplicitDefs
public import OAI.NumberTheory.Langlands.EulerData.Trace

/-!
# Explicit data of Euler data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


namespace EulerData

variable {K : Type} [Field K] [NumberField K]
  (D : EulerData K) {h : ℝ → ℂ}

/-- Regroup local terms by rational primes. -/
def explicit : ExplicitData where
  coeff := rationalCoeffs D.coeff
  logQ := Real.log D.conductor
  pos := D.shifts
  neg := 0

lemma explicit_shiftSum (f : ℂ → ℂ) :
    D.explicit.shiftSum f = (D.shifts.map f).sum := by
  simp [ExplicitData.shiftSum, explicit]

lemma summable_primeTerm_of_compact (hh : HasCompactSupport h) :
    Summable (D.primeTerm h) :=
  summable_weightK_mul (b := D.coeff) hh

lemma explicit_hasSum {a : ℂ} (hh : HasSum (D.primeTerm h) a) :
    HasSum (D.explicit.primeTerm h) a :=
  hasSum_rationalCoeffs (b := D.coeff) h hh

lemma explicit_half_of_summable (hh : Summable (D.primeTerm h)) :
    D.explicit.half h = D.half h := by
  rw [ExplicitData.half, half, explicit_shiftSum, (D.explicit_hasSum hh.hasSum).tsum_eq]
  rfl

lemma explicit_half (hh : HasCompactSupport h) :
    D.explicit.half h = D.half h :=
  D.explicit_half_of_summable (D.summable_primeTerm_of_compact hh)

lemma explicit_trace (hh : HasCompactSupport h) :
    D.explicit.trace h = D.trace h := by
  rw [ExplicitData.trace, trace, D.explicit_half hh, D.explicit_half]
  exact (hh.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)

end EulerData
end OAI.NumberTheory.Langlands
