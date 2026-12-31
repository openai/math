module

public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.ED.Code.Phases
public import OAI.NumberTheory.Langlands.ED.Code.Unary
public import OAI.NumberTheory.Langlands.ED.Division.UnaryLaw
import OAI.NumberTheory.Langlands.ED.Code.UnaryResult
import OAI.NumberTheory.Langlands.ED.Division.Spell
import OAI.NumberTheory.Langlands.ED.Code.Normalize

/-! # Gauge-fixed torsion evaluations on the standard division model -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Standard
open Code

theorem normalized_torsion :
    ∃ (_ : TorsionData) (_ : Phases), TorsionLaws ∧ PhaseLaws ∧ Compatible :=
  normalized torsion

scoped instance : TorsionData := normalized_torsion.choose
scoped instance : Phases := normalized_torsion.choose_spec.choose
scoped instance : TorsionLaws := normalized_torsion.choose_spec.choose_spec.1
scoped instance : PhaseLaws := normalized_torsion.choose_spec.choose_spec.2.1
scoped instance : Compatible := normalized_torsion.choose_spec.choose_spec.2.2

scoped instance : UnaryLaws := unaryLaws
scoped instance : Division.UnaryLaw := Division.unaryLaw

end OAI.NumberTheory.Langlands.ED.Standard
