module

public import OAI.NumberTheory.Langlands.LocalConditions
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.ArithmeticGeometry.Langlands.PClosure

/-!
# Bloch–Kato local conditions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable [PeriodRings] {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]
    (X : FRep E (AbsGal K))

/-- Bloch–Kato local condition in $H^1$. Labels strict/e/f/g/relaxed.
At residue characteristic `p`, e/f/g via the indicated period rings (`pCondition`);
away from `p`, zero / kernel on inertia / everything. Strict = zero,
relaxed = everything. The period-ring data is abstracted by `PeriodRings`. -/
def localCondition : BK → Submodule E X.H1 :=
  if h : (resChar K).val = p then X.pCondition (pGal K p h)
  else X.awayCondition (AbsGal.inertia K)

variable {p}

lemma localCondition_at (h : (resChar K).val = p) :
    X.localCondition p = X.pCondition (pGal K p h) :=
  dite_eq_left h

lemma localCondition_away (h : (resChar K).val ≠ p) :
    X.localCondition p = X.awayCondition (AbsGal.inertia K) :=
  dite_eq_right h

@[simp] lemma localCondition_strict : X.localCondition p .strict = ⊥ := by
  unfold localCondition; split <;> rfl

@[simp] lemma localCondition_relaxed : X.localCondition p .relaxed = ⊤ := by
  unfold localCondition; split <;> rfl

end OAI.NumberTheory.Langlands.FRep
