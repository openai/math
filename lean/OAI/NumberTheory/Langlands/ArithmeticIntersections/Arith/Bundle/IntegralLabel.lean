module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Meter.Proj
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.Meter.Categorical
import OAI.NumberTheory.Langlands.Meter.Pull
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Integral labels on bundle fibers

The neutral case reduces integrality to clear cells.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} {S : Type*} [MeasurableSpace S]

/-- All event projections are integral. For nonmeasurable sets
these projections are defined to be zero. -/
def IntegralLabel (A : R.Bundle) (m : Meter A.Cut S) : Prop :=
  ∀ D, A.Integral A (m.proj D)

private theorem neutral_case (X : R.N) (m : Meter (Sb (R.nGen X)) S) :
    (R.ofN X).IntegralLabel m ↔ ∀ D, (R.ofN X).Clear (m.cell D) := by
  constructor
  · intro h D
    apply (R.exists_sub_nGen_iff X _).mp
    obtain ⟨f, hf⟩ := h D
    change Mor X X at f
    refine ⟨f.range, (R.exact_nGen.sub_range f).trans ?_⟩
    change R.nGen.map f = m.proj D at hf
    rw [hf, Meter.proj_range]
  · intro h D
    obtain ⟨p, e⟩ := Meter.exists_push (m := m) (f := R.scales_nGen.rankHom X)
      zero_lt_one (fun d _ => (R.exists_sub_nGen_iff X _).mpr (h d))
    rw [← e, Meter.proj_push]
    exact ⟨R.nObj.map (p.proj D), rfl⟩

theorem Neutral.integralLabel_iff {A : R.Bundle} (h : A.Neutral) (m : Meter A.Cut S) :
    A.IntegralLabel m ↔ ∀ D, A.Clear (m.cell D) :=
  neutral_case h.inN m

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
