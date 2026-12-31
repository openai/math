module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActOrder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore

/-!
# The system of horizontal cuts

For a sample (in particular a prime motion), on each neutral wire the cuts
are the core cuts and the action is the core action. We bundle this into
a subaction if possible (otherwise a default).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public noncomputable section

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}

open Classical in
/-- Horizontal wire system and action for a sample. -/
def Sample.D {G : Type} [Group G] [TopologicalSpace G]
    (s : Sample P G) : R.wires.SubRightAct (TimeGroup G) :=
  if h : ∃ a : R.wires.SubRightAct (TimeGroup G),
      ∀ (X : R.N) (p : R.wires.pred X),
      (a.sub.mem p ↔ s.Core (R.ofN X) p) ∧
      (∀ z, a.eval z p = s.act (R.ofN X) z p) then
    h.choose
  else Classical.ofNonempty

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Horizontal wire system for a prime motion. -/
abbrev PrimeMotion.D (m : PrimeMotion P G) := m.sample.D

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections
