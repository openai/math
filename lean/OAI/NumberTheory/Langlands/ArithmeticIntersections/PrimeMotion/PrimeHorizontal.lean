module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.WireSys.Translate

/-! Horizontal resolution for a prime motion. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] (m : PrimeMotion P G)

/-- Horizontal resolution. -/
abbrev horiz (close : Bool) := m.D.sub.horiz close

/-- Uncompleted horizontal arithmetic. -/
abbrev H : Arith := (m.horiz false).R

/-- Horizontal arithmetic with form completion. -/
abbrev horizontal : Arith := (m.horiz true).R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
