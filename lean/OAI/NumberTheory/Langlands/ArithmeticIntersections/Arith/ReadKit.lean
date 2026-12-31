module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadDeficit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked

/-!
# Reading deficit at clear passive grids and prism models (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class ReadKit : Prop where
  has_prismatic {R : Arith} [R.Coherent] [R.Complete] {v : R.Place}
    (s : Specialization v) [s.Good] {len} (hl : v.Focus len) : s.Prismatic len
  can_read {R : Arith} [R.Coherent] [R.Complete] [R.Excess] {v : R.Place}
    (s : Specialization v) [s.Good] {len} (hl : v.Focus len) : s.CanRead len

namespace Specialization

export ReadKit (has_prismatic can_read)

end Specialization

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
