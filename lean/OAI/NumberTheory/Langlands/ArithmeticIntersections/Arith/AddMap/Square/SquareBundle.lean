module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Nat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! Squares of natural transformations on bundles. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square

open scoped Ac

variable {R S : Arith} {m n : AddMap R S} {c : AT m.c n.c} {g : AT m.g n.g}

theorem bundle_map (h : m.Square n c g) (A : R.Bundle) :
    (m.bundle A).map (n.bundle A) (c.app A.obj) = g.app A.gen := by
  rw [Bundle.map_eq_iff]
  dsimp [AddMap.bundle]
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (g.natural A.iso.hom).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square
