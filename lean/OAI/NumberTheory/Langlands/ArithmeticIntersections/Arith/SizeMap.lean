module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-!
# Pullback of sizes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith} {l : S.C → ℝ}

private theorem tors (m : TMap R S)
    (h : ∀ P, S.rank (m.g P) = R.rank P) (X) [hx : IsTorsion X] :
    IsTorsion (m.c X) := by
  apply S.rk_eq_zero.mp
  exact (S.rank_iso (m.fiber.app X)).trans ((h _).trans (R.rk_eq_zero.mpr hx))

theorem IsTorsionSize.compTMap (hl : IsTorsionSize l) (m : TMap R S)
    (h : ∀ P, S.rank (m.g P) = R.rank P) :
    IsTorsionSize (l ∘ m.c) where
  nonneg X _ := by
    have := tors m h X
    exact hl.nonneg _
  add {X Y Z} _ _ _ short := by
    have := tors m h Y
    exact hl.add (m.exactC short)
  tensor A X _ := by
    have := tors m h X
    refine (hl.iso (m.tc.mul A.obj X)).symm.trans ?_
    exact (hl.tensor (m.bundle A) _).trans (congrArg (· * l (m.c X)) (h A.gen))

theorem IsTorsionSize.compMap (hl : IsTorsionSize l) (m : Map R S) :
    IsTorsionSize (l ∘ m.c) :=
  hl.compTMap m.toTMap m.rank_eq
theorem IsBoundedSize.compMap (hl : IsBoundedSize l) (m : Map R S) :
    IsBoundedSize (l ∘ m.c) where
  toIsTorsionSize := hl.toIsTorsionSize.compMap m
  le_deg X _ := by
    have := tors m.toTMap m.rank_eq X
    exact (hl.le_deg _).trans_eq (m.deg_eq X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
