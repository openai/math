module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorPure
import OAI.NumberTheory.Langlands.AFExact

/-!
# Tensoring Koszul sequences
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {O X Y Z : R.C} [IsBundle Z]
    {a : Mor O X} {b : Mor O Y} {c : Mor X Z} {d : Mor Y Z}

theorem koszul_wr (h : ShortExactA (bip.lift a b) (bip.desc c (-d))) (A : R.C) :
    ShortExactA (bip.lift (a ▷ₐ A) (b ▷ₐ A)) (bip.desc (c ▷ₐ A) (-(d ▷ₐ A))) := by
  let F := tRight A
  refine (short_wr h A).of_iso (.refl _) (F.bipIso X Y) (.refl _) ?_ ?_
  · simpa using! F.bipIso_lift a b
  · symm
    rw [IsoA.hom_seq_eq_iff]
    simpa using! (F.bipIso_desc c (-d)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
