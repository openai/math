module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-!
# Evaluated length on local torsion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : Place R} (e : v.Eval)

def length : Length v.Tors ℝ where
  toFun X := e.len (v.forget X)
  add h := e.len_exact (v.forget_local _) (v.torsSub.incl_exact h)
  nonneg _ := e.len_nonneg _
  zero := by
    have s : ShortExactA (aid (0 : R.C)) (aid _) :=
      ⟨(IsoA.refl _).hom_monic,
        fun x => ⟨fun _ => ⟨x, by simp⟩, fun _ => (IsZeroA.zero R.C).all_eq_zero _⟩,
        (IsoA.refl _).hom_epic⟩
    exact add_left_cancel ((e.len_exact v.isLocal_zero s).symm.trans (add_zero _).symm)

theorem length_forget (X : v.Tors) : e.len (v.forget X) = e.length X := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
