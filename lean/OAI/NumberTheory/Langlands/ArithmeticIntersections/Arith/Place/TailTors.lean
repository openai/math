module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsTail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Formal
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tail projections on local torsion as cokernel of parameter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

@[instance_reducible] def cutTailT (d : ℝ) (X : v.Tors) :
    Mor X (v.tailT d (v.forget X)) :=
  v.cutTail d (v.forget X)

theorem cutTailT_epic (d : ℝ) (X : v.Tors) :
    (v.cutTailT d X).Epic := v.cutTail_epic _ _

variable [v.Central]

theorem isTail_exact_T {X Y : v.Tors} {d : ℝ} {f : Mor X Y}
    (h : v.IsTail d (v.forget.map f)) :
    ExactA (tau d X) f := by
  change ExactA (v.param (max d 0) (v.forget_local _)) (v.forget.map f)
  apply (ExactA.epi_seq (v.triv (-max d 0) (v.forget_local X)).hom_epic).mp
  rw [v.triv_param_lower (le_max_right ..)]
  exact h.exact

theorem cutTailT_exact (d : ℝ) (X : v.Tors) :
    ExactA (tau d X) (v.cutTailT d X) := v.isTail_exact_T (v.isTail_cut _ _)

theorem len_ker_tau (ℓ : Length v.Tors ℝ) (X : v.Tors) (d : ℝ) :
    ℓ.sb (tau d X).ker = ℓ (v.tailT d (v.forget X)) := by
  apply add_left_cancel (a := ℓ.rk (tau d X))
  rw [add_comm, ℓ.ker_add_rk, ← ℓ.rk_epic (v.cutTailT_epic d X),
    ℓ.rk_add (v.cutTailT_exact d X)]

theorem forget_killed_iff {t : ℝ} (ht : 0 ≤ t) (X : v.Tors) :
    v.Killed t (v.forget X) ↔ tau t X = 0 := by
  change _ ↔ v.forget.map (tau t X) = 0
  rw [v.forget_tau ht, ← (v.triv (-t) (v.forget_local X)).hom_epic.cancel,
    v.triv_param_lower ht, Mor.seq_zero, v.lower_eq_zero ht]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
