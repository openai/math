module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalTau
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithTail
public import OAI.NumberTheory.Langlands.Bundle
import OAI.NumberTheory.Langlands.FB.Prefix

/-!
# Formal completion of an arithmetic bundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

/-- Tail quotient as a local torsion object. -/
@[instance_reducible] def tailT (d : ℝ) : AF R.C v.Tors where
  obj X := ⟨v.tail d X, v.isLocal_reduce _ _ _⟩
  map f := (v.tail d).map f
  map_aid := (v.tail d).map_aid
  map_seq := (v.tail d).map_seq
  map_add := (v.tail d).map_add

@[instance_reducible] def tailDropT {d e : ℝ} (h : d ≤ e) (X : R.C) :
    Mor (v.tailT e X) (v.tailT d X) := v.tailDrop h X

theorem len_tailT (X : R.C) [IsBundle X] (d : ℝ) :
    Langlands.len v.Tors (v.tailT d X) = max d 0 * R.rk X := by
  change R.deg (v.reduce (-d) 0 X) / v.weight = _
  rw [deg_reduce, mul_assoc, mul_div_cancel_left₀ _ v.weight_pos.ne']
  simp [width]

variable [v.Central]

theorem tailDropT_exact {d e : ℝ} (h : d ≤ e) (X : R.C) :
    ExactA (tau d (v.tailT e X)) (v.tailDropT h X) := by
  change ExactA (v.param (max d 0) (v.isLocal_reduce _ _ _)) (v.tailDrop h X)
  apply (ExactA.epi_seq (v.triv (-max d 0) (v.isLocal_reduce _ _ _)).hom_epic).mp
  rw [v.triv_param_lower (le_max_right ..)]
  exact v.tailDrop_exact _ _

/-- Formal bundle of an arithmetic bundle. -/
@[instance_reducible] def formalObj (X : R.C) [IsBundle X] : FB v.Tors :=
  FB.Tower.toFB {
    obj d := v.tailT d X
    down h := v.tailDropT h X
    trans h k := v.tailDrop_trans h k X
    epic h := v.tailDrop_epic h X
    exact h := v.tailDropT_exact h X
    prefix_exists := by
      exact FB.prefix_exists_linear (fun d => v.tailT d X) (fun h => v.tailDropT h X)
        (fun h => v.tailDrop_epic h X) (fun h => v.tailDropT_exact h X)
        _ (v.len_tailT X)
  }

variable {X Y Z : R.C} [IsBundle X] [IsBundle Y] [IsBundle Z]

/-- Integral map on formal completions. -/
def formalMap (f : Mor X Y) : Mor (v.formalObj X) (v.formalObj Y) :=
  FB.mkMor (fun d => (v.tailT d).map f) fun h => v.tailDrop_nat h f

@[simp] theorem formalMap_aid (X : R.C) [IsBundle X] :
    v.formalMap (aid X) = aid _ := FB.ext fun d => (v.tailT d).map_aid _

@[simp] theorem formalMap_seq (f : Mor X Y) (g : Mor Y Z) :
    v.formalMap (f ≫ₐ g) = v.formalMap f ≫ₐ v.formalMap g :=
  FB.ext fun d => (v.tailT d).map_seq f g

/-- Simpler name for bundled users. -/
abbrev formal (A : R.Bundle) := v.formalObj A.obj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
