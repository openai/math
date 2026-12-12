module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Bijection

/-!
The Beck-Chevalley rule. Cf. PeriodBounds.LabelOperators.Exactness.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

variable [M : World] [Arith M] [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {A B C : Wire}

lemma size_exact {f : Hom A B} {g : Hom B C} (h : f.Exact g) (x : b.Obj B) :
    size (pull f x) + size (push g x) = size x + size (pull (b := b) f ⊥) := by
  obtain ⟨p,s,rfl⟩ := h.left_factor
  rw [pull_comp,pull_comp,size_pull_surj s,size_pull_surj s,pull_bot g.kin_inj,
    size_bot,size_push]
  ring

lemma beck {D : Wire} {f : Hom A B} {g : Hom C B} {u : Hom D A} {v : Hom D C}
    (h : Hom.Square f g u v) (x : b.Obj A) :
    pull g (push f x) = push v (pull u x) := by
  let l := pull g (push f x)
  let r := push v (pull u x)
  have diff (z : b.Obj C) :
      gap r z - gap l z = size (pull u x) - size x - size (pull (b := b) (u.prod v) ⊥)
        - size l + size (push f x) := by
    have e := size_exact (Hom.square_iff.mp h) (prod x z)
    rw [size_prod,pull_pair,push_coprod,push_neg,size_inf,sup_comm,size_sup,
      gap_adj, ← gap_adj v] at e
    have d := gap_sub l z
    rw [ht_eq,ht_eq] at d
    unfold r
    unfold l at *
    linarith only [e,d]
  have eq (z : b.Obj C) : gap l z = gap r z := by
    rw [eq_comm,← sub_eq_zero,diff,← diff ⊤,gap_zero.mpr le_top,gap_zero.mpr le_top,sub_self]
  exact le_antisymm (gap_zero.mp ((eq r).trans (gap_self _)))
    (gap_zero.mp ((eq l).symm.trans (gap_self _)))

lemma push_inf_pull (f : Hom A B) (x : b.Obj A) (y : b.Obj B) :
    push f (x ⊓ pull f y) = push f x ⊓ y := by
  have h := push_mono f (inf_le_left (a := x) (b := pull f y))
  refine eq_of_size_le (le_inf h ((adj f ..).mpr inf_le_right)) ?_
  have d := gap_push f x (x ⊓ pull f y)
  rw [gap_of_le h, ht_eq, ht_eq, inf_comm, gap_inf_right_eq le_rfl] at d
  rw [size_inf,gap_adj,inf_comm]
  linarith only [d]

lemma pull_push_sup (f : Hom A B) (x : b.Obj A) (y : b.Obj B) :
    pull f (push f x ⊔ y) = x ⊔ pull f y := by
  have h := pull_mono f (le_sup_right (a := push f x) (b := y))
  symm
  refine eq_of_size_le (sup_le ((adj f ..).mp le_sup_left) h) ?_
  have d := gap_pull f (push f x ⊔ y) y
  rw [gap_of_le h,ht_eq,ht_eq,gap_sup_left_eq le_rfl,gap_adj] at d
  rw [size_sup]
  linarith only [d]

end OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
