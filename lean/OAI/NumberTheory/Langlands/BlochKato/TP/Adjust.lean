module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Defs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Projector.Glue
import Mathlib.Tactic.NoncommRing

/-!
# Adapters for projector glue: caps and interpoland budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Projector

namespace Cap.Package.Caps
open ED ED.Torsion

variable [Quartic] [Package] {R : Type} [CommRing R] [Algebra K0 R]
  {p q : Mat R} {x : Line R}

theorem same (hp : Caps p x) (hq : Caps q x) : Same p q :=
  (caps_iff hp q).mp hq

theorem add_adjust (hp : Caps p x) (h : Mat R) : Caps (p + adjust p h) x :=
  (caps_iff hp _).mpr (same_add_adjust hp.idem h)

theorem sub_adjust (hp : Caps p x) (h : Mat R) : Caps (p - adjust p h) x :=
  (caps_iff hp _).mpr (same_sub_adjust hp.idem h)

end Cap.Package.Caps

namespace Projector

variable {R : Type} [CommRing R] {d : Type} [Fintype d] [DecidableEq d]
  {p q h : Matrix d d R}

/-- Staying within a budget when interpolating.
Correction `h` can vary, as long as its elements multiply `W` back into `W`. -/
theorem interpoland_mem (W : AddSubgroup R)
    (diff : p - q ∈ W.matrix)
    (diff_left : ∀ i j k l, (p - q) i j * (1 - p) k l ∈ W)
    (diff_right : ∀ i j k l, (p - q) i j * q k l ∈ W)
    (mul : ∀ i j, ∀ x ∈ W, h i j * x ∈ W) :
    interpoland p q h ∈ W.matrix := by
  have e : interpoland p q h = p - q -
      (p - q) * h * (1 - p) + q * h * (p - q) := by
    unfold interpoland adjust
    noncomm_ring
  rw [e]
  have aux (a b : Matrix d d R) (hab : ∀ i j k l, a i j * b k l ∈ W) :
      a * h * b ∈ W.matrix := by
    intro i l
    rw [Matrix.mul_apply]
    apply W.sum_mem
    intro k _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply W.sum_mem
    intro j _
    rw [mul_comm (a i j), mul_assoc]
    apply mul
    apply hab
  refine W.matrix.add_mem (W.matrix.sub_mem diff (aux _ _ diff_left)) (aux _ _ ?_)
  intro i j k l
  rw [mul_comm]
  apply diff_right

end Projector

end OAI.NumberTheory.Langlands.BlochKato.TP
