module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
public import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Tactic.Linarith

/-!
# Length on intervals

Use `Set.Iic b` or `Set.Icc a b` (`[Fact (a ≤ b)]`) for compatibility with
mathlib's complete lattice instances.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open Set

variable {X Y : Type*}

section

variable [Preorder X] [UniformSpace X] [OrderClosedTopology X] [CompleteSpace X] {a b : X}

instance (priority := 90) : CompleteSpace (Icc a b) := isClosed_Icc.completeSpace_coe
instance (priority := 90) : CompleteSpace (Iic b) := isClosed_Iic.completeSpace_coe
instance (priority := 90) : CompleteSpace (Ici a) := isClosed_Ici.completeSpace_coe

end

variable [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

variable [Lattice Y] [BoundedOrder Y] [MetricSpace Y]

/-- Pull back along an isometric lattice embedding. -/
@[instance_reducible]
def LengthLattice.ofEmbedding (f : Y → X)
    (hi : ∀ y z, f (y ⊓ z) = f y ⊓ f z)
    (hs : ∀ y z, f (y ⊔ z) = f y ⊔ f z)
    (hd : ∀ y z, dist (f y) (f z) = dist y z) : LengthLattice Y where
  size y := size (f y) - size (f ⊥)
  isSize := {
    bot := sub_self _
    strictMono := by
      intro y z h
      have he : f y < f z := by
        refine lt_of_le_of_ne (inf_eq_left.mp ?_) (fun hy => h.ne ?_)
        · rw [← hi, inf_eq_left.mpr h.le]
        · exact dist_eq_zero.mp (by rw [← hd, hy, dist_self])
      exact sub_lt_sub_right (size_strictMono he) _
    modular y z := by
      rw [hi, hs]
      linarith [size_inf_add_size_sup (f y) (f z)] }
  dist_eq y z := by rw [← hd, LengthLattice.dist_eq, hi, hs]; linarith

variable {a b : X}

instance [Fact (a ≤ b)] : LengthLattice (Icc a b) :=
  .ofEmbedding (fun x => (x : X)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : LengthLattice (Ici a) :=
  .ofEmbedding (fun x => (x : X)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : LengthLattice (Iic b) where
  size x := size (x : X)
  isSize := {
    bot := size_bot
    strictMono := fun _ _ h => size_strictMono (X := X) h
    modular x y := size_inf_add_size_sup (x : X) (y : X) }
  dist_eq x y := LengthLattice.dist_eq (x : X) (y : X)

theorem size_Icc [Fact (a ≤ b)] (x : Icc a b) :
    size x = size (x : X) - size a := rfl

theorem size_Ici (x : Ici a) : size x = size (x : X) - size a := rfl

theorem size_Iic (x : Iic b) : size x = size (x : X) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
