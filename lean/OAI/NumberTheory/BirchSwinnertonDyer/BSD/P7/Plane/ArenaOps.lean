module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Arena
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Blocks in the reading domain

We record the lattice operations and metric behavior of a single block.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Plane

open SharedCat

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] (P : Plane X)

@[simp] theorem cylX_size (x : X) : size (P.cylX x) = size x := by
  simpa [P.topY] using P.independent x ⊤

@[simp] theorem cylY_size (y : P.Y) : size (P.cylY y) = size y := by
  simpa [P.topX] using P.independent ⊤ y

theorem block_size (x : X) (y : P.Y) :
    size (P.block x y) = 1 - (1 - size x) * (1 - size y) := by
  have hm := LengthLattice.isSize.modular (P.cylX x) (P.cylY y)
  rw [P.independent, P.cylX_size, P.cylY_size] at hm
  unfold block
  linarith

@[simp] theorem block_top_left (y : P.Y) : P.block ⊤ y = ⊤ := by simp [block]
@[simp] theorem block_top_right (x : X) : P.block x ⊤ = ⊤ := by simp [block]
@[simp] theorem block_bot_left (y : P.Y) : P.block ⊥ y = P.cylY y := by simp [block]
@[simp] theorem block_bot_right (x : X) : P.block x ⊥ = P.cylX x := by simp [block]

theorem block_mono {x x' : X} {y y' : P.Y} (hx : x ≤ x') (hy : y ≤ y') :
    P.block x y ≤ P.block x' y' :=
  sup_le_sup (OrderHomClass.mono P.cylX hx) (OrderHomClass.mono P.cylY hy)

theorem block_sup_left (x x' : X) (y : P.Y) :
    P.block (x ⊔ x') y = P.block x y ⊔ P.block x' y := by
  simp only [block, map_sup]
  ac_rfl

theorem block_sup_right (x : X) (y y' : P.Y) :
    P.block x (y ⊔ y') = P.block x y ⊔ P.block x y' := by
  simp only [block, map_sup]
  ac_rfl

private theorem preserves_inf {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
    (f : X → Y) (c : ℝ) (hs : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (hw : ∀ a, size (f a) = 1 - (1 - size a) * c) (a b : X) :
    f (a ⊓ b) = f a ⊓ f b := by
  have hm : Monotone f := fun _ _ h => by rw [← sup_eq_right, ← hs, sup_eq_right.mpr h]
  by_contra hne
  have hlt := LengthLattice.isSize.strictMono (lt_of_le_of_ne
    (le_inf (hm inf_le_left) (hm inf_le_right)) hne)
  have h := LengthLattice.isSize.modular (f a) (f b)
  rw [← hs, hw, hw, hw] at h
  rw [hw] at hlt
  linarith only [h, hlt, congrArg (· * c) (LengthLattice.isSize.modular a b)]

theorem block_inf_left (x x' : X) (y : P.Y) :
    P.block (x ⊓ x') y = P.block x y ⊓ P.block x' y :=
  preserves_inf (P.block · y) _ (fun _ _ => P.block_sup_left ..)
    (fun _ => P.block_size ..) x x'

theorem block_inf_right (x : X) (y y' : P.Y) :
    P.block x (y ⊓ y') = P.block x y ⊓ P.block x y' :=
  preserves_inf (P.block x) (1 - size x) (P.block_sup_right x)
    (fun _ => by rw [P.block_size, mul_comm]) y y'

theorem block_finset_inf_left {ι : Type*} (s : Finset ι) (x : ι → X) (y : P.Y) :
    P.block (s.inf x) y = s.inf (fun i => P.block (x i) y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, P.block_inf_left, ih]

theorem block_finset_inf_right {ι : Type*} (x : X) (s : Finset ι) (y : ι → P.Y) :
    P.block x (s.inf y) = s.inf (fun i => P.block x (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, P.block_inf_right, ih]

theorem block_dist_left (x x' : X) (y : P.Y) :
    dist (P.block x y) (P.block x' y) = (1 - size y) * dist x x' := by
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← P.block_sup_left, ← P.block_inf_left,
    P.block_size, P.block_size]
  ring

theorem block_dist_right (x : X) (y y' : P.Y) :
    dist (P.block x y) (P.block x y') = (1 - size x) * dist y y' := by
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, ← P.block_sup_right, ← P.block_inf_right,
    P.block_size, P.block_size]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Plane
