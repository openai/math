module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Tensor wall data. -/
@[ext]
structure TensorWalls (C : Sheet) where
  wall : Finset ℕ → WallRep C ℤ
  mul : Finset ℕ → Finset ℕ → HMat ℕ → HMat ℕ → C.Arr

namespace TensorWalls

open Sheet

variable {C C' : Sheet} (W : TensorWalls C)

abbrev X (s : Finset ℕ) (A : HMat ℕ) : C.Ob := (W.wall s).X A

abbrev d (s : Finset ℕ) (p : Wall ℤ) (A : HMat ℕ) : C.Arr := (W.wall s).d p A

/-- Apply a (strict monoidal) functor. -/
def map (F : C.Map C') : TensorWalls C' where
  wall s := {
    X A := F.ob (W.X s A)
    d p A := F.arr (W.d s p A) }
  mul s t A B := F.arr (W.mul s t A B)

variable (pool : Set ℕ) (D : Finset ℕ → WallDom)

/-- Strict agreement on valid arguments. -/
structure Agree (W' : TensorWalls C) : Prop where
  wall {s : Finset ℕ} : ↑s ⊆ pool → (W.wall s).Agree (D s) (W'.wall s)
  mul {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (D t).Valid B →
    W.mul s t A B = W'.mul s t A B

variable [C.Tensor]

/-- Right-action coherence, as for a padded system W with padding axes `pool`.
Multiplying W by Y on extra padding axes. Domains D on W, E on Y.
We will use this when D on `s` refers to axes consisting of `s` plus
the persistent axes.

No wall laws or properties of domains required by this definition;
normally sums of valid widths as here stay valid widths, and likewise
allowed walls on the factors are allowed on the target piece.
-/
structure RightAction (E : Finset ℕ → WallDom) (Y : TensorWalls C) : Prop where
  on {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    W.mul s t A B :ₒ W.X s A * Y.X t B ⟶ W.X (s ∪ t) (A + B)
  iso {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (W.mul s t A B).Iso
  mul_unit {s : Finset ℕ} {A} :
    ↑s ⊆ pool → (D s).Valid A → W.mul s ∅ A 0 = (W.X s A).id
  assoc {s t u : Finset ℕ} {A B H} :
    ↑s ⊆ pool → ↑t ⊆ pool → ↑u ⊆ pool → Disjoint s t → Disjoint s u → Disjoint t u →
    (D s).Valid A → (E t).Valid B → (E u).Valid H →
    W.mul (s ∪ t) u (A + B) H ⊚ W.mul s t A B * (Y.X u H).id =
      W.mul s (t ∪ u) A (B + H) ⊚ (W.X s A).id * Y.mul t u B H
  d_left {s t : Finset ℕ} {A B} {p : Wall ℤ} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (D s).Step p →
    W.mul s t (A + p.wt) B ⊚ W.d s p A * (Y.X t B).id =
      W.d (s ∪ t) p (A + B) ⊚ W.mul s t A B
  d_right {s t : Finset ℕ} {A B} {p : Wall ℤ} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (E t).Valid B →
    (E t).Step p →
    W.mul s t A (B + p.wt) ⊚ (W.X s A).id * Y.d t p B =
      W.d (s ∪ t) p (A + B) ⊚ W.mul s t A B

/-- Tensor coherence over `pool`, including strict unit. -/
structure Coherent : Prop extends W.RightAction pool D D W where
  unit : W.X ∅ 0 = 1
  comm {s t : Finset ℕ} {A B} :
    ↑s ⊆ pool → ↑t ⊆ pool → Disjoint s t → (D s).Valid A → (D t).Valid B →
    W.mul t s B A ⊚ (W.X s A).swap (W.X t B) = W.mul s t A B

end TensorWalls
end OAI.NumberTheory.BSD.RADCOM
