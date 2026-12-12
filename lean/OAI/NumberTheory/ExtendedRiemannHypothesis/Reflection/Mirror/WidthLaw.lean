module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages

/-!
# Width of finite sets

The interface to TensorRate results on diagonal prices. Widths of finite sets of sites are monotone
and submodular on intersecting sets; pairs give the distance and triples satisfy a
semiperimeter bound. On any convex Euclidean planar region, width is mean width in
the Gaussian normalization (ERH manuscript `t:flat`).

Here and throughout the mirror argument we use the TensorRate `TensorPrice.Price` formalism, on
possibly infinite site sets; the individual tensors remain finite.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Facts about `wid` used in the mirror argument. -/
class WidthLaw : Prop where
  /-- Agreement with widths indexed by any finite type. -/
  eq_width {K X I : Type} [Field K] [Finite I] (p : Price K X)
      (A : Finset X) (f : I → X) (hf : Set.range f = A) :
      wid p A = p.width f
  /-- Evaluation on pairs. -/
  pair {K X : Type} [Field K] [DecidableEq X] (p : Price K X) (x y : X) :
      wid p {x,y} = p.d x y
  /-- Semiperimeter upper bound. -/
  triple {K X : Type} [Field K] [DecidableEq X] (p : Price K X) (x y z : X) :
      wid p {x,y,z} ≤ (p.d x y + p.d y z + p.d z x) / 2
  /-- Width is monotone. -/
  mono {K X : Type} [Field K] (p : Price K X) :
      Monotone (wid p)
  /-- Submodularity on intersecting sets. -/
  submod {K X : Type} [Field K] [DecidableEq X] (p : Price K X)
      {A B : Finset X} (h : (A ∩ B).Nonempty) :
      wid p (A ∪ B) + wid p (A ∩ B) ≤ wid p A + wid p B
  /-- Flat law, stated for maps on the whole plane, isometric on a convex region. -/
  flat {K X : Type} [Field K] [DecidableEq X] (p : Price K X)
      (C : Set Plane) (hC : Convex ℝ C) (f : Plane → X)
      (hf : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y)
      (A : Finset Plane) (hA : (A : Set Plane) ⊆ C) :
      wid p (A.image f) = Flat.width A

namespace WidthLaw

variable [WidthLaw] {K X Y : Type} [Field K] [DecidableEq X] (p : Price K X)

/-- Width of the image. -/
lemma image (A : Finset Y) (f : Y → X) :
    wid p (A.image f) = wid (p.pull f) A := by
  rw [eq_width p _ (f ∘ (Subtype.val : A → Y)) (by simp [Set.range_comp])]
  unfold wid
  rw [Price.width_pull]

/-- Width in the plane. -/
lemma plane_image (f : Plane → X) (hf : ∀ x y, p.d (f x) (f y) = dist x y)
    (A : Finset Plane) :
    wid p (A.image f) = Flat.width A :=
  flat p Set.univ (convex_univ) f (fun x _ y _ => hf x y) A (Set.subset_univ _)

/-- Width in the plane. -/
lemma plane (p : Price K Plane) (hp : p.d = dist) (A : Finset Plane) :
    wid p A = Flat.width A := by
  simpa using plane_image p id (by rw [hp]; simp) A

/-- Diminishing increments. -/
lemma increment {A B : Finset X} (ha : A.Nonempty) (h : A ⊆ B) (x : X) :
    wid p (insert x B) - wid p B ≤ wid p (insert x A) - wid p A := by
  have hs : A ⊆ insert x A ∩ B := Finset.subset_inter (Finset.subset_insert _ _) h
  have hu : (insert x A ∪ B) = insert x B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr h]
  have hh := submod p (ha.mono hs)
  rw [hu] at hh
  linarith [mono p hs]

end WidthLaw
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
