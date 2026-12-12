module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Blocks
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Direct sum law and the tensor semiring

The set of all restrictions to a test layout sends direct sums to
Minkowski sums. It detects equality in the semiring. With multiplexing
(`Separation`), we'll implement the direct sums this way.

Compare OAI/LinearAlgebra/SpectralBooks (`TensorSemiring`,
`SiteTensor` etc.); we don't import that development.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Pointwise

variable {K S J X Y : Type} [Field K]

namespace TensorClass

instance : LE (TensorClass K S) where
  le := Quotient.lift₂ (fun a b : Obj K S => b.Res a)
    (fun _ _ _ _ h g => propext ⟨fun f => g.2.trans (f.trans h.1),fun f => g.1.trans (f.trans h.2)⟩)

lemma tensorClass_le {x y : Obj K S} : tensorClass x ≤ tensorClass y ↔ y.Res x := Iff.rfl

instance : PartialOrder (TensorClass K S) where
  le_refl x := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    exact tensorClass_le.mpr (.refl _)
  le_trans x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    simp only [tensorClass_le]
    exact fun f g => g.trans f
  le_antisymm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact fun f g => tensorClass_eq.mpr ⟨tensorClass_le.mp g,tensorClass_le.mp f⟩

scoped instance : Zero (TensorClass K S) := ⟨tensorClass 0⟩
scoped instance : One (TensorClass K S) := ⟨tensorClass 1⟩
scoped instance : Mul (TensorClass K S) where
  mul := Quotient.lift₂ (fun a b : Obj K S => tensorClass (a*b))
    (fun _ _ _ _ f g => tensorClass_eq.mpr ⟨f.1.mul g.1,f.2.mul g.2⟩)

lemma tensorClass_zero : tensorClass 0 = (0 : TensorClass K S) := rfl
lemma tensorClass_one : tensorClass 1 = (1 : TensorClass K S) := rfl
lemma tensorClass_mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y := rfl

scoped instance : CommMonoidWithZero (TensorClass K S) where
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    exact congrArg tensorClass (mul_assoc x y z)
  mul_comm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact congrArg tensorClass (mul_comm x y)
  one_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (one_mul x)
  mul_one x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_one x)
  zero_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (zero_mul x)
  mul_zero x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_zero x)

def mapTensorClass : Obj K S →*₀ TensorClass K S where
  toFun := tensorClass
  map_zero' := tensorClass_zero
  map_one' := tensorClass_one
  map_mul' := tensorClass_mul

lemma tensorClass_pow (x : Obj K S) (n : ℕ) : tensorClass (x^n) = tensorClass x ^ n :=
  map_pow mapTensorClass x n

lemma tensorClass_eq_zero {x : Obj K S} : tensorClass x = 0 ↔ x = 0 :=
  ⟨fun e => by
    by_contra hx
    exact ((tensorClass_eq.mp (show tensorClass x = tensorClass 0 from e)).2.ne hx) rfl, fun e => e ▸ rfl⟩

lemma nonneg (x : TensorClass K S) : 0 ≤ x := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  exact tensorClass_le.mpr (.zero _)

/-- All restrictions to layout M. -/
def down [Finite Y] (M : Layout S Y) (x : TensorClass K S) : Set (Y → K) :=
  {u | tensorClass (Raw.of M u).obj ≤ x}

lemma le_iff_down {x y : TensorClass K S} :
    x ≤ y ↔ ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M x ⊆ down M y := by
  constructor
  · intro h _ _ M u hu
    exact le_trans (show tensorClass (Raw.of M u).obj ≤ x from hu) h
  · intro h
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact h r.lay (show r.val ∈ down r.lay (tensorClass r.obj) from le_refl (tensorClass r.obj))

lemma ext_down {x y : TensorClass K S} (h : ∀ {Y : Type} [Finite Y] (M : Layout S Y),
    down M x = down M y) : x = y :=
  le_antisymm (le_iff_down.mpr fun M => (h M).subset) (le_iff_down.mpr fun M => (h M).symm.subset)

lemma down_zero [Finite Y] (M : Layout S Y) : down M 0 = (0 : Set (Y → K)) := by
  ext u
  change tensorClass (Raw.of M u).obj ≤ 0 ↔ u = 0
  have z (x : TensorClass K S) : x ≤ 0 ↔ x = 0 := ⟨fun h => le_antisymm h (nonneg _),le_of_eq⟩
  rw [z,tensorClass_eq_zero,Raw.obj_zero]

variable [Finite S] [Nonempty S]

lemma down_reads [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) [Finite Y] (M : Layout S Y) :
    down M (tensorClass (Raw.of L (∑ j, t j)).obj) =
      ∑ j, down M (tensorClass (Raw.of L (t j)).obj) := by
  ext u
  rw [Set.mem_fintype_sum]
  simp only [down, Set.mem_ofPred_eq, tensorClass_le, Obj.res_obj, exists_prop]
  exact reads_res t h _

lemma exists_add (x y : TensorClass K S) :
    ∃ z, ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M z = down M x + down M y := by
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep (cond · x y)
  exact ⟨tensorClass (Raw.of L (∑ j, t j)).obj, fun M => by
    rw [down_reads L t h M,Fintype.sum_bool,ht,ht]; rfl⟩

scoped instance : Add (TensorClass K S) := ⟨fun x y => (exists_add x y).choose⟩

lemma down_add [Finite Y] (M : Layout S Y) (x y : TensorClass K S) :
    down M (x+y) = down M x + down M y := (exists_add x y).choose_spec _

scoped instance : AddCommMonoid (TensorClass K S) where
  add_assoc _ _ _ := ext_down fun _ => by simp [down_add, add_assoc]
  add_comm _ _ := ext_down fun _ => by simp [down_add, add_comm]
  add_zero _ := ext_down fun _ => by simp [down_add, down_zero]
  zero_add _ := ext_down fun _ => by simp [down_add, down_zero]
  nsmul := nsmulRec

scoped instance : IsOrderedAddMonoid (TensorClass K S) where
  add_le_add_left x y h z := le_iff_down.mpr fun M => by
    rw [down_add,down_add]
    exact Set.add_subset_add (le_iff_down.mp h M) Set.Subset.rfl

lemma down_sum [Finite Y] (M : Layout S Y) [Fintype J] (f : J → TensorClass K S) :
    down M (∑ j, f j) = ∑ j, down M (f j) :=
  map_sum (⟨⟨down M,down_zero M⟩,down_add M⟩ : TensorClass K S →+ _) ..

lemma direct [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj :=
  ext_down fun _ => by rw [down_sum, down_reads L t h]

private lemma distribute (x : TensorClass K S) [Fintype J] (f : J → TensorClass K S) :
    x * (∑ j, f j) = ∑ j, x * f j := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep f
  simp only [← ht, ← tensorClass_mul]
  rw [← direct L t h,← tensorClass_mul]
  change tensorClass (Raw.of (r.lay.prod L) (tmul r.val (∑ j, t j))).obj =
    ∑ j, tensorClass (Raw.of (r.lay.prod L) (tmul r.val (t j))).obj
  rw [show tmul r.val (∑ j, t j) = ∑ j, tmul r.val (t j) by funext; simp [Finset.mul_sum]]
  apply direct
  intro s i j x y hx hy e
  exact h s i j x.2 y.2 (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) e.2

lemma distrib (x y z : TensorClass K S) :
    x * (y+z) = x*y + x*z := by
  simpa using distribute x (cond · y z)

scoped instance : CommSemiring (TensorClass K S) where
  left_distrib := distrib
  right_distrib x y z := by rw [mul_comm, distrib, mul_comm z x, mul_comm z y]

end TensorClass

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
