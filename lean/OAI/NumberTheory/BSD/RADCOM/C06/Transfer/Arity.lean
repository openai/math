module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.FPerm
public import Mathlib.Algebra.Group.Finsupp

/-!
# Multi-arities

Given a splitting of axes into columns (a `Grid`), an arity is a choice
of how many initial axes to take on each column, finitely many in total.
Prepending an arity induces a shift on the other axes. Adding two
arities gives a concatenation with canonical swap, a finitely supported
permutation on the combined axes. We prove swap coherence.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Finset

abbrev Grid := ℕ ≃ ℕ × ℕ

/-- Axes at level zero. -/
def Grid.base (g : Grid) : Set ℕ := {i | (g i).2 = 0}

def Arity (_g : Grid) := ℕ →₀ ℕ

namespace Arity

variable {g : Grid}

instance : AddCommMonoid (Arity g) := inferInstanceAs (AddCommMonoid (ℕ →₀ ℕ))

def counts (a : Arity g) : ℕ →₀ ℕ := a

@[ext] theorem ext {a b : Arity g} (h : ∀ n, a.counts n = b.counts n) : a = b :=
  Finsupp.ext h

@[simp] theorem counts_zero : (0 : Arity g).counts = 0 := rfl

@[simp] theorem counts_add (a b : Arity g) : (a + b).counts = a.counts + b.counts := rfl

def axes (a : Arity g) : Finset ℕ :=
  a.counts.support.biUnion fun n =>
    (range (a.counts n)).image fun k => g.symm (n,k)

theorem mem_axes {a : Arity g} {i} : i ∈ a.axes ↔ (g i).2 < a.counts (g i).1 := by
  simp only [axes, mem_biUnion, Finsupp.mem_support_iff, mem_image, mem_range]
  constructor
  · rintro ⟨n,-,k,hk,rfl⟩
    rwa [Equiv.apply_symm_apply]
  · intro h
    exact ⟨_,(Nat.zero_le _ |>.trans_lt h).ne',_,h,g.symm_apply_apply i⟩

@[simp] theorem axes_zero : (0 : Arity g).axes = ∅ := by
  ext; simp [mem_axes]

def up (a : Arity g) : ℕ ↪ ℕ where
  toFun i := g.symm ((g i).1, a.counts (g i).1 + (g i).2)
  inj' i j h := by
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨h,h'⟩ := h
    rw [h] at h'
    exact g.injective (Prod.ext h (Nat.add_left_cancel h'))

variable (a b c : Arity g)

theorem grid_up (i : ℕ) : g (a.up i) = ((g i).1, a.counts (g i).1 + (g i).2) :=
  g.apply_symm_apply _

@[simp] theorem up_zero : (0 : Arity g).up = .refl _ := by
  ext i
  apply g.injective
  simp [grid_up]

theorem up_add (i) : (a + b).up i = a.up (b.up i) := by
  apply g.injective
  simp [grid_up, add_assoc]

theorem up_add_eq : (a + b).up = b.up.trans a.up :=
  Function.Embedding.ext fun _ => up_add ..

@[simp] theorem up_notMem (i) : a.up i ∉ a.axes := by
  simp [mem_axes, grid_up]

theorem mem_range_up {i} : i ∈ Set.range a.up ↔ i ∉ a.axes := by
  constructor
  · rintro ⟨j,rfl⟩; exact up_notMem _ _
  rw [mem_axes, not_lt]
  intro h
  refine ⟨g.symm ((g i).1, (g i).2 - a.counts (g i).1), g.injective ?_⟩
  simp [grid_up, Nat.add_sub_of_le h]

@[simp] theorem up_mem_add_axes (i) : a.up i ∈ (a+b).axes ↔ i ∈ b.axes := by
  simp [mem_axes, grid_up]

theorem axes_sub : a.axes ⊆ (a+b).axes := by
  intro i hi
  rw [mem_axes] at hi ⊢
  exact hi.trans_le (Nat.le_add_right _ _)

theorem disjoint (s : Finset ℕ) : Disjoint a.axes (s.image a.up) :=
  disjoint_right.mpr fun _ hi => by
    obtain ⟨_,_,rfl⟩ := mem_image.mp hi
    exact up_notMem _ _

theorem axes_add : (a+b).axes = a.axes ∪ b.axes.image a.up := by
  ext i
  rw [mem_union]
  by_cases h : i ∈ a.axes
  · exact iff_of_true (axes_sub _ _ h) (.inl h)
  obtain ⟨j,rfl⟩ := (mem_range_up a).mpr h
  rw [up_mem_add_axes, or_iff_right h]
  simp [mem_image]

theorem axes_image_sub : b.axes.image a.up ⊆ (a+b).axes := by
  rw [axes_add]
  exact subset_union_right

theorem axes_cases {P : ℕ → Prop}
    (left : ∀ i ∈ a.axes, P i) (right : ∀ i ∈ b.axes, P (a.up i)) :
    ∀ i ∈ (a+b).axes, P i := by
  rw [axes_add]
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact left i h
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp h; exact right j hj

/-! ## Braid -/

private def swapFn (i : ℕ) :=
  if i ∈ a.axes then b.up i
  else if i ∈ (a+b).axes then Function.invFun a.up i
  else i

private theorem swapFn_left {i} (hi : i ∈ a.axes) : swapFn a b i = b.up i := ite_eq_left hi

private theorem swapFn_right {i} (hi : i ∈ b.axes) : swapFn a b (a.up i) = i := by
  simp [swapFn,hi,Function.leftInverse_invFun a.up.injective i]

private theorem swapFn_off {i} (hi : i ∉ (a+b).axes) : swapFn a b i = i := by
  have h : i ∉ a.axes := fun h => hi (a.axes_sub b h)
  simp [swapFn,h,hi]

private theorem swapFn_inv : Function.LeftInverse (swapFn b a) (swapFn a b) := by
  have core : ∀ i ∈ (a+b).axes, swapFn b a (swapFn a b i) = i :=
    a.axes_cases b (fun i hi => by rw [swapFn_left a b hi, swapFn_right b a hi])
      (fun i hi => by rw [swapFn_right a b hi, swapFn_left b a hi])
  intro i
  by_cases hi : i ∈ (a+b).axes
  · exact core i hi
  · rw [swapFn_off a b hi, swapFn_off b a (by rwa [add_comm])]

/-- The permutation swapping two consecutive arities. -/
@[no_expose] def braid : FPerm :=
  ⟨⟨swapFn a b,swapFn b a,swapFn_inv a b,swapFn_inv b a⟩,(a+b).axes,fun _ => swapFn_off a b⟩

theorem braid_left {i} (hi : i ∈ a.axes) : a.braid b i = b.up i := swapFn_left a b hi

theorem braid_right {i} (hi : i ∈ b.axes) : a.braid b (a.up i) = i := swapFn_right a b hi

theorem braid_on : (a.braid b).On (a+b).axes := fun _ => swapFn_off a b

theorem braid_inv : (a.braid b)⁻¹ = b.braid a := by exact FPerm.ext fun _ => rfl

theorem braid_braid : b.braid a * a.braid b = 1 := by rw [← braid_inv a b, inv_mul_cancel]

theorem braid_intertwine_left {σ : FPerm} (h : σ.On a.axes) :
    a.braid b * σ = σ.push b.up * a.braid b :=
  h.intertwine (fun _ => braid_left a b)

theorem braid_intertwine_right {σ : FPerm} (h : σ.On b.axes) :
    a.braid b * σ.push a.up = σ * a.braid b := by
  apply mul_right_cancel (b := b.braid a)
  rw [mul_assoc, ← braid_intertwine_left b a h,
    ← mul_assoc, braid_braid, one_mul, mul_assoc, braid_braid, mul_one]

theorem push_on {σ : FPerm} (h : σ.On b.axes) :
    (σ.push a.up).On (a+b).axes :=
  (h.push a.up).mono (a.axes_image_sub b)

theorem push_off (σ : FPerm) {i} (hi : i ∈ a.axes) : σ.push a.up i = i :=
  σ.push_miss a.up (fun h => (a.mem_range_up.mp h) hi)

theorem braid_add : a.braid (b+c) = (a.braid c).push b.up * a.braid b := by
  have on : ((a.braid c).push b.up * a.braid b).On (a+(b+c)).axes := by
    apply FPerm.On.mul
    · rw [add_left_comm]
      exact push_on _ _ (braid_on _ _)
    · rw [← add_assoc]
      exact (a.braid_on b).mono (axes_sub _ _)
  apply (a.braid_on (b+c)).ext on
  refine a.axes_cases (b+c) ?_ ?_
  · intro i hi
    rw [braid_left a _ hi, up_add, FPerm.mul_apply, braid_left a _ hi,
      FPerm.push_apply, braid_left a _ hi]
  refine b.axes_cases c ?_ ?_
  · intro i hi
    rw [braid_right a (b+c) (b.axes_sub c hi), FPerm.mul_apply, braid_right a b hi, b.push_off _ hi]
  · intro i hi
    rw [braid_right a (b+c) ((up_mem_add_axes ..).mpr hi), FPerm.mul_apply,
      ← up_add, (a.braid_on b) (up_notMem _ _), add_comm a b, up_add,
      FPerm.push_apply, braid_right a c hi]

theorem add_braid : (a+b).braid c = a.braid c * (b.braid c).push a.up := by
  apply mul_right_cancel (b := c.braid (a+b))
  rw [braid_braid, c.braid_add, ← mul_assoc, mul_assoc (a.braid c),
    ← FPerm.push_mul, braid_braid, FPerm.push_one, mul_one, braid_braid]

theorem braid_eq_one
    (ha : ∀ i ∈ b.axes, a.up i = i) (hb : ∀ i ∈ a.axes, b.up i = i) :
    a.braid b = 1 :=
  (a.braid_on b).ext (FPerm.on_one _) (a.axes_cases b
    (fun i hi => (braid_left a b hi).trans (hb i hi))
    (fun i hi => (braid_right a b hi).trans (ha i hi).symm))

@[simp] theorem braid_zero : a.braid 0 = 1 := by apply braid_eq_one <;> simp
@[simp] theorem zero_braid : (0 : Arity g).braid a = 1 := by apply braid_eq_one <;> simp

end Arity

namespace Grid

variable (g : Grid)

/-- Arity having the level-zero part of `s` as its axes. -/
def floorArity (s : Finset ℕ) : Arity g := by
  refine ⟨(s.image (fun i => (g i).1)).filter (fun n => g.symm (n,0) ∈ s),
    fun n => if g.symm (n,0) ∈ s then 1 else 0, ?_⟩
  intro n
  by_cases h : g.symm (n,0) ∈ s
  · rw [ite_eq_left h]
    exact iff_of_true (mem_filter.mpr ⟨mem_image.mpr ⟨_,h,by simp⟩,h⟩) Nat.one_ne_zero
  simp [h]

theorem counts_floorArity (s : Finset ℕ) (n) :
    (g.floorArity s).counts n = if g.symm (n,0) ∈ s then 1 else 0 := rfl

@[simp] theorem floorArity_empty : g.floorArity ∅ = 0 :=
  Arity.ext fun n => by simp [counts_floorArity]

variable {g} {s t : Finset ℕ}

theorem floorArity_union (d : Disjoint s t) :
    g.floorArity (s ∪ t) = g.floorArity s + g.floorArity t := by
  refine Arity.ext fun n => ?_
  simp only [counts_floorArity, mem_union, Arity.counts_add, Finsupp.add_apply]
  by_cases h : g.symm (n,0) ∈ s
  · simp [h, disjoint_left.mp d h]
  · simp [h]

theorem floorArity_axes (hs : ↑s ⊆ g.base) : (g.floorArity s).axes = s := by
  ext i
  rw [Arity.mem_axes, counts_floorArity]
  constructor
  · split
    · next hm =>
      intro h
      rw [← (show (g i).2 = 0 by omega)] at hm
      simpa using hm
    · simp
  · intro hi
    have h : (g i).2 = 0 := hs hi
    rw [← h]
    simp [hi]
    omega

theorem floorArity_up (ht : ↑t ⊆ g.base) (d : Disjoint s t) :
    Set.EqOn (g.floorArity s).up id t := by
  intro i hi
  have h : g.symm ((g i).1,0) = i := by rw [← (show (g i).2 = 0 from ht hi)]; simp
  apply g.injective
  simp [Arity.grid_up, counts_floorArity,h,disjoint_right.mp d hi]

theorem floorArity_braid (hs : ↑s ⊆ g.base) (ht : ↑t ⊆ g.base) (d : Disjoint s t) :
    (g.floorArity s).braid (g.floorArity t) = 1 := by
  apply Arity.braid_eq_one
  · rw [floorArity_axes ht]
    exact fun _ hi => floorArity_up ht d hi
  · rw [floorArity_axes hs]
    exact fun _ hi => floorArity_up hs d.symm hi

end Grid
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
