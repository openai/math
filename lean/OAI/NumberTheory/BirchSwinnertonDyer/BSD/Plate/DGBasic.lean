module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Concrete complexes

A concrete additive / dg minimalist framework. Complexes **cohomological**,
`d` of degree +1. Underlying group totalized (graded direct sum of all degrees).
We work with abelian groups, imposing scalars compatibly on demand (class
`DG.Linear`). We do not use categories or derived categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

section Signs

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Act by `(-1)^i`. Our simplification convention commutes additive maps
inward through `tw`, and commutes `tw` inward through sums and negation. -/
def tw (i : ℤ) (x : M) : M := if Even i then x else -x

variable (i j : ℤ) (x y : M)

@[simp] theorem tw_zero_apply : tw 0 x = x := by rfl
@[simp] theorem tw_one : tw 1 x = -x := by rfl
@[simp] theorem tw_two : tw 2 x = x := by rfl
@[simp] theorem tw_zero : tw i (0 : M) = 0 := by simp [tw]

theorem tw_even {i : ℤ} (h : Even i) : tw i x = x := _root_.ite_eq_left h

theorem tw_odd {i : ℤ} (h : Odd i) : tw i x = -x := _root_.ite_eq_right (Int.not_even_iff_odd.mpr h)

theorem tw_add_apply : tw (i+j) x = tw i (tw j x) := by
  by_cases hi : Even i <;> by_cases hj : Even j <;> simp [tw, Int.even_add, hi, hj]

@[simp] theorem tw_neg_apply : tw (-i) x = tw i x := by simp [tw]

theorem tw_sub_apply : tw (i-j) x = tw i (tw j x) := by
  rw [sub_eq_add_neg, tw_add_apply, tw_neg_apply]

@[simp] theorem tw_add_one : tw (i+1) x = -tw i x := by
  rw [add_comm, tw_add_apply, tw_one]
@[simp] theorem tw_sub_one : tw (i-1) x = -tw i x := by
  rw [sub_eq_add_neg, add_comm, tw_add_apply, tw_neg_apply, tw_one]

@[simp] theorem tw_tw : tw i (tw i x) = x := by
  rw [← tw_add_apply, tw_even x ⟨_,rfl⟩]

theorem tw_self : tw (i*i) x = tw i x := by simp [tw, Int.even_mul]

theorem tw_comm : tw i (tw j x) = tw j (tw i x) := by
  rw [← tw_add_apply, add_comm, tw_add_apply]

theorem tw_involutive : Function.Involutive (tw i : M → M) := tw_tw i

theorem tw_eq_comm : tw i x = y ↔ x = tw i y :=
  ⟨by rintro rfl; simp, by rintro rfl; simp⟩

@[simp] theorem tw_inj : tw i x = tw i y ↔ x = y := by rw [tw_eq_comm, tw_tw]
@[simp] theorem tw_eq_zero : tw i x = 0 ↔ x = 0 := by rw [tw_eq_comm, tw_zero]

@[simp] theorem tw_neg : tw i (-x) = -tw i x := by unfold tw; split <;> rfl
@[simp] theorem tw_add : tw i (x+y) = tw i x + tw i y := by
  unfold tw; split; rfl; rw [neg_add]

@[simp] theorem tw_sub : tw i (x-y) = tw i x - tw i y := by
  simp [sub_eq_add_neg]

@[simp] theorem map_tw {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (i : ℤ) (x : M) : f (tw i x) = tw i (f x) := by
  unfold tw; split <;> simp

def twHom : M →+ M where
  toFun := tw i
  map_zero' := tw_zero i
  map_add' := tw_add i
@[simp] theorem twHom_apply : twHom i x = tw i x := rfl

theorem smul_tw {S : Type*} [DistribSMul S M] (s : S) (i : ℤ) (x : M) :
    s • tw i x = tw i (s • x) :=
  map_tw (DistribSMul.toAddMonoidHom M s) _ _

theorem tw_sum {I : Type*} (s : Finset I) (f : I → M) :
    tw i (∑ k ∈ s, f k) = ∑ k ∈ s, tw i (f k) :=
  map_sum (twHom i) _ _

@[simp] theorem tw_hom_apply (i : ℤ) (f : M →+ N) (x : M) : tw i f x = tw i (f x) :=
  map_tw (AddMonoidHom.eval x) _ _

end Signs

/-- An ℤ-graded abelian group with degree +1 differential.
The grading is via projections onto each degree; their images span the carrier. -/
structure DG where
  carrier : Type
  [inst : AddCommGroup carrier]
  d : carrier →+ carrier
  part : ℤ → carrier →+ carrier
  d_d (x) : d (d x) = 0
  part_d (i x) : part i (d x) = d (part (i-1) x)
  part_part (i j x) : part i (part j x) = if i = j then part i x else 0
  sum_part (x) : ∃ s : Finset ℤ, ∑ i ∈ s, part i x = x

attribute [instance] DG.inst

namespace DG

instance : CoeSort DG Type := ⟨DG.carrier⟩

attribute [simp] d_d part_d part_part

variable {A B : DG} {i j : ℤ} {x y : A}

/-- `x` has degree `i`. -/
def Deg (A : DG) (i : ℤ) (x : A) : Prop := A.part i x = x

theorem deg_iff : A.Deg i x ↔ A.part i x = x := Iff.rfl

@[simp] theorem deg_zero (A : DG) (i) : A.Deg i 0 := map_zero _

@[simp] theorem deg_part (A : DG) (i) (x) : A.Deg i (A.part i x) := by simp [Deg]

namespace Deg

theorem eq (hx : A.Deg i x) : A.part i x = x := hx

theorem eq_zero (hx : A.Deg i x) (hne : j ≠ i) : A.part j x = 0 := by
  rw [← hx.eq, part_part, _root_.ite_eq_right hne]

theorem part (hx : A.Deg i x) (j) : A.part j x = if j = i then x else 0 :=
  if h : j = i then by subst j; simp [hx.eq] else by simp [h, hx.eq_zero h]

theorem cast (hx : A.Deg i x) (h : i = j) : A.Deg j x := h ▸ hx

theorem add (hx : A.Deg i x) (hy : A.Deg i y) : A.Deg i (x+y) := by
  simp [Deg, hx.eq, hy.eq]

theorem neg (hx : A.Deg i x) : A.Deg i (-x) := by
  simp [Deg, hx.eq]

theorem sub (hx : A.Deg i x) (hy : A.Deg i y) : A.Deg i (x-y) := by
  simp [Deg, hx.eq, hy.eq]

theorem tw (hx : A.Deg i x) (j) : A.Deg i (tw j x) := by simp [Deg, hx.eq]

theorem d (hx : A.Deg i x) : A.Deg (i+1) (A.d x) := by
  simp [Deg, hx.eq]

end Deg

@[simp] theorem deg_neg : A.Deg i (-x) ↔ A.Deg i x := by simp [Deg]

@[simp] theorem deg_tw : A.Deg i (tw j x) ↔ A.Deg i x := by simp [Deg]

theorem deg_sum {I : Type*} {s : Finset I} {f : I → A} (h : ∀ k ∈ s, A.Deg i (f k)) :
    A.Deg i (∑ k ∈ s, f k) :=
  Finset.sum_induction f (A.Deg i) (fun _ _ => Deg.add) (deg_zero ..) h

/-- Reduce a property to homogeneous elements. -/
@[elab_as_elim]
theorem induction {motive : A → Prop} (x : A)
    (deg : ∀ i x, A.Deg i x → motive x)
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  obtain ⟨s, hs⟩ := A.sum_part x
  rw [← hs]
  exact Finset.sum_induction _ motive add (deg 0 _ (deg_zero ..)) fun i _ => deg _ _ (deg_part ..)

/-- More precise: reduce to the components of the given element. -/
theorem of_parts (P : A → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (deg : ∀ i, P (A.part i x)) :
    P x := by
  obtain ⟨s, hs⟩ := A.sum_part x
  rw [← hs]
  exact Finset.sum_induction _ P add zero fun i _ => deg i

theorem part_ext (h : ∀ i, A.part i x = A.part i y) : x = y := by
  apply sub_eq_zero.mp
  refine of_parts (fun t => t = 0) rfl (by rintro _ _ rfl rfl; simp) ?_
  intro i
  rw [map_sub, h, sub_self]

theorem sum_part_iff (s : Finset ℤ) :
    ∑ i ∈ s, A.part i x = x ↔ ∀ i ∉ s, A.part i x = 0 := by
  constructor
  · intro h i hi
    rw [← h]
    simp [map_sum, hi]
  · intro h
    apply part_ext
    intro i
    by_cases hi : i ∈ s
    · simp [map_sum, hi]
    · simp [map_sum, h i hi]

theorem finite_part (A : DG) (x : A) : (Function.support (fun i => A.part i x)).Finite := by
  obtain ⟨s, hs⟩ := A.sum_part x
  rw [sum_part_iff] at hs
  exact s.finite_toSet.subset fun i hi => by
    by_contra h
    exact hi (hs i h)

/-- Finite support of an element. -/
def supp (A : DG) (x : A) : Finset ℤ := (A.finite_part x).toFinset

@[simp] theorem mem_supp : i ∈ A.supp x ↔ A.part i x ≠ 0 := by simp [supp]

theorem part_not_mem {s : Finset ℤ} (h : A.supp x ⊆ s) (hi : i ∉ s) :
    A.part i x = 0 := by
  by_contra hn
  exact hi (h (mem_supp.mpr hn))

theorem sum_part_of_superset {s : Finset ℤ} (h : A.supp x ⊆ s) :
    ∑ i ∈ s, A.part i x = x :=
  (sum_part_iff s).mpr fun _ => part_not_mem h

theorem sum_supp (A : DG) (x : A) : ∑ i ∈ A.supp x, A.part i x = x :=
  sum_part_of_superset Finset.Subset.rfl

/-- Degree slice (not a subcomplex in general!). -/
def slice (A : DG) (i : ℤ) : AddSubgroup A where
  carrier := { x | A.Deg i x }
  zero_mem' := deg_zero ..
  add_mem' := Deg.add
  neg_mem' := Deg.neg

@[simp] theorem mem_slice : x ∈ A.slice i ↔ A.Deg i x := Iff.rfl

def sliceProj (A : DG) (i : ℤ) : A →+ A.slice i := (A.part i).codRestrict _ (deg_part A i)

@[simp] theorem coe_sliceProj (A : DG) (i) (x : A) : (A.sliceProj i x : A) = A.part i x := rfl

section Lift

variable {M : Type*} [AddCommMonoid M]

variable (f : ∀ i, A.slice i →+ M)

private theorem sum_sliceProj_eq {s : Finset ℤ} (h : A.supp x ⊆ s) :
    ∑ i ∈ A.supp x, f i (A.sliceProj i x) = ∑ i ∈ s, f i (A.sliceProj i x) := by
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [show A.sliceProj i x = 0 from Subtype.ext (part_not_mem Finset.Subset.rfl hi), map_zero]

/-- Additive map out of the complex by degree. -/
def liftSlice : A →+ M where
  toFun x := ∑ i ∈ A.supp x, f i (A.sliceProj i x)
  map_zero' := by simp
  map_add' x y := by
    let s := A.supp (x+y) ∪ (A.supp x ∪ A.supp y)
    have h : A.supp (x+y) ⊆ s := Finset.subset_union_left
    rw [sum_sliceProj_eq f h,
      sum_sliceProj_eq f (show A.supp x ⊆ s from Finset.Subset.trans
        Finset.subset_union_left Finset.subset_union_right),
      sum_sliceProj_eq f (show A.supp y ⊆ s from Finset.Subset.trans
        Finset.subset_union_right Finset.subset_union_right)]
    simp [Finset.sum_add_distrib]

theorem Deg.liftSlice (hx : A.Deg i x) : liftSlice f x = f i ⟨x,hx⟩ := by
  have h : A.supp x ⊆ {i} := fun j hj =>
    Finset.mem_singleton.mpr (by_contra fun hn => mem_supp.mp hj (hx.eq_zero hn))
  refine (sum_sliceProj_eq f h).trans ?_
  rw [Finset.sum_singleton, show A.sliceProj i x = ⟨x,hx⟩ from Subtype.ext hx.eq]

@[simp] theorem liftSlice_coe (x : A.slice i) : liftSlice f (x : A) = f i x :=
  Deg.liftSlice f (mem_slice.mp x.property)

end Lift

section Parity

/-- Parity involution. -/
def odd (A : DG) : A →+ A := liftSlice (fun i => (twHom i).comp (A.slice i).subtype)

theorem Deg.odd (hx : A.Deg i x) : A.odd x = Plate.tw i x := by
  unfold DG.odd
  rw [hx.liftSlice]
  rfl

@[simp] theorem odd_part (A : DG) (i) (x) : A.odd (A.part i x) = tw i (A.part i x) :=
  (A.deg_part i x).odd

@[simp] theorem part_odd (A : DG) (i) (x) : A.part i (A.odd x) = tw i (A.part i x) := by
  induction x using DG.induction with
  | deg j x hx =>
    rw [hx.odd, map_tw, hx.part i]
    by_cases h : i = j <;> simp [h]
  | add x y hx hy => simp [hx, hy]

@[simp] theorem odd_odd (A : DG) (x) : A.odd (A.odd x) = x := by
  apply part_ext; simp

@[simp] theorem odd_d (A : DG) (x) : A.odd (A.d x) = -A.d (A.odd x) := by
  apply part_ext; simp

theorem d_odd (A : DG) (x) : A.d (A.odd x) = -A.odd (A.d x) := by simp

@[simp] theorem deg_odd : A.Deg i (A.odd x) ↔ A.Deg i x := by
  have imp {x : A} (h : A.Deg i x) : A.Deg i (A.odd x) := by rw [h.odd]; exact h.tw i
  exact ⟨fun h => by simpa using imp h, imp⟩

/-- Repeat parity `i` times. -/
def par (A : DG) (i : ℤ) : A →+ A :=
  if Even i then .id _ else A.odd

@[simp] theorem par_zero (A : DG) (x) : A.par 0 x = x := rfl
@[simp] theorem par_one (A : DG) (x) : A.par 1 x = A.odd x := rfl

theorem Deg.par (hx : A.Deg i x) (j) : A.par j x = Plate.tw (j*i) x := by
  by_cases h : Even j <;> simp [DG.par, Plate.tw, Int.even_mul, h, hx.odd]

@[simp] theorem par_part (A : DG) (i j) (x) : A.par i (A.part j x) = tw (i*j) (A.part j x) :=
  (deg_part ..).par i

@[simp] theorem part_par (A : DG) (i j) (x) : A.part j (A.par i x) = tw (i*j) (A.part j x) := by
  by_cases h : Even i <;> simp [par, tw, Int.even_mul, h]

@[simp] theorem par_par (A : DG) (i) (x) : A.par i (A.par i x) = x := by
  apply part_ext; simp

theorem par_add (A : DG) (i j) (x) : A.par (i+j) x = A.par i (A.par j x) := by
  apply part_ext; simp [add_mul, tw_add_apply]

@[simp] theorem par_neg (A : DG) (i) (x) : A.par (-i) x = A.par i x := by simp [par]

theorem par_comm (A : DG) (i j) (x) : A.par i (A.par j x) = A.par j (A.par i x) := by
  rw [← par_add, add_comm, par_add]

theorem odd_par (A : DG) (i) (x) : A.odd (A.par i x) = A.par i (A.odd x) :=
  par_comm A 1 i x

@[simp] theorem par_d (A : DG) (i) (x) : A.par i (A.d x) = tw i (A.d (A.par i x)) := by
  by_cases h : Even i <;> simp [par, tw, h]

theorem d_par (A : DG) (i) (x) : A.d (A.par i x) = tw i (A.par i (A.d x)) := by simp

@[simp] theorem deg_par : A.Deg i (A.par j x) ↔ A.Deg i x := by
  by_cases h : Even j <;> simp [par, h]

end Parity

section Degree

/-- A homogeneous function shifting degree by `i`. -/
def OfDeg (A B : DG) (i : ℤ) (f : A → B) : Prop :=
  ∀ ⦃j x⦄, A.Deg j x → B.Deg (j+i) (f x)

/-- Degree-preserving. -/
def Graded (A B : DG) (f : A → B) : Prop :=
  ∀ ⦃j x⦄, A.Deg j x → B.Deg j (f x)

theorem ofDeg_zero {f : A → B} : OfDeg A B 0 f ↔ Graded A B f := by
  simp [OfDeg, Graded]

variable {F : Type*} [FunLike F A B]

section

variable {f : F} [AddMonoidHomClass F A B]

theorem OfDeg.part (h : OfDeg A B i f) (j x) :
    B.part j (f x) = f (A.part (j-i) x) := by
  induction x using DG.induction with
  | deg k x hx => rw [(h hx).part, hx.part]; simp [sub_eq_iff_eq_add, apply_ite f]
  | add x y hx hy => simp [hx, hy]

theorem OfDeg.par (h : OfDeg A B i f) (j x) :
    B.par j (f x) = tw (j*i) (f (A.par j x)) := by
  induction x using DG.induction with
  | deg k x hx => rw [(h hx).par, hx.par, map_tw, mul_add, tw_add_apply, tw_comm]
  | add x y hx hy => simp [hx, hy]

theorem OfDeg.odd (h : OfDeg A B i f) (x) :
    B.odd (f x) = tw i (f (A.odd x)) := by simpa using h.par 1 x

theorem Graded.part (h : Graded A B f) (j x) :
    B.part j (f x) = f (A.part j x) := by simpa using (ofDeg_zero.mpr h).part j x

theorem Graded.par (h : Graded A B f) (j x) :
    B.par j (f x) = f (A.par j x) := by simpa using (ofDeg_zero.mpr h).par j x

theorem Graded.odd (h : Graded A B f) (x) :
    B.odd (f x) = f (A.odd x) := h.par 1 x

end

theorem OfDeg.of_part {f : A → B} (h : ∀ j x, B.part j (f x) = f (A.part (j-i) x)) :
    OfDeg A B i f := by intro j x hx; simp [Deg, h, hx.eq]

theorem Graded.of_part {f : A → B} (h : ∀ j x, B.part j (f x) = f (A.part j x)) :
    Graded A B f := by intro j x hx; simp [Deg, h, hx.eq]

end Degree

section Bounds

def Vanishes (A : DG) (i : ℤ) : Prop := ∀ ⦃x⦄, A.Deg i x → x = 0

def GE (A : DG) (i : ℤ) : Prop := ∀ ⦃j⦄, j < i → A.Vanishes j
def LE (A : DG) (i : ℤ) : Prop := ∀ ⦃j⦄, i < j → A.Vanishes j

def BddBelow (A : DG) : Prop := ∃ i, A.GE i
def BddAbove (A : DG) : Prop := ∃ i, A.LE i

def Single (A : DG) (i : ℤ) : Prop := ∀ x, A.Deg i x

theorem Vanishes.part (h : A.Vanishes i) (x : A) : A.part i x = 0 :=
  h (deg_part ..)

theorem vanishes_iff : A.Vanishes i ↔ ∀ x, A.part i x = 0 :=
  ⟨Vanishes.part, fun h _ hx => hx.eq.symm.trans (h _)⟩

theorem GE.mono (h : A.GE i) (e : j ≤ i) : A.GE j := fun _ hx => h (hx.trans_le e)
theorem LE.mono (h : A.LE i) (e : i ≤ j) : A.LE j := fun _ hx => h (e.trans_lt hx)

theorem GE.bdd (h : A.GE i) : A.BddBelow := ⟨_,h⟩
theorem LE.bdd (h : A.LE i) : A.BddAbove := ⟨_,h⟩

theorem Single.vanishes (h : A.Single i) (hne : j ≠ i) : A.Vanishes j :=
  vanishes_iff.mpr fun x => (h x).eq_zero hne

theorem Single.ge (h : A.Single i) : A.GE i := fun _ hj => h.vanishes hj.ne
theorem Single.le (h : A.Single i) : A.LE i := fun _ hj => h.vanishes hj.ne'

theorem Single.d (h : A.Single i) (x : A) : A.d x = 0 :=
  h.le (show i < i+1 by omega) (h x).d

theorem single_iff : A.Single i ↔ A.GE i ∧ A.LE i := by
  refine ⟨fun h => ⟨h.ge,h.le⟩, fun h x => ?_⟩
  induction x using DG.induction with
  | deg j x hx =>
    rcases lt_trichotomy i j with lt | rfl | lt
    · rw [h.2 lt hx]; simp
    · exact hx
    · rw [h.1 lt hx]; simp
  | add x y hx hy => exact hx.add hy

end Bounds

section Cycles

def Cycle (A : DG) (x : A) : Prop := A.d x = 0

def Boundary (A : DG) (x : A) : Prop := ∃ y, A.d y = x

theorem Cycle.eq (hx : A.Cycle x) : A.d x = 0 := hx

theorem cycle_iff : A.Cycle x ↔ A.d x = 0 := Iff.rfl

@[simp] theorem cycle_zero (A : DG) : A.Cycle 0 := map_zero _
@[simp] theorem cycle_d (A : DG) (x) : A.Cycle (A.d x) := A.d_d x

theorem Cycle.add (hx : A.Cycle x) (hy : A.Cycle y) : A.Cycle (x+y) := by
  simp [Cycle, hx.eq, hy.eq]

theorem Cycle.neg (hx : A.Cycle x) : A.Cycle (-x) := by simp [Cycle, hx.eq]

theorem Cycle.sub (hx : A.Cycle x) (hy : A.Cycle y) : A.Cycle (x-y) := by
  simp [Cycle, hx.eq, hy.eq]

theorem d_part (A : DG) (i x) : A.d (A.part i x) = A.part (i+1) (A.d x) := by simp

theorem Cycle.part (hx : A.Cycle x) (i) : A.Cycle (A.part i x) := by
  rw [Cycle, d_part, hx.eq, map_zero]

theorem Cycle.odd (hx : A.Cycle x) : A.Cycle (A.odd x) := by
  rw [Cycle, d_odd, hx.eq, map_zero, neg_zero]

theorem Cycle.par (hx : A.Cycle x) (i) : A.Cycle (A.par i x) := by
  rw [Cycle, d_par, hx.eq, map_zero, tw_zero]

theorem Cycle.tw (hx : A.Cycle x) (i) : A.Cycle (tw i x) := by simp [Cycle, hx.eq]

@[simp] theorem cycle_neg : A.Cycle (-x) ↔ A.Cycle x := by simp [Cycle]
@[simp] theorem cycle_tw : A.Cycle (tw i x) ↔ A.Cycle x := by simp [Cycle]

theorem cycle_sum {I : Type*} {s : Finset I} {f : I → A} (h : ∀ k ∈ s, A.Cycle (f k)) :
    A.Cycle (∑ k ∈ s, f k) :=
  Finset.sum_induction f A.Cycle (fun _ _ => Cycle.add) (cycle_zero _) h

theorem Boundary.cycle : A.Boundary x → A.Cycle x := by rintro ⟨_,rfl⟩; simp

@[simp] theorem boundary_zero (A : DG) : A.Boundary 0 := ⟨0,map_zero _⟩
@[simp] theorem boundary_d (A : DG) (x) : A.Boundary (A.d x) := ⟨x,rfl⟩

theorem Boundary.add : A.Boundary x → A.Boundary y → A.Boundary (x+y) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨_,map_add _ x y⟩

theorem Boundary.neg : A.Boundary x → A.Boundary (-x) := by
  rintro ⟨x,rfl⟩
  exact ⟨_, map_neg _ x⟩

theorem Boundary.sub : A.Boundary x → A.Boundary y → A.Boundary (x-y) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨_,map_sub _ x y⟩

theorem Boundary.part (hx : A.Boundary x) (i) : A.Boundary (A.part i x) := by
  rcases hx with ⟨_,rfl⟩; simp

theorem Boundary.tw (hx : A.Boundary x) (i) : A.Boundary (Plate.tw i x) := by
  rcases hx with ⟨x,rfl⟩; exact ⟨_,map_tw _ i x⟩

@[simp] theorem boundary_neg : A.Boundary (-x) ↔ A.Boundary x :=
  ⟨fun h => by simpa using h.neg, Boundary.neg⟩
@[simp] theorem boundary_tw : A.Boundary (tw i x) ↔ A.Boundary x :=
  ⟨fun h => by simpa using h.tw i, fun h => h.tw i⟩

theorem Boundary.odd (hx : A.Boundary x) : A.Boundary (A.odd x) := by
  rcases hx with ⟨_,rfl⟩; simp
theorem Boundary.par (hx : A.Boundary x) (i) : A.Boundary (A.par i x) := by
  rcases hx with ⟨_,rfl⟩; simp

theorem Boundary.lift_deg (hx : A.Boundary x) (dx : A.Deg i x) :
    ∃ y, A.Deg (i-1) y ∧ A.d y = x := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,deg_part ..,(A.part_d i y).symm.trans dx.eq⟩

theorem boundary_sum {I : Type*} {s : Finset I} {f : I → A} (h : ∀ k ∈ s, A.Boundary (f k)) :
    A.Boundary (∑ k ∈ s, f k) :=
  Finset.sum_induction f A.Boundary (fun _ _ => Boundary.add) (boundary_zero _) h

def Acyclic (A : DG) : Prop := ∀ ⦃x⦄, A.Cycle x → A.Boundary x

end Cycles

section Scalar

class Linear (A : DG) (R : Type) [CommRing R] [Module R A] : Prop where
  d_smul (r : R) (x : A) : A.d (r • x) = r • A.d x
  part_smul (i : ℤ) (r : R) (x : A) : A.part i (r • x) = r • A.part i x

instance (A : DG) : A.Linear ℤ := ⟨fun _ _ => map_zsmul .., fun _ _ _ => map_zsmul ..⟩

variable {R : Type} [CommRing R]

section

variable (A) [Module R A] [A.Linear R]

@[simp] theorem d_smul (r : R) (x : A) : A.d (r • x) = r • A.d x := Linear.d_smul ..
@[simp] theorem part_smul (i) (r : R) (x : A) :
    A.part i (r • x) = r • A.part i x := Linear.part_smul ..

@[simp] theorem odd_smul (r : R) (x : A) : A.odd (r • x) = r • A.odd x := by
  apply part_ext; simp [smul_tw]

@[simp] theorem par_smul (i) (r : R) (x : A) : A.par i (r • x) = r • A.par i x := by
  apply part_ext; simp [smul_tw]

variable {A}

theorem Deg.smul (hx : A.Deg i x) (r : R) : A.Deg i (r • x) := by simp [Deg, hx.eq]

theorem Cycle.smul (hx : A.Cycle x) (r : R) : A.Cycle (r • x) := by simp [Cycle, hx.eq]

theorem Boundary.smul (hx : A.Boundary x) (r : R) : A.Boundary (r • x) := by
  rcases hx with ⟨x,rfl⟩
  exact ⟨_, d_smul A r x⟩

@[instance_reducible]
def sliceSubmodule (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] (i : ℤ) :
    Submodule R A :=
  { A.slice i with smul_mem' := fun r _ hx => Deg.smul hx r }

instance : Module R (A.slice i) :=
  (inferInstance : Module R (A.sliceSubmodule R i))

@[simp] theorem slice_coe_smul (r : R) (x : A.slice i) :
    ((r • x : A.slice i) : A) = r • (x : A) := rfl

def sliceProjLinear (A : DG) (R : Type) [CommRing R] [Module R A] [A.Linear R] (i : ℤ) :
    A →ₗ[R] A.slice i where
  __ := A.sliceProj i
  map_smul' r x := Subtype.ext (A.part_smul i r x)

@[simp] theorem sliceProjLinear_apply (x : A) : A.sliceProjLinear R i x = A.sliceProj i x := rfl

end

theorem Linear.of_deg [Module R A]
    (hd : ∀ (r : R) x, A.d (r • x) = r • A.d x)
    (hs : ∀ (r : R) i x, A.Deg i x → A.Deg i (r • x)) :
    A.Linear R :=
  ⟨hd, fun i r x =>
    Graded.part (f := DistribSMul.toAddMonoidHom A r) (hs r) i x⟩

theorem Linear.compHom {S : Type} [CommRing S] [Module R A] [A.Linear R] (f : S →+* R) :
    @Linear A S _ (Module.compHom A f) :=
  letI := Module.compHom A f
  ⟨fun s x => A.d_smul (f s) x, fun i s x => A.part_smul i (f s) x⟩

/-- Adjust the ℤ-action to achieve definitional diamonds; carrier unchanged. -/
@[instance_reducible]
def rez (A : DG) (s : ℤ → A → A) (h : ∀ n x, s n x = n • x) : DG :=
  { A with
    inst :=
      { A.inst with
        zsmul := s
        zsmul_zero' x := (h _ _).trans (zero_zsmul _)
        zsmul_succ' n x := by
          change s _ _ = s _ _ + x
          rw [h,h]
          exact A.inst.zsmul_succ' n x
        zsmul_neg' n x := by
          change s _ _ = -s _ _
          rw [h,h]
          exact A.inst.zsmul_neg' n x } }

theorem rez_eq (A : DG) (s : ℤ → A → A) (h : ∀ n x, s n x = n • x) :
    A.rez s h = A := by
  obtain rfl : s = fun n x => n • x := funext fun n => funext (h n)
  rfl

end Scalar

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
