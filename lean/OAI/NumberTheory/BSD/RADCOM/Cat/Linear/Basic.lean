module
public import Mathlib.Algebra.Algebra.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom

/-!
# Center and linear action basics

`C.scalar K` is the ring hom to the center given by `[C.Linear K]`.
`X.sca a` is the corresponding arrow on X, `a • f` the action
on any arrow (or bundled Hom). Simp writes projected scalars as
`X.sca a`, unspecialized actions as `a • f`.

`Linear.ofScalar` makes a linear structure from the hom. More
generally the commutative ring `C.Center` itself is available,
with `z.app X` the arrow of a center element on an object.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {X Y : C.Ob} {f g : C.Arr}

namespace Center

@[ext] theorem ext {z w : C.Center} (h : ∀ X, z.app X = w.app X) : z = w := by
  cases z; cases w; cases funext h; rfl

@[simp] theorem src_app (z : C.Center) (X) : (z.app X).src = X := (z.on X).src
@[simp] theorem tgt_app (z : C.Center) (X) : (z.app X).tgt = X := (z.on X).tgt

theorem natural_on (z : C.Center) (h : f :ₒ X ⟶ Y) :
    f ⊚ z.app X = z.app Y ⊚ f := h.src ▸ h.tgt ▸ z.natural f

theorem app_mem (z : C.Center) {U : C.Cut} (hu : U ≤ X.full) {x : C.El}
    (hx : x ∈ U) : z.app X x ∈ U :=
  Arr.map_le_iff.mp (z.stable X U hu) _ hx

instance : Zero C.Center := ⟨{
  app X := X.zero X
  on X := ⟨rfl, rfl⟩
  natural f := by simp
  stable X U _ := Arr.map_le_iff.mpr fun _ _ => U.zero_mem }⟩

instance : One C.Center := ⟨{
  app X := X.id
  on X := ⟨rfl, rfl⟩
  natural f := by simp
  stable X U _ := Arr.map_le_iff.mpr fun _ hx => X.id_mem_of_mem hx }⟩

instance : Add C.Center := ⟨fun z w => {
  app X := z.app X + w.app X
  on X := by simp
  natural f := by
    rw [Arr.comp_add, Arr.add_comp, z.natural, w.natural] <;> simp
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => by
    rw [Arr.add_apply (by simp)]
    exact U.add_mem (z.app_mem hu hx) (w.app_mem hu hx) }⟩

instance : Neg C.Center := ⟨fun z => {
  app X := - z.app X
  on X := by simp
  natural f := by rw [Arr.comp_neg, Arr.neg_comp, z.natural]
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => U.neg_mem (z.app_mem hu hx) }⟩

instance : Mul C.Center := ⟨fun z w => {
  app X := z.app X ⊚ w.app X
  on X := by simp
  natural f := by rw [← Arr.comp_assoc, z.natural, Arr.comp_assoc, w.natural, ← Arr.comp_assoc]
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => z.app_mem hu (w.app_mem hu hx) }⟩

@[simp] theorem zero_app (X : C.Ob) : (0 : C.Center).app X = X.zero X := rfl
@[simp] theorem one_app (X : C.Ob) : (1 : C.Center).app X = X.id := rfl
@[simp] theorem add_app (z w : C.Center) (X) :
    (z + w).app X = z.app X + w.app X := rfl
@[simp] theorem neg_app (z : C.Center) (X) : (-z).app X = -z.app X := rfl
@[simp] theorem mul_app (z w : C.Center) (X) :
    (z * w).app X = z.app X ⊚ w.app X := rfl

def atEnd (z : C.Center) (X : C.Ob) : X.End := ⟨z.app X, z.on X⟩

theorem at_ext {z w : C.Center} (h : ∀ X, atEnd z X = atEnd w X) :
    z = w := ext fun X => congrArg Ob.Hom.arr (h X)

instance : CommRing C.Center where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := at_ext fun X => add_assoc (atEnd x X) (atEnd y X) (atEnd z X)
  add_zero x := at_ext fun X => add_zero (atEnd x X)
  zero_add x := at_ext fun X => zero_add (atEnd x X)
  add_comm x y := at_ext fun X => add_comm (atEnd x X) (atEnd y X)
  neg_add_cancel x := at_ext fun X => neg_add_cancel (atEnd x X)
  mul_assoc x y z := at_ext fun X => mul_assoc (atEnd x X) (atEnd y X) (atEnd z X)
  mul_zero x := at_ext fun X => mul_zero (atEnd x X)
  zero_mul x := at_ext fun X => zero_mul (atEnd x X)
  mul_one x := at_ext fun X => mul_one (atEnd x X)
  one_mul x := at_ext fun X => one_mul (atEnd x X)
  left_distrib x y z := at_ext fun X => mul_add (atEnd x X) (atEnd y X) (atEnd z X)
  right_distrib x y z := at_ext fun X => add_mul (atEnd x X) (atEnd y X) (atEnd z X)
  mul_comm x y := ext fun X => y.natural_on (x.on X)

end Center

/-- Evaluate the center on one object. -/
def Ob.center (X : C.Ob) : C.Center →+* X.End where
  toFun z := ⟨z.app X, z.on X⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem Ob.arr_center (X : C.Ob) (z) : (X.center z).arr = z.app X := rfl

universe u
variable {K : Type u} [Field K]

/-- Make the linear action from a ring map. -/
@[instance_reducible]
def Linear.ofScalar (s : K →+* C.Center) : C.Linear K where
  scalar := s
  add X a b := by rw [map_add, Center.add_app]
  mul X a b := by rw [map_mul, Center.mul_app]
  one X := by rw [map_one, Center.one_app]

variable [C.Linear K]

def scalar (C : Sheet) (K : Type u) [Field K] [C.Linear K] : K →+* C.Center where
  toFun := Linear.scalar
  map_one' := Center.ext fun X => Linear.one X
  map_add' a b := Center.ext fun X => Linear.add X a b
  map_mul' a b := Center.ext fun X => Linear.mul X a b
  map_zero' := by
    have h : Linear.scalar (0 + 0 : K) =
        Linear.scalar (0 : K) + Linear.scalar (C := C) (0 : K) :=
      Center.ext fun X => Linear.add X (0 : K) 0
    rwa [add_zero, eq_comm, add_eq_left] at h

@[simp] theorem scalar_app (X : C.Ob) (a : K) : (C.scalar K a).app X = X.sca a := rfl

namespace Ob

@[simp] theorem src_sca (X : C.Ob) (a : K) : (X.sca a).src = X :=
  (C.scalar K a).src_app X

@[simp] theorem tgt_sca (X : C.Ob) (a : K) : (X.sca a).tgt = X :=
  (C.scalar K a).tgt_app X

theorem sca_on (X : C.Ob) (a : K) : X.sca a :ₒ X ⟶ X :=
  (C.scalar K a).on X

@[simp] theorem sca_zero (X : C.Ob) : X.sca (0 : K) = X.zero X := by
  rw [← scalar_app, map_zero, Center.zero_app]

@[simp] theorem sca_one (X : C.Ob) : X.sca (1 : K) = X.id := Linear.one (K := K) X

theorem sca_add (X : C.Ob) (a b : K) : X.sca (a+b) = X.sca a + X.sca b :=
  Linear.add X a b

theorem sca_mul (X : C.Ob) (a b : K) : X.sca (a*b) = X.sca a ⊚ X.sca b :=
  Linear.mul X a b

@[simp] theorem sca_neg (X : C.Ob) (a : K) : X.sca (-a) = -X.sca a := by
  rw [← scalar_app, map_neg, Center.neg_app, scalar_app]

theorem sca_sub (X : C.Ob) (a b : K) : X.sca (a-b) = X.sca a - X.sca b := by
  rw [sub_eq_add_neg, sca_add, sca_neg]
  rfl

theorem sca_mem {U : C.Cut} (hu : U ≤ X.full) (a : K) {x : C.El} (hx : x ∈ U) :
    X.sca a x ∈ U :=
  (C.scalar K a).app_mem hu hx

end Ob

namespace Arr

@[simp] theorem src_smul (a : K) (f : C.Arr) : (a • f).src = f.src := rfl

@[simp] theorem tgt_smul (a : K) (f : C.Arr) : (a • f).tgt = f.tgt :=
  f.tgt.tgt_sca a

theorem On.smul (h : f :ₒ X ⟶ Y) (a : K) : a • f :ₒ X ⟶ Y :=
  ⟨h.src, (tgt_smul a f).trans h.tgt⟩

theorem sca_comp (a : K) (h : f.tgt = X) : X.sca a ⊚ f = a • f := by subst h; rfl

theorem comp_sca (a : K) (h : f.src = X) : f ⊚ X.sca a = a • f := by
  subst h
  exact (C.scalar K a).natural f

@[simp] theorem smul_id (X : C.Ob) (a : K) : a • X.id = X.sca a := by
  rw [← sca_comp a (X.tgt_id), comp_id (X.src_sca a)]

@[simp] theorem smul_zero (X Y : C.Ob) (a : K) : a • X.zero Y = X.zero Y := by
  rw [← sca_comp a (X.tgt_zero Y), comp_zero, Ob.tgt_sca]

@[simp] theorem zero_smul (f : C.Arr) : (0 : K) • f = f.src.zero f.tgt := by
  rw [← sca_comp _ rfl, Ob.sca_zero, zero_comp]

theorem smul_comp (a : K) (f g : C.Arr) : (a • f) ⊚ g = a • (f ⊚ g) :=
  rfl

theorem comp_smul (f : C.Arr) (a : K) (g : C.Arr) : f ⊚ (a • g) = a • (f ⊚ g) := by
  rw [← comp_sca _ rfl, ← comp_assoc, comp_sca a (src_comp f g)]

instance : MulAction K C.Arr where
  one_smul f := by rw [← sca_comp _ rfl, Ob.sca_one, id_comp rfl]
  mul_smul a b f := by
    rw [← sca_comp _ rfl, Ob.sca_mul, comp_assoc, sca_comp b rfl, sca_comp a (tgt_smul b f)]

@[simp] theorem smul_sca (a b : K) (X : C.Ob) : a • X.sca b = X.sca (a*b) := by
  rw [← sca_comp _ (X.tgt_sca b), Ob.sca_mul]

theorem add_smul (a b : K) (f : C.Arr) : (a+b) • f = a • f + b • f := by
  rw [← sca_comp _ rfl, Ob.sca_add, add_comp (by simp), sca_comp a rfl, sca_comp b rfl]

@[simp] theorem neg_smul (a : K) (f : C.Arr) : (-a) • f = -(a • f) := by
  rw [← sca_comp _ rfl, Ob.sca_neg, neg_comp, sca_comp a rfl]

@[simp] theorem smul_neg (a : K) (f : C.Arr) : a • (-f) = -(a • f) := by
  rw [← sca_comp _ (tgt_neg f), comp_neg, sca_comp a rfl]

theorem sub_smul (a b : K) (f : C.Arr) : (a-b) • f = a • f - b • f := by
  rw [sub_eq_add_neg, add_smul, neg_smul]
  rfl

theorem smul_add (a : K) (f g : C.Arr) : a • (f + g) = a • f + a • g := by
  refine Arr.ext (by simp) (by simp) fun x => ?_
  -- Addition projects the second term to the endpoints of the first.
  change f.tgt.sca a (f x + f.tgt.id (g (f.src.id x))) =
    (a • f) x + (a • f).tgt.id ((a • g) ((a • f).src.id x))
  rw [tgt_smul, src_smul, map_add]
  refine congrArg ((a • f) x + ·) ?_
  have h : (f.tgt.sca a ⊚ (f.tgt.id ⊚ g)) = f.tgt.id ⊚ (a • g) := by
    rw [comp_smul, sca_comp a (by simp)]
  exact congr_apply h (f.src.id x)

theorem smul_sub (a : K) (f g : C.Arr) : a • (f - g) = a • f - a • g := by
  change a • (f + -g) = _
  rw [smul_add, smul_neg]
  rfl

end Arr

instance : SMul K (X.Hom Y) :=
  ⟨fun a f => ⟨a • f.arr, f.on.smul a⟩⟩

@[simp] theorem Ob.Hom.arr_smul (a : K) (f : X.Hom Y) :
    (a • f).arr = a • f.arr := rfl

instance : Module K (X.Hom Y) where
  one_smul f := Ob.Hom.ext (one_smul K f.arr)
  mul_smul a b f := Ob.Hom.ext (mul_smul a b f.arr)
  smul_zero a := Ob.Hom.ext (Arr.smul_zero X Y a)
  smul_add a f g := Ob.Hom.ext (Arr.smul_add a f.arr g.arr)
  zero_smul f := by apply Ob.Hom.ext; simp
  add_smul a b f := Ob.Hom.ext (Arr.add_smul a b f.arr)

instance : Algebra K (X.Hom X) where
  algebraMap := X.center.comp (C.scalar K)
  commutes' a f := Ob.Hom.ext ((C.scalar K a).natural_on f.on).symm
  smul_def' a f := Ob.Hom.ext (Arr.sca_comp a f.on.tgt).symm

@[simp] theorem Ob.Hom.arr_algebraMap (X : C.Ob) (a : K) :
    (algebraMap K X.End a).arr = X.sca a := rfl

instance : Algebra K C.Center :=
  (C.scalar K).toAlgebra

@[simp] theorem Center.app_algebraMap (a : K) (X : C.Ob) :
    (algebraMap K C.Center a).app X = X.sca a := rfl

@[simp] theorem Center.smul_app (a : K) (z : C.Center) (X) :
    (a • z).app X = a • z.app X := by
  rw [Algebra.smul_def, Center.mul_app, Center.app_algebraMap, Arr.sca_comp a (z.tgt_app X)]

end OAI.NumberTheory.BSD.RADCOM.Sheet
