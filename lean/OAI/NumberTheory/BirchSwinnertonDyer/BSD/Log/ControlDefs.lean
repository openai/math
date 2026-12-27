module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Sigma


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

universe u v

/-- Matrix shape; a finite index type equipped with data for `*` and `1`. -/
structure Shape where
  carrier : Type
  [fintype : Fintype carrier]
  [decEq : DecidableEq carrier]

attribute [instance] Shape.fintype Shape.decEq

namespace Shape

instance : CoeSort Shape Type := ⟨carrier⟩

@[instance_reducible] def of (α : Type) [Fintype α] [DecidableEq α] : Shape := ⟨α⟩

instance : Zero Shape := ⟨of Empty⟩
instance : One Shape := ⟨of Unit⟩
instance : Add Shape := ⟨fun x y => of (x ⊕ y)⟩
instance : Mul Shape := ⟨fun x y => of (x × y)⟩

@[instance_reducible] def sigma {α : Type} [Fintype α] [DecidableEq α] (β : α → Shape) : Shape :=
  of (Σ i, β i)

end Shape

variable {I : Type u}

/-- Family of matrices on finite shapes. -/
def MF (R : I → Type v) (m n : I → Shape) :=
  (i : I) → Matrix (m i) (n i) (R i)

namespace MF

variable {R : I → Type v} {m n k : I → Shape}

-- no CoeFun needed
@[ext] theorem ext {a b : MF R m n} (h : ∀ i, a i = b i) : a = b := funext h

variable [∀ i, Ring (R i)]

instance : AddCommGroup (MF R m n) := inferInstanceAs (AddCommGroup (∀ i, Matrix (m i) (n i) (R i)))

instance : Ring (MF R n n) := inferInstanceAs (Ring (∀ i, Matrix (n i) (n i) (R i)))

instance : HMul (MF R m k) (MF R k n) (MF R m n) := ⟨fun a b i => a i * b i⟩

@[simp] theorem zero_apply (i : I) : (0 : MF R m n) i = 0 := rfl
@[simp] theorem one_apply (i : I) : (1 : MF R n n) i = 1 := rfl
@[simp] theorem add_apply (a b : MF R m n) (i : I) : (a+b) i = a i + b i := rfl
@[simp] theorem neg_apply (a : MF R m n) (i : I) : (-a) i = -a i := rfl
@[simp] theorem sub_apply (a b : MF R m n) (i : I) : (a-b) i = a i - b i := rfl
@[simp] theorem mul_apply (a : MF R m k) (b : MF R k n) (i : I) :
    (a*b) i = a i * b i := rfl

end MF

/-- Allowed shapes and good matrices; `Good` implies both dimensions satisfy `Size`. -/
structure Bounds (R : I → Type v) [∀ i, Ring (R i)] where
  Size : (I → Shape) → Prop
  size_zero : Size 0
  size_one : Size 1
  size_add {m n} : Size m → Size n → Size (m+n)
  Good {m n} : MF R m n → Prop
  size_of_good {m n} {a : MF R m n} : Good a → Size m ∧ Size n
  good_bit {m n} {a : MF R m n} : Size m → Size n →
    (∀ i x y, a i x y = 0 ∨ a i x y = 1) → Good a
  good_sub {m n} {a b : MF R m n} : Good a → Good b → Good (a-b)
  good_mul {m k n} {a : MF R m k} {b : MF R k n} : Good a → Good b → Good (a*b)

/-- Control data including a precision ideal `Small`; `Small` implies `Good`.
An implementation flag `strict` permits using raw matrices rather than classes
as morphisms when there is no quotient. -/
structure Control (R : I → Type v) [∀ i, Ring (R i)] extends Bounds R where
  Small {m n} : MF R m n → Prop
  good_of_small {m n} {a : MF R m n} : Small a → Good a
  small_zero {m n} : Size m → Size n → Small (0 : MF R m n)
  small_sub {m n} {a b : MF R m n} : Small a → Small b → Small (a-b)
  small_mul {m k n} {a : MF R m k} {b : MF R k n} : Small a → Good b → Small (a*b)
  mul_small {m k n} {a : MF R m k} {b : MF R k n} : Good a → Small b → Small (a*b)
  strict : Bool := false
  zero_of_strict {m n} {a : MF R m n} : strict = true → Small a → a = 0 := by simp

variable {R : I → Type v} [∀ i, Ring (R i)]

/-- No precision quotient. -/
@[instance_reducible] def Bounds.strict (b : Bounds R) : Control R where
  toBounds := b
  Small {m n} a := b.Size m ∧ b.Size n ∧ a = 0
  good_of_small := by
    rintro m n a ⟨hm, hn, rfl⟩
    exact b.good_bit hm hn (fun _ _ _ => .inl rfl)
  small_zero hm hn := ⟨hm, hn, rfl⟩
  small_sub := by
    rintro m n a c ⟨hm, hn, rfl⟩ ⟨-, -, rfl⟩
    exact ⟨hm, hn, sub_self _⟩
  small_mul := by
    rintro m k n a c ⟨hm, -, rfl⟩ h
    exact ⟨hm, (b.size_of_good h).2, MF.ext (fun _ => Matrix.zero_mul _)⟩
  mul_small := by
    rintro m k n a c h ⟨-, hn, rfl⟩
    exact ⟨(b.size_of_good h).1, hn, MF.ext (fun _ => Matrix.mul_zero _)⟩
  strict := true
  zero_of_strict _ h := h.2.2

/-- Triviality of the precision ideal. -/
class Control.Exact (C : Control R) : Prop where
  zero_of_small {m n} {a : MF R m n} : C.Small a → a = 0

instance (b : Bounds R) : b.strict.Exact := ⟨fun h => h.2.2⟩

/-- Raw-projector presentation. Morphisms may be classes, but we always
retain an actual presenting matrix, e.g. for reindexing to compose strictly
on objects. -/
structure Proj (C : Control R) where
  n : I → Shape
  e : MF R n n
  good : C.Good e
  idem : C.Small (e*e-e)

theorem Proj.size {C : Control R} (X : Proj C) : C.Size X.n := (C.size_of_good X.good).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
