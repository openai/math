module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Blocks

/-!
# Uniform access to paired blocks

A paired operator has four blocks from each lane.
Tagging these enables a single statement of, e.g.,
quantitative estimates on the deviation from the standard pairing.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired
open CategoryTheory

inductive Tag
  | a | b | c | p
deriving DecidableEq, Inhabited, Repr

variable {I : Type*} [AddCommGroup I] [One I]
    {C : Type*} [Category C]
    {R S : I → C}
    {D : Type*} [Category D]

@[simp] def Tag.dst (t : Tag) (i : I) : I :=
  match t with
  | .a => i + 1
  | .b => i + 1 + 1
  | .c => i + 1
  | .p => i

instance : Fintype Tag where
  elems := {.a,.b,.c,.p}
  complete t := by cases t <;> simp

namespace Blocks

@[simp] def get (x : Blocks R) (t : Tag) (i : I) : R i ⟶ R (t.dst i) :=
  match t with
  | .a => x.a i
  | .b => x.b i
  | .c => x.c i
  | .p => x.p i

@[simps] def of (f : ∀ (t : Tag) i, R i ⟶ R (t.dst i)) : Blocks R where
  a := f .a
  b := f .b
  c := f .c
  p := f .p


variable (x y : Blocks R) (t : Tag) (i : I)

/-- Reassembly. -/
@[simp] theorem of_get : of x.get = x := rfl

@[simp] theorem of_apply (f : ∀ (u : Tag) j, R j ⟶ R (u.dst j)) :
    (of f).get t i = f t i := by cases t <;> rfl

theorem get_ext {z w : Blocks R} (h : ∀ u j, z.get u j = w.get u j) : z = w := by
  rw [← of_get z, ← of_get w]
  exact congrArg of (funext fun u => funext (h u))

@[simp] theorem map_get (F : C ⥤ D) : (x.map F).get t i = F.map (x.get t i) := by cases t <;> rfl

variable [Preadditive C]

@[simp] theorem zero_get : (0 : Blocks R).get t i = 0 := by cases t <;> rfl
@[simp] theorem add_get : (x+y).get t i = x.get t i + y.get t i := by cases t <;> rfl
@[simp] theorem neg_get : (-x).get t i = -x.get t i := by cases t <;> rfl
@[simp] theorem sub_get : (x-y).get t i = x.get t i - y.get t i := by cases t <;> rfl
@[simp] theorem smul_get {K : Type*} [Semiring K] [Linear K C] (r : K) :
    (r • x).get t i = r • x.get t i := by cases t <;> rfl

end Blocks

variable {x : Blocks R} {y : Blocks S} {f : ∀ i, R i ⟶ S i}

@[reassoc]
theorem Inter.get (hf : Inter x y f) (t : Tag) (i : I) :
    f i ≫ y.get t i = x.get t i ≫ f (t.dst i) := by
  cases t with
  | a => exact hf.a i
  | b => exact hf.b i
  | c => exact hf.c i
  | p => exact hf.p i

theorem Inter.of_get (h : ∀ t i, f i ≫ y.get t i = x.get t i ≫ f (t.dst i)) :
    Inter x y f :=
  ⟨h .a, h .b, h .c, h .p⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired
