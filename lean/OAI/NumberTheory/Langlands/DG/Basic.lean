module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Field.Rat
/-! # Graded rational vector spaces -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-- A rational graded vector space, with grading encoded by its weight operator.
Only integer eigenspaces occur and the operator is diagonalizable (expressed
as an induction principle for addition). -/
structure Gr where
  carrier : Type
  [add : AddCommGroup carrier]
  [module : Module ℚ carrier]
  wt : carrier →ₗ[ℚ] carrier
  ind (P : carrier → Prop) : (∀ (n : ℤ) (x), wt x = (n:ℚ) • x → P x) →
    (∀ x y, P x → P y → P (x+y)) → ∀ x, P x

instance : CoeSort Gr Type := ⟨Gr.carrier⟩
attribute [instance] Gr.add Gr.module

/-- Homogeneous vector of the specified degree. -/
def Deg {G : Gr} (n : ℤ) (x : G) : Prop := G.wt x = (n:ℚ) • x

/-- DG vector space, cochain grading. -/
structure Ch extends Gr where
  d : carrier →ₗ[ℚ] carrier
  d_deg : ∀ {n : ℤ} {x}, @Deg toGr n x → @Deg toGr (n+1) (d x)
  dd (x) : d (d x) = 0

instance : Coe Ch Gr := ⟨Ch.toGr⟩
instance : CoeSort Ch Type := ⟨fun C => C.toGr⟩

/-- Homogeneity-preservation with shift. -/
def OfDeg {G H : Gr} (n : ℤ) (f : G →ₗ[ℚ] H) : Prop :=
  ∀ ⦃i : ℤ⦄ ⦃x⦄, Deg i x → Deg (n+i) (f x)

def Gr.pure (n : ℤ) (V : Type) [AddCommGroup V] [Module ℚ V] : Gr where
  carrier := V
  wt := (n:ℚ) • LinearMap.id
  ind _ h _ x := h n x rfl

namespace Deg

variable {G : Gr} {n : ℤ} {x y : G}

@[simp] theorem zero (G : Gr) (n : ℤ) : Deg n (0:G) := by simp [Deg]

theorem add (hx : Deg n x) (hy : Deg n y) : Deg n (x+y) := by
  rw [Deg, map_add, hx, hy, smul_add]

theorem neg (hx : Deg n x) : Deg n (-x) := by rw [Deg, map_neg, hx, smul_neg]

theorem sub (hx : Deg n x) (hy : Deg n y) : Deg n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem smul (hx : Deg n x) (q : ℚ) : Deg n (q • x) := by rw [Deg, map_smul, hx, smul_comm]

theorem d {C : Ch} {x : C} (hx : Deg n x) : Deg (n+1) (C.d x) := C.d_deg hx

end Deg

def Gr.piece (G : Gr) (n : ℤ) : Submodule ℚ G where
  carrier := {x | Deg n x}
  zero_mem' := Deg.zero _ _
  add_mem' := Deg.add
  smul_mem' := fun q _ h => Deg.smul h q

@[simp] theorem mem_piece {G : Gr} {n : ℤ} {x : G} : x ∈ G.piece n ↔ Deg n x := Iff.rfl

/-- Koszul sign `(-1)^n`. -/
def sign (n : ℤ) : ℚ := (-1)^n

@[simp] theorem sign_zero : sign 0 = 1 := zpow_zero _
@[simp] theorem sign_one : sign 1 = -1 := zpow_one _
theorem sign_add (i j : ℤ) : sign (i+j) = sign i * sign j :=
  zpow_add₀ (neg_ne_zero.mpr one_ne_zero) _ _
@[simp] theorem sign_sq (i : ℤ) : sign i * sign i = 1 := by
  rw [sign, ←mul_zpow, neg_mul_neg, mul_one, one_zpow]
@[simp] theorem sign_neg (i : ℤ) : sign (-i) = sign i := by
  rw [←one_mul (sign (-i)), ←sign_sq i, mul_assoc, ←sign_add i, add_neg_cancel, sign_zero, mul_one]

def Gr.triv (G : Gr) : Ch where
  toGr := G
  d := 0
  d_deg _ := Deg.zero _ _
  dd _ := rfl

def Ch.pure (n : ℤ) (V : Type) [AddCommGroup V] [Module ℚ V] : Ch :=
  (Gr.pure n V).triv

/-- Unit complex. -/
def Ch.scalar : Ch := Ch.pure 0 ℚ

attribute [simp] Ch.dd

/-- A map of complexes. -/
structure Chain (A B : Ch) where
  val : A →ₗ[ℚ] B
  deg {n x} : Deg n x → Deg n (val x)
  d (x) : B.d (val x) = val (A.d x)

instance {A B : Ch} : Coe (Chain A B) (A →ₗ[ℚ] B) := ⟨Chain.val⟩
instance {A B : Ch} : CoeFun (Chain A B) (fun _ => A → B) := ⟨fun f => f.val⟩

def Chain.id (A : Ch) : Chain A A where
  val := .id
  deg h := h
  d _ := rfl

def Chain.comp {A B C : Ch} (g : Chain B C) (f : Chain A B) : Chain A C where
  val := g.val.comp f.val
  deg h := g.deg (f.deg h)
  d _ := (g.d _).trans (congrArg g (f.d _))

@[ext] theorem Chain.ext {A B : Ch} {f g : Chain A B} (h : ∀ x, f x = g x) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  cases LinearMap.ext (f := f) (g := g) h
  rfl

namespace Ch

def cycles (A : Ch) (n : ℤ) : Submodule ℚ A := A.piece n ⊓ A.d.ker

@[simp] theorem mem_cycles {A : Ch} {n : ℤ} {x : A} :
    x ∈ A.cycles n ↔ Deg n x ∧ A.d x = 0 := Iff.rfl

def boundaries (A : Ch) (n : ℤ) : Submodule ℚ (A.cycles n) :=
  ((A.piece (n-1)).map A.d).comap (A.cycles n).subtype

@[simp] theorem mem_boundaries {A : Ch} {n : ℤ} {x : A.cycles n} :
    x ∈ A.boundaries n ↔ ∃ y, Deg (n-1) y ∧ A.d y = x := Iff.rfl

abbrev H (A : Ch) (n : ℤ) : Type := (A.cycles n) ⧸ A.boundaries n

def π (A : Ch) (n : ℤ) : A.cycles n →ₗ[ℚ] A.H n := (A.boundaries n).mkQ

end Ch

end OAI.NumberTheory.Langlands.DG
