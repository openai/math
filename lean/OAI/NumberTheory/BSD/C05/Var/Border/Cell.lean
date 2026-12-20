module
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Basic.Real.Basic

/-! # Bordered matrices -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

/-- One block of a bordered matrix, with axes ι and probe coordinates κ. -/
@[ext]
structure Cell (ι κ : Type) where
  A : Herm ι ℝ
  C : Matrix ι κ ℝ
  D : Herm κ ℝ

/-- Bordered matrix. -/
abbrev Border (ι κ : Bool → Type) := ∀ b, Cell (ι b) (κ b)

open scoped Matrix

namespace Cell

variable {ι κ ν ν' : Type}

instance : Zero (Cell ι κ) := ⟨⟨0, 0, 0⟩⟩
instance : Inhabited (Cell ι κ) := ⟨0⟩
instance : Add (Cell ι κ) := ⟨fun B B' => ⟨B.A + B'.A, B.C + B'.C, B.D + B'.D⟩⟩
instance : Neg (Cell ι κ) := ⟨fun B => ⟨-B.A, -B.C, -B.D⟩⟩
instance : Sub (Cell ι κ) := ⟨fun B B' => ⟨B.A - B'.A, B.C - B'.C, B.D - B'.D⟩⟩
local instance : SMul ℕ (Cell ι κ) :=
  ⟨fun r B => ⟨r • B.A, r • B.C, r • B.D⟩⟩
local instance : SMul ℤ (Cell ι κ) :=
  ⟨fun r B => ⟨r • B.A, r • B.C, r • B.D⟩⟩
instance : SMul ℝ (Cell ι κ) :=
  ⟨fun r B => ⟨r • B.A, r • B.C, r • B.D⟩⟩

def triple (B : Cell ι κ) := (B.A, B.C, B.D)
theorem triple_injective : Function.Injective (triple (ι := ι) (κ := κ)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simpa [triple] using h

instance : AddCommGroup (Cell ι κ) :=
  Function.Injective.addCommGroup triple triple_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (Cell ι κ) :=
  Function.Injective.module ℝ ⟨⟨triple, rfl⟩, fun _ _ => rfl⟩ triple_injective (fun _ _ => rfl)

@[simp] theorem zero_A : (0 : Cell ι κ).A = 0 := rfl
@[simp] theorem add_A (B B' : Cell ι κ) : (B+B').A = B.A + B'.A := rfl
@[simp] theorem sub_A (B B' : Cell ι κ) : (B-B').A = B.A - B'.A := rfl
@[simp] theorem neg_A (B : Cell ι κ) : (-B).A = -B.A := rfl
@[simp] theorem smul_A (B : Cell ι κ) (r : ℝ) : (r • B).A = r • B.A := rfl
@[simp] theorem zero_C : (0 : Cell ι κ).C = 0 := rfl
@[simp] theorem add_C (B B' : Cell ι κ) : (B+B').C = B.C + B'.C := rfl
@[simp] theorem sub_C (B B' : Cell ι κ) : (B-B').C = B.C - B'.C := rfl
@[simp] theorem neg_C (B : Cell ι κ) : (-B).C = -B.C := rfl
@[simp] theorem smul_C (B : Cell ι κ) (r : ℝ) : (r • B).C = r • B.C := rfl
@[simp] theorem zero_D : (0 : Cell ι κ).D = 0 := rfl
@[simp] theorem add_D (B B' : Cell ι κ) : (B+B').D = B.D + B'.D := rfl
@[simp] theorem sub_D (B B' : Cell ι κ) : (B-B').D = B.D - B'.D := rfl
@[simp] theorem neg_D (B : Cell ι κ) : (-B).D = -B.D := rfl
@[simp] theorem smul_D (B : Cell ι κ) (r : ℝ) : (r • B).D = r • B.D := rfl

variable (B B' : Cell ι κ)

/-- Restriction in axes. -/
def res (f : ν → ι) : Cell ν κ :=
  ⟨B.A.res f, B.C.submatrix f id, B.D⟩

theorem res_A (f : ν → ι) : (B.res f).A = B.A.res f := rfl
theorem res_C (f : ν → ι) : (B.res f).C = B.C.submatrix f id := rfl
theorem res_D (f : ν → ι) : (B.res f).D = B.D := rfl

@[simp] theorem res_id : B.res id = B := rfl

theorem res_res (f : ν → ι) (g : ν' → ν) : (B.res f).res g = B.res (f ∘ g) := rfl
theorem add_res (f : ν → ι) : (B+B').res f = B.res f + B'.res f := rfl
theorem smul_res (f : ν → ι) (r : ℝ) : (r • B).res f = r • B.res f := rfl

/-- Extend axes by zero padding. -/
def pad (e : ι ↪ ν) : Cell ν κ :=
  ⟨B.A.pad e, Matrix.of (Function.extend e B.C 0), B.D⟩

@[simp] theorem pad_A (e : ι ↪ ν) : (B.pad e).A = B.A.pad e := rfl
@[simp] theorem pad_D (e : ι ↪ ν) : (B.pad e).D = B.D := rfl
@[simp] theorem pad_C_in (e : ι ↪ ν) (i : ι) : (B.pad e).C (e i) = B.C i :=
  e.injective.extend_apply _ _ _

theorem pad_C_out (e : ι ↪ ν) {i} (hi : i ∉ Set.range e) : (B.pad e).C i = 0 :=
  Function.extend_apply' _ _ _ hi

/-- Rank-one update from an axes column p and a probe column u. -/
def outer (p : ι → ℝ) (u : κ → ℝ) : Cell ι κ :=
  ⟨Herm.outer p, Matrix.vecMulVec p u, Herm.outer u⟩

theorem outer_A (p : ι → ℝ) (u : κ → ℝ) : (outer p u).A = Herm.outer p := rfl
theorem outer_C (p : ι → ℝ) (u : κ → ℝ) : (outer p u).C = Matrix.vecMulVec p u := rfl
theorem outer_D (p : ι → ℝ) (u : κ → ℝ) : (outer p u).D = Herm.outer u := rfl

theorem outer_res (p : ι → ℝ) (u : κ → ℝ) (f : ν → ι) :
    (outer p u).res f = outer (p ∘ f) u := rfl

def append [Fintype κ] (Z : Matrix κ ν ℝ) (w : Herm ν ℝ) : Herm (ι ⊕ ν) ℝ :=
  B.A.fromBlocks (B.C * Z) (w + B.D.push Zᵀ)

end Cell

/-- Probe columns, one per new axis. Old axes are not included here. -/
abbrev DCols (κ ν : Bool → Type) := ∀ b, Matrix (κ b) (ν b) ℝ

end OAI.NumberTheory.BSD.C05
