module
public import OAI.NumberTheory.BSD.C05.Var.Border.Plot
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Width

/-! # Paired axes for bordered matrices -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open scoped Matrix

variable {ι κ ν : Bool → Type}

namespace DCols

variable (Z : DCols κ ν)

section
variable [∀ b, Fintype (κ b)]

/-- Gram matrix on columns. -/
def gram (D : DWidth κ) : DWidth ν := fun b => (D b).push (Z b)ᵀ

@[simp] theorem gram_apply (D : DWidth κ) (b : Bool) :
    gram Z D b = (D b).push (Z b)ᵀ := rfl

end

variable [∀ b, Fintype (ν b)]

/-- Push forward, i.e. Gram on rows. -/
def push (X : DWidth ν) : DWidth κ := fun b => (X b).push (Z b)

@[simp] theorem push_apply (X : DWidth ν) (b : Bool) :
    push Z X b = (X b).push (Z b) := rfl

end DCols

namespace DWidth

variable (A : DWidth ι) (b : Bool) (p : ι b → ℝ) (m : ℝ)

/-- Stabilization of a width. -/
def advance : DWidth (DPlus ι b) :=
  A.pad .inl + single b (m⁻¹ • Herm.outer (plusCol p))

theorem advance_self :
    A.advance b p m b = (A b).pad .inl + m⁻¹ • Herm.outer (plusCol p) := by
  simp [advance]

theorem advance_of_ne {i} (hi : i ≠ b) :
    A.advance b p m i = (A i).pad .inl := by
  simp [advance, hi]

end DWidth

namespace Border

variable (B : Border ι κ)

/-- Center on old axes. -/
def A : DWidth ι := fun b => (B b).A

/-- Cross blocks with probes. -/
def C : DCols ι κ := fun b => (B b).C

/-- Probe blocks. -/
def D : DWidth κ := fun b => (B b).D

@[simp] theorem A_apply (b : Bool) : B.A b = (B b).A := rfl
@[simp] theorem C_apply (b : Bool) : B.C b = (B b).C := rfl
@[simp] theorem D_apply (b : Bool) : B.D b = (B b).D := rfl

/-- Restrict axes. -/
def res (e : DInc ν ι) : Border ν κ := fun b => (B b).res (e b)

@[simp] theorem res_apply (e : DInc ν ι) (b : Bool) :
    B.res e b = (B b).res (e b) := rfl

theorem res_A (e : DInc ν ι) : (B.res e).A = B.A.res e := rfl
theorem res_D (e : DInc ν ι) : (B.res e).D = B.D := rfl

theorem advance_A (b : Bool) (p : ι b → ℝ) (u : κ b → ℝ) (m : ℝ) :
    (B.advance b p u m).A = B.A.advance b p m := by
  funext i
  rw [A_apply]
  by_cases hi : i = b
  · subst i; rw [advance_self, DWidth.advance_self]; rfl
  · rw [advance_of_ne _ _ _ _ _ hi, DWidth.advance_of_ne _ _ _ _ hi]; rfl

variable [∀ b, Fintype (κ b)]
variable (Z : DCols κ ν) (w : DWidth ν)

def append : DWidth (DSum ι ν) :=
  fun b => (B b).append (Z b) (w b)

@[simp] theorem append_apply (b : Bool) :
    B.append Z w b = (B b).append (Z b) (w b) := rfl

theorem append_res_inl : (B.append Z w).res .inl = B.A := rfl

theorem append_res_inr : (B.append Z w).res .inr = w + Z.gram B.D := rfl

theorem append_add (w' : DWidth ν) :
    B.append Z (w + w') = B.append Z w + w'.pad .inr := by
  funext b
  simp only [append_apply, Cell.append, Pi.add_apply, DWidth.pad_apply, DInc.inr_apply]
  ext (i|i) (j|j) <;>
    simp only [Herm.mat_fromBlocks, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Herm.add_apply, left_eq_add]
  · apply Herm.pad_out_left; simp
  · apply Herm.pad_out_left; simp
  · apply Herm.pad_out_right; simp
  · rw [add_right_comm]
    exact congrArg (_ + ·) ((w' b).pad_in _ i j).symm

end Border

namespace Plot.Lot.Step

variable [∀ b, Finite (κ b)] {P : Plot κ}
variable {s t : P.Lot} {b : Bool} {p : s.ax b → ℝ} {u : κ b → ℝ} {m : ℝ}

variable (h : Step s t b p u m)

abbrev equiv : DEquiv (DPlus s.ax b) t.ax := h.iso

theorem res_B : t.B.res h.equiv.toInc = s.B.advance b p u m := h.border

theorem res_A : t.B.A.res h.equiv.toInc = s.B.A.advance b p m := by
  rw [← Border.res_A, h.res_B, Border.advance_A]

end Plot.Lot.Step

end OAI.NumberTheory.BSD.C05
