module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KernelPart
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs

/-!
# Packet grids

Grid kernels and the RHS of the grid estimate. Here the grid level is
`n : ℕ` so `k₀ = 2^n`; the factor of logarithmic size is `n`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketGrid

variable {L ι : Type*} [Lattice L] {E : Curve}

/-- Grid points as dyadic labels. -/
def label {n : ℕ} : E.grid (2 ^ n) →+ E.dyadic :=
  AddSubgroup.inclusion (E.grid_le_dyadic n)

@[simp] theorem val_label {n : ℕ} (g : E.grid (2 ^ n)) : (label g).val = g.val := rfl

theorem injective_label (E : Curve) (n : ℕ) : Function.Injective (label (E := E) (n := n)) :=
  AddSubgroup.inclusion_injective _

/-- Grid depth at span `a`. -/
def depth (a : ℝ) (n : ℕ) : ℝ := a / (2 ^ n) ^ 2

/-- One packet kernel in a grid. -/
def single (a : ℝ) (P : E.dyadic → ℝ → L) (n : ℕ) (g : E.grid (2 ^ n)) : L :=
  P (label g) (depth a n)

/-- Cell for a tuple of grid sites across axes `I`. -/
def cell (lo : L) (a : ι → ℝ) (P : ι → E.dyadic → ℝ → L)
    (I : Finset ι) (n : ℕ) : (I → E.grid (2 ^ n)) → L :=
  cellKer lo (fun i => single (a i) (P i) n) I

/-- Kernel for a set of cells in the grid. -/
def ker (lo hi : L) (a : ι → ℝ) (P : ι → E.dyadic → ℝ → L)
    (I : Finset ι) (n : ℕ) : Set (I → E.grid (2 ^ n)) → L :=
  kerSet hi (cell lo a P I n)

/-- RHS of grid estimate (cost per unit ambient rank). -/
def bound (B : Box) (K : ℝ) (a : ι → ℝ) (I : Finset ι) (n : ℕ) : ℝ :=
  K * B.nuLo * n * (B.h / B.ell + ∑ i ∈ I, depth (a i) n)

end OAI.NumberTheory.BSD.RADCOM.PacketGrid
