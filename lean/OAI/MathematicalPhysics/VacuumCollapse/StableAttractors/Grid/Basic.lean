module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale

/-!
# Parseval Gabor tiles on the coordinate torus

A grid with `N i` cells per circle. Windows centered in the cells,
supported within one cell radius (i.e. distance ≤ one cell length),
form a smooth quadratic partition of unity. We oversample frequencies:
each window gets a copy of the *full* frequency lattice. This gives an
exact tight frame, including on low frequencies. No dyadic scale is
needed; we can group or discard tiles sharply in the coefficient
space. The `HScale` of coefficients is a copy per spatial cell of
the ordinary Fourier-side scale; level zero gives the Parseval isometry.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Torus
open scoped Real

/-- Per-coordinate grid of cells (minimum four in each direction). -/
structure Grid (d : ℕ) where
  N : Fin d → ℕ
  four_le (i) : 4 ≤ N i

namespace Grid

variable {d : ℕ} (g : Grid d)

/-- Rounded up grid resolutions (minimum four). -/
def of (r : X d) : Grid d where
  N i := max 4 ⌈r i⌉₊
  four_le _ := le_max_left _ _

abbrev Cell := (i : Fin d) → Fin (g.N i)
abbrev Idx := g.Cell × Z d
abbrev Coeff := g.Idx → ℂ

/-- Bin center in `(-π,π)`. -/
def center (c : g.Cell) : X d :=
  fun i => ((c i : ℕ) + (1 / 2 : ℝ)) / (g.N i : ℝ) * (2 * π) - π

/-- Phase-space center of a tile. -/
def phase (t : g.Idx) : X d × X d :=
  (g.center t.1, lat t.2)

/-- Cardinal square partition generator on unit translates. -/
def gen (x : ℝ) : ℝ :=
  let b := fun x : ℝ => if 0 < 1 - x ^ 2 then Real.exp (-(1 - x ^ 2)⁻¹) else 0
  b x / √(∑' k : ℤ, b (x + k) ^ 2)

/-- Window before periodization. -/
def bump (c : g.Cell) (x : X d) : ℝ :=
  ∏ i, gen ((g.N i : ℝ) / (2 * π) * (x i - g.center c i))

def win (c : g.Cell) : X d → ℝ := roll (g.bump c)

def window (c : g.Cell) : D d := fcr (g.win c)

/-- Gabor atom (modulated window). -/
def wavelet (t : g.Idx) (x : X d) : ℂ := wave (lat t.2) x * g.win t.1 x

def atom (t : g.Idx) : D d := fc (g.wavelet t)

/-- Coefficient scale, weighted by the ordinary Sobolev weights. -/
abbrev scale : HScale g.Coeff :=
  HScale.seq (fun t => wt t.2) (fun t => (t.1, -t.2))
    (fun _ => one_le_wt _) (fun _ => Prod.ext rfl (neg_neg _)) (fun _ => wt_neg _)

/-- Analysis (test against atoms). See `Tile.Frame` for its properties. -/
def pack (u : D d) : g.Coeff :=
  fun t => mulD (g.window t.1) u t.2

/-- Synthesis (adjoint). -/
def unpack (v : g.Coeff) : D d :=
  ∑ c, mulD (g.window c) (fun k => v (c, k))

variable {ι : Type*}

def packV (u : ι → D d) : ι → g.Coeff :=
  fun i => g.pack (u i)

def unpackV (v : ι → g.Coeff) : ι → D d :=
  fun i => g.unpack (v i)

end Grid

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
