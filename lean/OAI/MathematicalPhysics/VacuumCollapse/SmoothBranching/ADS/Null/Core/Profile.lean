module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Session

/-!
# Core profiles

These definitions are used in the reduction of core estimates to frozen
symbols on a torus. Compare ADS Xflat.6.

Our torus is the unit 4-torus with coordinates taken from a fixed chart
on the cylinder. This same chart works for conic analysis: at our freezing point
(nearby marked event) the spatial chart coordinates are orthogonal of
scale 1/16 and the time coordinate has scale 1/8. The dual velocity
there has spatial chart speed 1/2 per unit chart time.

We budget our basic object (called a clip) by a square sum over
lattice modes (including bounded-dimensional component indices).
We need to budget only for a finite set, depending on a frequency
parameter `p`. A clip has two pieces, both to be used in the corresponding
annulus:

* elliptic state: L²
* wave: budget for half a derivative in modulation from the flat cone,
  with floor inverse radius (physical patch scale `R`).
  This is wave input before applying the injection symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra RM Years Action MeasureTheory
open scoped Real Matrix

/-! ## Frequencies in chart coordinates -/

/-- Angular frequency defect. -/
def defect (s : Sense) (ξ : V 4) : ℝ :=
  ξ 0 + s.val * rad (space ξ) / 2

/-- Velocity in the spacetime chart. -/
def velocity (s : Sense) (η : V 3) : V 3 :=
  (s.val / (2 * rad η)) • η

/-- Generous box of modes. -/
def modes (p : ℝ) : Finset (Λ 4) :=
  Fintype.piFinset fun _ => Finset.Icc (-⌊16 * p⌋) ⌊16 * p⌋

/-! ## Profiles -/

abbrev LeafIx := WaveIx ⊕ Ix.State

def waveSign : LeafIx → Option Sense := Sum.elim (fun k => some k.1) (fun _ => none)

/-- One component of a Fourier coefficient. -/
abbrev Note := Λ 4 × LeafIx

def visible (p : ℝ) (n : Note) : Prop :=
  (waveSign n.2).isSome → p ≤ rad (space (freq n.1))

/-- The notes that count. For wave notes we can skip low spatial
frequencies, due to conic localization. -/
def notes (p : ℝ) : Finset Note := by
  classical
  exact ((modes p) ×ˢ Finset.univ).filter (visible p)

theorem mem_notes {p : ℝ} {n : Note} : n ∈ notes p ↔ n.1 ∈ modes p ∧ visible p n := by
  classical
  simp [notes]

/-- Weight for the Fourier budget. -/
def massWeight (R : ℝ) (n : Note) : ℝ :=
  match waveSign n.2 with
  | none => 1
  | some s => R⁻¹ + |defect s (freq n.1)|

abbrev Clip := Note → ℂ

def fare (R p : ℝ) (x : Clip) : ℝ :=
  √(∑ n ∈ notes p, massWeight R n * ‖x n‖ ^ 2)

theorem fare_nonneg (R p : ℝ) (x : Clip) : 0 ≤ fare R p x := Real.sqrt_nonneg _

abbrev Film := V 4 → LeafIx → ℂ

def tape (p : ℝ) (f : Film) : Clip := by
  classical
  exact fun n => if n ∈ notes p then analyze (fun x => f x n.2) n.1 else 0

/-! ## Caps -/

variable [Request] [Design]

/-- Localization scale (angles and position relative to the patch size).
Quite small compared with the crossing tube widths. -/
def pitch [Moment] : ℝ := N ^ (-dFlat / 100)

variable [Scene]

/-- A clip has negligible coefficients off a narrow wave cap. -/
def Cap (p : Hy ℝ) (x : Hy Clip) (v : Hy (V 3)) : Prop :=
  ∀ n : Hy Note, Ev (n ∈ notes p) → ¬ ‖x n‖ ≺[coarse] 1 →
    Ev (∃ s, waveSign n.2 = some s ∧
      |defect s (freq n.1)| ≤ p * pitch ∧
      dist (velocity s (space (freq n.1))) v ≤ pitch)

/-- Some cap velocities close, to weaker resolution. -/
def resonant (x y z : Hy (V 3)) : Prop :=
  Ev (min (dist x y) (min (dist x z) (dist y z)) ≤ N ^ (-dFlat / 1000))

/-! ## Scales -/

/-- Requirements not involving geometry. -/
structure BasicScale (C : Hy Cell) : Prop where
  radius : Ev (0 < C.R ∧ C.R ≤ 1)
  pos : Ev (0 < C.P)
  lo : m ^ (-gam / 2) ≲[faint] C.P
  hi : C.P ≲[faint] m ^ (-2 : ℝ)
  lower : N ≲[faint] C.R * C.P
  upper : C.R * C.P ≲[faint] N ^ (Bcore + 2)

/-! ## Frozen data -/

/-- Geometric data at the freezing point. -/
structure Head where
  q : S3
  /-- coframe -/
  e : Mat 4 4
  /-- spatial chart covector to frame covector -/
  M : Mat 3 3

def Head.matrix (H : Head) : Mat 4 4 := Patch.block 8⁻¹ H.M

def Head.zeta (H : Head) (j : Λ 4) : V 4 := H.matrix *ᵥ freq j

def Head.metric (H : Head) : Mat 4 4 := H.eᵀ * ESU.eta * H.e

open scoped Matrix.Norms.Elementwise in
structure Round (H : Hy Head) : Prop where
  small : ‖H.e - 1‖ ≺ 1
  spatial : Ev (∀ ξ, rad (H.M *ᵥ ξ) = rad ξ / 16)
  conformal : Ev (∃ a : ℝ, H.metric = a • ESU.eta)
  root : Ev (∀ s ξ, hroot H.metric s ξ = rad ξ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
