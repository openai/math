module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StrongNear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepProblem

/-!
# Running a cue on an AP block

This is the weak-pulse
propagation and concatenation layer of the late-shell construction.
We build on the AP characteristic problem for finite compact boxes.

Blocks are individual compact sub-experiments. Coordinates here are local:
time runs from `0` to `T`. The solution is obtained by driving an incoming
face with radiation over that time span. We always quiet down at both
ends of the interval. At seams it suffices to transfer

* charges at infinity;
* the incoming characteristic datum (ψ₄).

We needn't transfer estimates on transverse derivatives of the full
solution across the seam; to *continue* after a short pulse it is
enough to control the outgoing data in this sense. We also track the
outgoing edge by independent propagation (see Edge).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ### Input -/

variable {P : Type}

/-- Advanced-time inputs on null infinity. Program of length T;
the lapse `L` (via tilting the cuts by translations) is fixed throughout
a family and constant near either end. Shear `S` stops a little before T
and is idle a little past zero. -/
structure Cue (P : Type) where
  T : ℝ
  L : Tilt
  S : P → Beam

namespace Cue

def start (d : Cue P) : Shift := d.L 0
def finish (d : Cue P) : Shift := d.L d.T
def lapse (d : Cue P) (z : Pt) : ℝ := tilt d.L (z.v, z.u)

/-- A quiet interval. -/
def const (T : ℝ) (b : Shift) : Cue P where
  T := T
  L _ := b
  S _ := 0

/-- Run cues one after the other, using additivity for the disjoint
shear inputs. Smooth joints require tilt matching `d.finish = h.start`. -/
def concat (d h : Cue P) : Cue P where
  T := d.T + h.T
  L v := if v < d.T then d.L v else h.L (v - d.T)
  S p z := d.S p z + h.S p (z.1 - d.T, z.2)

def reindex (d : Cue P) {R : Type} (f : R → P) : Cue R where
  T := d.T
  L := d.L
  S := d.S ∘ f

/-- Multiply shear amplitude. Used in stretched coordinates with
angular scale `r`, shear `r * S` where `S` is a fixed pulse profile. -/
def amp (d : Cue P) (r : P → ℝ) : Cue P :=
  ⟨d.T, d.L, fun p z => r p * d.S p z⟩

/-- The compressed shear pulse. -/
def pulse (d : Cue P) (r : ℝ) : Cue P where
  T := r ^ 2 * d.T
  L v := d.L (v / r ^ 2)
  S p z := r * d.S p (z.1 / r ^ 2, z.2)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Quiet collars of (time) size δ. -/
structure Ends (d : Cue P) (K : Set P) (δ : ℝ) : Prop where
  left : ∀ v ≤ δ, d.L v = d.start
  right : ∀ v ≥ d.T - δ, d.L v = d.finish
  quiet : ∀ᶠ p in 𝓝ˢ K, ∀ v, v ≤ δ ∨ d.T - δ ≤ v → ∀ u, u ≠ 0 → d.S p (v, u) = 0

/-- Good inputs vary smoothly on some neighborhood of the parameter set. -/
structure Good (d : Cue P) (K : Set P) : Prop where
  pos : 0 < d.T
  cdL : ContDiff ℝ ∞ d.L
  tilt_pos : ∀ v u, u ≠ 0 → 0 < tilt d.L (v, u)
  ends : ∃ δ > (0 : ℝ), d.Ends K δ
  cdS : ∀ᶠ p in 𝓝ˢ K, ∀ z : Sky, z.2 ≠ 0 →
    ContDiffAt ℝ ∞ (Function.uncurry d.S) (p, z)
  weight : ∀ᶠ p in 𝓝ˢ K, Weight 2 (d.S p)

end Cue

/-! ### Faces -/

/-- Quiet data carried by an incoming characteristic face. -/
structure Face where
  /-- Corrected mass aspect on null infinity. -/
  mass : Q → ℝ
  /-- ψ₃ on null infinity. -/
  third : Q → ℂ
  /-- ψ₄ at each depth -/
  psi : Sky → ℂ
  deriving Inhabited

namespace Face

/-- Charges on the starting/ending cut (depth zero). -/
def bill (x : Face) (u : Q) : Bill := (x.mass u, x.third u, x.psi (0, u))

/-- The null-shell jump (uncompressed profile `d`). -/
def jump (x : Face) (d : Cue P) (p : P) : Face :=
  { x with mass := fun u =>
      x.mass u + ∫ v in 0..d.T, flux d.L (d.S p) (v, u) }

/-- Data in the stretched frame (stretch weights 2, 1, 0). -/
def stretch (x : Face) (r : ℝ) : Face where
  mass u := r ^ 2 * x.mass u
  third u := r * x.third u
  psi := x.psi

/-- Face data, using the two lower slots on null infinity and ψ₄ at a given depth. -/
def pack (x : Face) (z : Sky) : Bill :=
  (x.mass z.2, x.third z.2, x.psi z)

/-- Single-face angular constraints (including regularity of the
charges at the corner). No caustic condition here. -/
structure Proper (x : Face) : Prop where
  cash : Cash x.bill
  spin : Weight 2 x.psi

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `C^k` data (jointly), regular through the ends in depth. -/
def CD (k : ℕ) (K : Set P) (W : ℝ) (x : P → Face) : Prop :=
  ∀ p ∈ K, ∀ z : Sky, z.1 ∈ Icc 0 W → z.2 ≠ 0 →
    ContDiffAt ℝ k (fun y : P × Sky => (x y.1).pack y.2) (p, z)

/-- `C^k` convergence on a neighborhood of the face of width W. -/
def Strong (k : ℕ) (K : Set P) (W : ℝ) {ι : Type} (l : Filter ι)
    (x : ι → P → Face) (x₀ : P → Face) : Prop :=
  StrongNear k l (fun i (y : P × Sky) => (x i y.1).pack y.2)
    (fun y => (x₀ y.1).pack y.2)
    (K ×ˢ (Icc 0 W ×ˢ { u | u ≠ 0 }))

end Face

/-! ### Cells -/

/-- Domain and solution fields. Our larger cells are built by concatenation;
the top of a compound cell needn't be literally piecewise equal to the old
tops (we smooth corners). -/
structure Cell (P : Type) where
  top : ℝ → ℝ
  u : P → Pt → State

instance : Inhabited (Cell P) := ⟨⟨0, fun _ => 0⟩⟩

namespace Cell

variable (c : Cell P)

/-- Convention: `0 ≤ w ≤ top(v)`, spacelike top. -/
def box (d : Cue P) : Box :=
  ⟨0, d.T, 0, c.top⟩

def reindex {R : Type} (f : R → P) : Cell R :=
  ⟨c.top, c.u ∘ f⟩

/-- View in later time coordinates. -/
def later (a : ℝ) : Cell P where
  top v := c.top (a + v)
  u p z := c.u p ((a + z.v, z.w), z.u)

/-- Strict outflow at the top, for parameters in `K`. -/
def Out (d : Cue P) (K : Set P) : Prop :=
  ∀ p ∈ K, ∀ v ∈ Icc 0 d.T, ∀ u : Q, u ≠ 0 →
    deriv c.top v <
      let w := c.top v
      (c.u p ((v, w), u)).speed w (tilt d.L (v, u))

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- State-field convergence (no test on the tops). -/
def Strong (k : ℕ) (K : Set P) (d : Cue P) {ι : Type} (l : Filter ι)
    (cc : ι → Cell P) (c₀ : Cell P) : Prop :=
  StrongNear k l (fun i => Function.uncurry (cc i).u)
    (Function.uncurry c₀.u) (K ×ˢ (c₀.box d).set)

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
