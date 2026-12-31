module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SweepStage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Test
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Crossing calculation (Mc), interface

This is the pointwise-in-shift step of the four-wave test. For exact slots
at one small shift, it bounds all non-full actor coefficients, and computes
the full actor coefficient to leading order.

The forcing sign is as in `Slots`: the actor reads **residual**, not minus
residual. Singles are real waves, fused from a complex incident wave and its
conjugate; the full answer includes their factor of two via `Choir.gain`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Beam Stabilization.Sweep
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "X" => V 4

namespace Cross

/-!
## A choir of crossing packets

We use a family of quartets with a separate crossing event per quartet.
Each `i,j` labels an incident wave, leg `i` in quartet `j`. In a slot test
the indices may select waves from different quartets, in which case the
full interaction is supposed to be negligible.

Here we collect common inputs independent of the small background shift,
with the quantities that will describe the leading answer.
-/

section

structure Choir (n : ℕ) where
  stage : Stage n
  k : Fin 4 → Fin n → Ten ℂ
  φ : Fin 4 → Fin n → X → ℂ
  w : Fin 4 → Fin n → U
deriving Inhabited

variable {n : ℕ}

namespace Choir

variable (c : Choir n)

/-- Waves chosen for a four-slot test. -/
def waves (j : Fin 4 → Fin n) (i : Fin 4) := c.w i (j i)

def u (b : BackgroundE) (a : Fin n) := b.u (c.stage.event a)

def ξ (a : Fin n) (i : Fin 4) :=
  (c.stage.lane i a).ξ (c.stage.lane i a).event

/-- Principal cubic symbol paired with the complementary leg, using
unrotated target amplitudes. -/
def pitch (b : BackgroundE) (a : Fin n) : ℂ :=
  m (c.u b a) (c.ξ a) (fun i => c.k i a)

def Y (b : BackgroundE) (Δ : X → Mat 4 4) (a : Fin n) : ℝ :=
  ∑ i, radialY b (c.stage.lane i a) Δ

def Z (b : BackgroundE) (z : U) (stop : ℝ) (a : Fin n) : ℝ :=
  ∑ i, radialZ b (c.stage.lane i a) z.uncurry stop

end Choir

/-- Integration radius, slightly larger than square root wavelength. -/
def width (r : ℝ) : ℝ := r ^ (0.49 : ℝ)

/-- Gaussian mass at the crossing. -/
def mass (r : ℝ) (y : X) (Φ : X → ℂ) : ℝ :=
  (r ^ 2)⁻¹ * ∫ x in Metric.closedBall y (width r), Real.exp (-(Φ x).im / r)

/-- Nuisance gain in the leading actor response, independent of the shift. -/
def Choir.gain (c : Choir n) (r : ℝ) (b : BackgroundE) (a : Fin n) : ℝ :=
  2 * mass r (c.stage.event a) (∑ i, c.φ i a) * flux (c.u b a) ^ 2

structure Sounding [Zoom] (b : Hy BackgroundE) (P : Hy ℝ) (c : Hy (Choir n)) : Prop where
  active : Active b P c.stage
  law (a : Fin n) : StrongLaw (c.u b a) (c.ξ a)
  target (i : Fin 4) (a : Fin n) : Target b (c.stage.lane i a) (c.k i a)
  prepared (i : Fin 4) (a : Fin n) : Prepared b P c.stage i a (c.k i a) (c.φ i a) (c.w i a)

end

/-! ## Crossing calculation -/

open Stabilization.Slots Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

local notation "σ" => Finset (Fin 4)

/-- Frozen local linearized wave operator in one cell. -/
def op (γ : ℕ) (h : Cell) : Op :=
  (clip γ).lc h.scene h.u

/-- Cell data at the shift. -/
structure Tune [Zoom] (b : Hy BackgroundE) (γ : Hy ℕ) (P : Hy ℝ)
    (base h : Hy Cell) (Δ : Hy (X → Mat 4 4)) : Prop where
  before : Point γ P base
  now : Point γ P h
  inner : Ev (∀ t, h.shop.inner t = ballE 0.130)
  drift : Drift b P (op γ h) Δ
  close {x : Hy X} : Ev (x ∈ hall) → ‖h.u.uncurry x - b.u x‖ ≲[subp] r
  frozen : Ev ((op γ base).uncurry = b.L)
  early : Ev (∀ x, 0.126 < torRadF (sp x) → torRadF (sp x) < 0.130 →
    (op γ h).uncurry x = b.L x)

variable {n d : ℕ}

/-- Shifted dual test z close to reference Z. -/
structure Tracks [Zoom] (P : Hy ℝ) (Z z : Hy U) : Prop where
  reference : Mild P Z
  now : Mild P z
  close (x : Hy X) : ‖z.uncurry x - Z.uncurry x‖ ≲[subp] r

structure Reading [Zoom] (b : Hy BackgroundE) (c : Hy (Choir n))
    (Δ : Hy (X → Mat 4 4)) (Z : Hy (Fin d → U))
    (j : Fin 4 → Fin n) (y : Hy (σ → V d)) : Prop where
  lower {S : σ} : S.Nonempty → S ≠ Finset.univ → ‖y S‖ ≺₀[poly] 1
  off (h : ¬∀ i, j i = j 3) : ‖y Finset.univ‖ ≺₀[poly] 1
  diag (a : Fin n) (h : ∀ i, j i = a) (p : Fin d) :
    r * y Finset.univ p -
      c.gain r b a *
      (Complex.I * c.pitch b a * Complex.exp (Complex.I * c.Y b Δ a)).re *
      c.Z b (Z p) (2 * T) a ≲[subp] r ^ (0.2 : ℝ)

class API : Prop where
  residual [Zoom] [Early] {n : ℕ} {b : Hy BackgroundE} {γ : Hy ℕ} {P : Hy ℝ}
      {c : Hy (Choir n)} {h : Hy Cell} :
    Sounding b P c →
    Point γ P h →
    Ev ((op γ h).uncurry = b.L) →
    ∀ (i : Fin 4) (a : Fin n) (x : Hy X), Ev (0.1275 ≤ torRadF (sp x)) →
      NullJet ((clip γ).deval h.scene h.u (c.w i a)).uncurry x
  gain [Zoom] [Early] {n : ℕ} {b : Hy BackgroundE} {P : Hy ℝ} {c : Hy (Choir n)} :
    Sounding b P c → ∀ a : Fin n, c.gain r b a ≐[subp] 1

  compute [Zoom] [Early] {n d : ℕ} {b : Hy BackgroundE} {γ : Hy ℕ} {P : Hy ℝ}
      {c : Hy (Choir n)} {base h : Hy Cell} {Δ : Hy (X → Mat 4 4)}
      {Z z : Hy (Fin d → U)} {j : Fin 4 → Fin n}
      {v : Hy (σ → U)} {y : Hy (σ → V d)} :
    Sounding b P c →
    Tune b γ P base h Δ →
    (∀ p : Fin d, Tracks P (Z p) (z p)) →
    Sound γ P base h (c.waves j) z v y →
    Reading b c Δ Z j y

end Cross

/-!
## Readings for the crossing test

We permit scaling of both target readings, independently and with
different choices for each quartet.
-/

namespace Slots

open Stabilization.Cross

/-- First variation of the principal symbol. -/
def delta (B : BackgroundE) (v : U) (x : V 4) : Mat 4 4 :=
  fderiv ℝ psym (B.u x) (v.uncurry x)

structure Echo [Zoom] {m d : ℕ} (B : Hy BackgroundE) (c : Hy (Choir m))
    (lin dual : Hy (Fin d → U))
    (Y Z : Hy (V d)) (quad : Bool) : Prop where
  pitch (a : Fin m) : Ev (c.pitch B a = if quad then Complex.I else 1)
  reads (a : Fin m) :
    ∃ s t : Hy ℝ, s ≐[mac] 1 ∧ t ≐[mac] 1 ∧
      (∀ p : Fin d, c.Y B (delta B (lin p)) a - s * Y p ≺₀[mac] 1) ∧
      (∀ p : Fin d, c.Z B (dual p) (2 * T) a - t * Z p ≺₀[mac] 1)

end Slots

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
