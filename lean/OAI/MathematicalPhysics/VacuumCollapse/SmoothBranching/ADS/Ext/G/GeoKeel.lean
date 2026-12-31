module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Outer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAurora
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Seat

/-!
# The matched exterior: metric and screw

Interface at a block (part of ADS exterior matching).

We have:

* A compactified periodic metric (`Outer`). It is a solution above a
  small round radius.
* Its model at block scale (`Keel`). Near the compact object the
  model compares favorably with the stationary pilot. Crucially it
  has also the **short** screw symmetry there.

Body chart and time increases towards the future, everywhere here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc AxK Ultra Screen
open scoped Matrix ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design]

namespace Outer

def clearance [Block] [UIdx] : ℝ :=
  d ^ Aurora.width

def sill [Block] [UIdx] : ℝ := 3 + 11 * clearance

/-- Integer condition on the short screw and the physical period. -/
def Closes (beats angle short period : ℝ) : Prop :=
  (∃ n : ℤ, beats = n) ∧ 2 ≤ beats ∧
    (∃ n : ℤ, beats * angle = n * (2 * Real.pi)) ∧
    period = beats * short

variable [Scene] [Outer]

/-- Physical in compact variables and compact units. -/
def core [Ultra.UIdx] (x : V 4) : Mat 4 4 :=
  Canvas.phys 1 g (m • x)

end Outer

variable [Block]

/-- Model. -/
class Keel where
  g : KV 4 → KMat 4 4
  short : K
  angle : K
  beats : K

namespace Keel

abbrev size : K := mon (s 800)

/-- Region for station comparison. -/
def reach : Set (KV 4) :=
  {x | 3 + 10 * Aurora.gap ≤ srad x ∧ srad x ≤ mon (-(s 445 : ℝ))}

/-- Moves for analytic-width testing in compact variables. -/
def path (x : KV 4) (a : K × K × KV 3) : KV 4 :=
  shiftT a.1 (rot a.2.1 x) + ktx 0 a.2.2

def moves : Set (K × K × KV 3) :=
  {a | High (c 190) (size * a.1) ∧ High (s 260) a.2.1 ∧ High Aurora.width a.2.2}

variable [Keel]

def core (x : KV 4) : KMat 4 4 :=
  let p := size • x
  ((K.cos (srad p))^2)⁻¹ • g p

def screw (j : K) (x : KV 4) : KV 4 :=
  shiftT (j * short / size) (rot (j * angle) x)

end Keel

class OuterBeforeAPI [Aurora] [Beacon] [Wave.Seat] [Outer] [Keel] : Prop where
  mass : Ev (Outer.mass = Aurora.mass)
  closes : Ev (Outer.Closes Outer.beats Outer.angle Outer.short Outer.period)
  short_range : Ev (Outer.short ∈ Set.Icc 3 4)
  period : Ev (∀ x, Outer.g (x + tx Outer.period 0) = Outer.g x)
  smooth : Ev (ContDiff ℝ ∞ Outer.g)
  solution : Ev (∀ x, m * Outer.sill ≤ rad (sp x) → rad (sp x) ≤ Real.pi/2 →
    Canvas.Solution 1 ∞ Outer.g x)

  short : Reads Keel.short Outer.short
  angle : Reads Keel.angle Outer.angle
  beats : Reads Keel.beats Outer.beats
  seat : Price (0.8 * s 800) (Keel.short - Wave.Seat.t)
  yaw : Price (0.436 * s 600) Keel.angle
  frugal : ExactPrice (-((s 800 : ℝ) * s 220)) Keel.beats

  models : ModelsOn Keel.g Outer.g Set.univ
  tame : TameZ Outer.g (Set.univ : Set (KV 4))
  core_models : ModelsOn Keel.core Outer.core Keel.reach
  core_tame : TameZ Outer.core Keel.reach
  screw : ∀ x ∈ Keel.reach, srad x ≤ 5 → ∀ j, IntK j →
    Keel.core (Keel.screw j x) =
      rotM (j * Keel.angle) * Keel.core x * (rotM (j * Keel.angle))ᵀ
  hol : ∀ x ∈ Keel.reach, srad x ≤ 5 →
    Hol (fun a => Keel.core (Keel.path x a)) Keel.moves
  near : ∀ x ∈ Keel.reach, ∀ n ≤ s 210, ∀ v : Fin n → KV 4, Price 0 v →
    Price (1.99 * s 800) (iterZ n (Keel.core - Beacon.pilot.g) x v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
