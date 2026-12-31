module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstListen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion

-- internal

/-!
# Linear frame memory (EPacket, frame)

Only the weight-through-zero frame is stored; the higher weights in the
manuscript are bypassed using a short-flight injection with additional
epoch-computable reset symbol. `carry` and `addDrive` implement
the frame ODE in this convention: a linear ODE on the low projection
about the aligned host geometry, driven by metric variation read via
the retarded kernel, and scalar scale change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

section

open Source ER

/-- Frame matching error, as a function of a metric derivative tape. -/
public noncomputable def frameError [Epoch]
    (b : Tape (Fin 4) (Ten ℝ) (cfg.N+2)) (z w : Frame cfg) : Frame cfg := /-impl-/
  z.action (frameVelTape (fun i => unpack (b ⟨i.1, i.2.trans (Nat.le_succ _)⟩)) rates z - w)

end

@[expose] public section
noncomputable section

open Source ER

variable [Epoch]

/-- Extend a linear map on the geometric component by the identity on the scalar. -/
def FVec.extend (A : Low cfg →L[ℝ] Low cfg) : FVec →L[ℝ] FVec :=
  coords.symm.toLinearMap.toContinuousLinearMap.comp <|
    (A.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp coords.toLinearMap.toContinuousLinearMap

section
variable [Cur]

/-- Full frame generator. -/
def gear (t : ℝ) : Frame cfg →L[ℝ] Frame cfg :=
  (uframe t).coeff (tensor gHost) rates t

/-- Closes on the low projection by the triangularity of the full gear. -/
def lowGear (t : ℝ) : Low cfg →L[ℝ] Low cfg :=
  projectL.comp ((gear t).comp injectLowL)

/-- Time-`t` point on the distinguished ray. -/
def axle (t : ℝ) : X 4 := (uframe t).1.event t

/-- Effect on (low) matching error of varying the metric at fixed frame.
E.g., in `torque`, applied to a metric-variation tape. -/
def winder (t : ℝ) : Tape (Fin 4) (Ten ℝ) (cfg.N+2) →L[ℝ] Low cfg :=
  projectL.comp (fderiv ℝ (fun b => frameError b (uframe t) (deriv uframe t))
    (tape (cfg.N+2) gHost (axle t)))

def torque (h : TenF) (t : ℝ) : Low cfg :=
  winder t (tape (cfg.N+2) h (axle t))

/-- Low propagator. -/
def belt := Ode.prop lowGear

/-- Accumulated geometric drive on an epoch. -/
def sendTorque (f : ℝ → Low cfg) (i : ℤ) : Low cfg :=
  ∫ t in (earlyTime (i - 1))..(earlyTime i), belt t (earlyTime i) (f t)

end

/-- Homogeneous frame propagation (argument = difference of epoch indices). -/
def carry : ℋ (ℤ → (FVec →L[ℝ] FVec)) :=
  fun j => FVec.extend (belt (earlyTime 0) (earlyTime j))

/-- Integrated frame drive from the previous to the given epoch.
Arguments: cylinder metric variation, scale message, epoch index. -/
def addDrive : ℋ (ER.TenF → (ℤ → ℝ) → ℤ → FVec) :=
  fun h M i =>
    FVec.mk (sendTorque (torque (packetRead h)) i) (M (i - 1))

/-- Epoch residual: new frame minus its prediction by propagation from the old one. -/
def frameJump : ℋ (ER.TenF → (ℤ → FVec) → (ℤ → ℝ) → ℤ → FVec) :=
  fun h F M i => F i - carry 1 (F (i-1)) - addDrive h M i

@[simp] theorem carry_scalar [Cur] (i : ℤ) (x : FVec) :
    carry i x .scalar = x .scalar := rfl

@[simp] theorem addDrive_scalar [Cur] (h : TenF) (M : ℤ → ℝ) (i : ℤ) :
    addDrive h M i .scalar = M (i - 1) := rfl

/-- Effective memory propagation laws, with a standard constant `C`.
(See `MemoryAPI` for the `Usually` statement.) -/
structure Gear [Cur] (C : ℝ) : Prop where
  one : 1 ≤ C
  wind_reg : Continuous winder
  wind_periodic : Function.Periodic winder Δ
  wind_bound (t : ℝ) : ‖winder t‖ ≤ C
  reg : Continuous gear
  matrix (t : ℝ) : ∃ P, FrameMatrix rates P (gear t)
  bound (t : ℝ) : ‖gear t‖ ≤ C
  intertwine (t : ℝ) (x : Frame cfg) : project (gear t x) = lowGear t (project x)
  lowReg : Continuous lowGear
  belt_shift (i : ℤ) (s t : ℝ) : belt (s + mark i) (t + mark i) = belt s t
  belt_bound (s t : ℝ) : ‖belt s t‖ ≤ C * Real.exp (2 * κ * |t - s|)
  carry_coord (i j : ℤ) (x : FVec) :
    (carry (j - i) x).low = belt (earlyTime i) (earlyTime j) x.low
  carry_zero (x : FVec) : carry 0 x = x
  carry_add (i j : ℤ) (x : FVec) : carry (i + j) x = carry i (carry j x)
  carry_bound (i : ℤ) : ‖carry i‖ ≤ C * Real.exp (2 * κ * |mark i|)
  carry_batch (i : ℤ) : |i| ≤ 100 * B → ‖carry i‖ ≤ K.val ^ (0.001 : ℝ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
