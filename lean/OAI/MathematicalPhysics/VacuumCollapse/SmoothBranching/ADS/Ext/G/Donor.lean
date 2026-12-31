module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorGift

/-!
# The matched exterior: optical donor

The donee (in the compact construction) needs to build optical charts
that continue through to actual solutions. Here we specify additional
real data coming from the global solution, solving the photon equation
where this is needed. See also the sharp controls of the model charts
(`Orb`, `Tor`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

class Donor [Request] [Design] [Block] where
  raw : Hy (Testament ℝ)

namespace Donor

variable [Request] [Design] [Block]

/-- Regularity region of the homogeneous extension. -/
def cone {α : Type} [LT α] [Zero α] : Set (TS α) :=
  {z | z.2.2 0 < 0}

structure Clean (t : Ticks ℝ) (F : TS ℝ → ℝ) : Prop where
  smooth : ∀ z ∈ cone, ContDiffAt ℝ ∞ F z
  hom : ∀ z ∈ cone, ∀ q : ℝ, 0 < q → F (z.1, z.2.1, q • z.2.2) = q * F z
  time : ∀ z ∈ cone, F (z.1 + t.period / t.m, z.2) = F z
  angle : ∀ z ∈ cone, F (z.1, z.2.1 + vec3 (2 * Real.pi) 0 0, z.2.2) = F z

variable [Outer]

structure Good [UIdx] (t : Testament ℝ) : Prop where
  ticks : t.GoodR
  mass : t.mass = Outer.mass
  period : t.period = Outer.period
  rate : t.rate = Outer.rate
  spin : t.spin = Outer.spin
  beats : t.beats = Outer.beats
  short : t.step = Outer.short
  angle : t.yaw * Real.pi = Outer.angle
  scale : t.scale = photonWidth
  size : t.m = m
  gap : t.gap = Outer.clearance
  boost : ContDiff ℝ ∞ t.boost
  freq : ContDiff ℝ ∞ t.freq
  repeat_freq (p : ℝ × ℝ) : t.freq (p.1 + t.period / t.m, p.2) = t.freq p
  clean_A : Clean t.toTicks t.AR
  clean_Q : Clean t.toTicks t.QR
  normal : ∀ z ∈ cone, z.foot = z → t.QR z = 0 ∧ fderiv ℝ t.QR z = 0
  kl : ∀ z ∈ t.BandR 1, t.seatR z ∈ t.LaneR 1 →
    t.klR Outer.g t.AR t.QR z = 0

variable [Tor.Actual] [Keel] [Donor]

open Tor.Actual in
class OK : Prop where
  good : Ev (Good raw)
  ticks : Reads pact.data raw.data
  boost : Matches pact.boost raw.boost
  freq : Matches pact.freq raw.freq
  A : ModelsOn pact.A raw.AR cone
  Q : ModelsOn pact.Q raw.QR cone
  tame_A : TameZ raw.AR (cone : Set (TS K))
  tame_Q : TameZ raw.QR (cone : Set (TS K))

  short : pact.step = Keel.short
  angle : pact.yaw * K.pi = Keel.angle
  beats : pact.beats = Keel.beats
  kl : ∀ z ∈ pact.Band 1, pact.seat z ∈ pact.Lane 1 →
    pact.kl Keel.g pact.A pact.Q z = 0

end Donor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
