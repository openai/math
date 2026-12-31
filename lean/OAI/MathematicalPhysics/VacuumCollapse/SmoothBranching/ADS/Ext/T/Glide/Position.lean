module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.More
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt

/-!
# The layout and bounds of the spine

`Spine.Position`:
The pitch extends globally. It increases towards the active side, so
increases outward for main and inward for private gliders. At the
center and in the far exterior it is clipped. On the annulus it
indexes a family of loops in the meridian coordinates of `Belt`.

`Spine.Slim`:
More quantitative bounds through low integer orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.Cart Stage

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom]

def length2 (z : KV 2) : K := (dotProduct z z).sqrt
def circle (t : K) : KV 2 := vec2 t.cos t.sin
def tangent (t : K) : KV 2 := vec2 (-t.sin) t.cos

namespace Spine

variable (b : Spine K) (a : Belt)

/-- Position of the loop. -/
def pose (p t : K) : KV 2 := a.find (b.chart (vec4 0 0 p t))

def poseP (p t : K) : KV 2 := difZ (b.pose a · t) p 1
def poseT (p t : K) : KV 2 := difZ (b.pose a p) t 1

/-- Geometric placement of the spine. -/
structure Position : Prop where
  len : b.len = a.len
  orient : b.orient = if a.lane = .main then -1 else 1
  depth : b.a = if a.lane = .main then a.mag.pow (1.9 * hVal) else 1
  near : b.near = a.mag.h ^ 4

  chart {q} : q ∈ b.band →
    b.chart q = a.send (q 0) (q 1) (b.pose a (q 2) (q 3))
  jac {q} : q ∈ b.band → ∀ i j, 2 ≤ j → |Glide.jac b.chart q i j| ≤ 3 * b.len
  box {p} (t) : b.Wide p → b.pose a p t ∈ a.box
  pose {p} (t) : b.Wide p → size (b.pose a p t - circle t) ≤ 0.00001
  poseP {p} (t) : b.Wide p →
    size (b.poseP a p t + b.orient • circle t) ≤ 0.00001
  poseT {p} (t) : b.Wide p → size (b.poseT a p t - tangent t) ≤ 0.00001

  center (t y) {z} : length2 z ≤ 0.9 →
    1.25 * b.wide ≤ b.orient * (b.pitch (a.send t y z) - b.p₀)
  exterior {X} :
    -(1.25 * b.wide) ≤ b.orient * (b.pitch X - b.p₀) →
    length2 (a.find X) < 1.1 ∧
    (∃ t y, a.send t y (a.find X) = X) ∧
    (a.lane = .main →
      K.real Loop.xmin < a.find X 0 ∧ a.find X 0 < K.real Loop.xmax)
  vertical (h : a.lane ≠ .main) {X Y} :
    AxK.srad X = AxK.srad Y → |Y 3| ≤ |X 3| → b.pitch X ≤ b.pitch Y
  radius {t y z} : size z ≤ 4 → a.send t y z ∈ b.tube → |length2 z - 1| ≤ 0.001
  gradient {t y z} : size z ≤ 4 → a.send t y z ∈ b.tube →
    ∀ i, |difZ (b.pitch ∘ a.send t y) z (Pi.single i 1) + b.orient * z i| ≤ 0.001

end Spine

/-! ## Absolute bounds -/

def Between (C x : K) : Prop := 1 / C ≤ x ∧ x ≤ C

section

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Bound through order k on a specified region. Here we start at
positive order (e.g. we may have coordinates involving a shift). -/
def DerBound (k : ℕ) (u : K) (D : Set A) (f : A → B) : Prop :=
  ∀ x ∈ D, ∀ n : ℕ, 0 < n → n ≤ k →
    ∀ v : Fin n → A, (∀ i, size (v i) ≤ 1) → size (iterZ n f x v) ≤ u

end

def minor (m : Magnitude) : K := m.pow (s 290)
def major (m : Magnitude) : K := m.pow (-(s 600 : ℝ))

/-- Limitedness bounds for the half circuit test. -/
structure PlaneBound (C : K) (p : J.Plane) : Prop where
  A (t) : Between C (p.A t)
  B (t) : |p.B t| ≤ C
  ξ (t) : Between C (p.ξ t)
  ρ (t) : Between C (p.ρ t)
  A' (t) : |difZ p.A t 1| ≤ C
  ξ' (t) : |difZ p.ξ t 1| ≤ C
  ρ' (t) : |difZ p.ρ t 1| ≤ C
  W {t} : |t| ≤ 8 → |p.W t| ≤ C
  W' (t) : |difZ p.W t 1| ≤ C

namespace Spine

variable (b : Spine K) (m : Magnitude)

/-- Bounds for the relay. C intended as an ordinary large constant. -/
structure Slim (C : K) : Prop where
  constant : 1 ≤ C
  p₀ : |b.p₀| ≤ C
  wide : Between C b.wide
  ut : Between C (b.ut * m.h / b.len)
  uz : Between C (b.uz * m.h / b.len)
  vz : Between C (b.vz / m.h / b.len)
  vel_t {q} : q ∈ b.band → Between C (b.vel q 0 * m.h / b.len)
  vel_z {q} : q ∈ b.band → Between C (b.vel q 1 * m.h / b.len)
  slope {q} : q ∈ b.band → |3 * b.vel q 1 / (b.vel q 0 / b.red) - 1| ≤ 0.01
  vel {q} : q ∈ b.band → size (b.vel q) ≤ C

  cart {x} : x ∈ b.tube → ∀ n : ℕ, n ≤ 2 →
    ∀ v : Fin n → KV 4, (∀ i, size (v i) ≤ 1) →
      (b.len / m.h)^n * size (iterZ n b.gCart x v) ≤ C
  inv {x} : x ∈ b.tube → size ((b.gCart x)⁻¹) ≤ C

  plane {p} : b.Quiet p → PlaneBound C (b.plane p)

  der_cart : DerBound 3 (major m) b.tube b.gCart
  der_pitch : DerBound 3 (major m) b.tube b.pitch
  der_chart : DerBound 3 (major m) b.band b.chart
  der_vel : DerBound 3 (major m) b.band b.vel
  der_gauss : DerBound 1 (major m) b.gdom (Function.uncurry b.gauss)

end Spine

namespace Ann

/-- Some further, cruder, bounds in terms of a single number M. -/
structure Coarse (b : Ann K) (M : K) : Prop where
  len : Between M b.len
  a : Between M b.a
  wide : Between M b.wide
  near : Between M b.near
  quiet : Between M b.quiet
  door : Between M b.door
  offR : Between M b.offR
  offL : Between M b.offL
  ut : Between M b.ut
  uz : Between M b.uz
  vz : Between M b.vz

end Ann

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
