module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial

/-!
# Geometry needed to hear signals in a layer

For the creased branch, through the intersection of the chamber with
the future cap. See `Host.Layer`.

* The part with strictly negative cap time lies over a closed slab
  in expanding coordinates.
* Slab points map into the layer (through an enlarged stop) if and
  only if they are not under the floor. Thus any causal curve in
  the slab starting in the layer remains in it.
* From radius 0.135 to the enlarged stop we have finer coordinates:
  chamber radius decreases radially in seam coordinates, cap time
  zero corresponds exactly to final slab time, and the optical
  label prescribed at the seam measures the radial gap.
* Markings at the bottom correspond by radial inversion as on the
  panel.

This interface with cuts allows the signaling and bridge constructions
to operate in just the two charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

set_option autoImplicit false

@[expose] public section

noncomputable section

open World Host Filter Set
open scoped Topology ContDiff

/-- Expanding chart, with coordinates for the layer. -/
structure Bay where
  ge : V 4 → Mat 4 4
  /-- Seam time in the expanding chamber -/
  T : ℝ
  /-- Anchor section radius -/
  H : V 3 → ℝ
  /-- Cap to chamber -/
  e : V 4 → V 4
  /-- Chamber to cap -/
  i : V 4 → V 4

namespace Bay

variable (b : Bay)

def slab := {u : V 4 | u 0 ∈ Icc 0 b.T ∧ rad (sp u) ∈ Icc rim 0.188}

def r (p : V 4) := rad (sp (b.e p))

def g (p : V 4) := b.r p - b.H (angle (sp (b.e p)))

/-- Geometry, not involving cap extensions. `x` is the marking in the kite. -/
structure Sound (k : ℕ) (L : Layer) (x : V 3 ≃ₜ V 3)
    (α : V 3 → ℝ) (a : ℝ) : Prop where
  aperture : a ∈ Ioo 0 0.0001
  time : 0 < b.T
  section_range (θ) : rad θ = 1 → b.H θ ∈ Ioo 0.136 0.183

  -- Coordinates
  cdi4 {u} : u ∈ b.slab → ContDiffAt ℝ 4 b.i u
  ei {u} : u ∈ b.slab → b.e ∘ b.i =ᶠ[𝓝 u] id
  cde4 {p} : p ∈ L.U → ContDiffAt ℝ 4 b.e p
  ie_germ {p} : p ∈ L.U → b.i ∘ b.e =ᶠ[𝓝 p] id
  cone_germ {p} : p ∈ L.U → b.e p ∈ b.slab → ∀ᶠ q in 𝓝 p,
    Cone.ofSlice (L.g q) =
      ((Cone.ofSlice (b.ge (b.e q))).pull (jacmat b.e q)).scale (Real.exp (2 * b.e q 0))

  -- Shape
  floor {u} : u ∈ b.slab → (b.i u ∈ L.U ↔ 0 ≤ L.floorTime (b.i u))
  slab_seam {u} : u ∈ b.slab → b.i u 0 = 0 → u 0 = b.T
  early {p} : p ∈ L.U → p 0 < 0 → b.e p ∈ b.slab ∧ b.e p 0 < b.T
  high {p} : p ∈ L.U → 0.135 ≤ b.r p → b.e p ∈ b.slab
  χ {p} : p ∈ L.U → b.r p < 0.188 → 0 < L.χ p
  ann {p} : p ∈ L.U → sp p ≠ 0

  -- Radius
  cd_r {p} : p ∈ L.U → ContDiffAt ℝ k b.r p
  cd_g {p} : p ∈ L.U → ContDiffAt ℝ k b.g p
  inward {p} : p ∈ L.U → 0.135 ≤ b.r p →
    fderiv ℝ b.r p (tx 0 (sp p)) < 0 ∧ fderiv ℝ b.g p (tx 0 (sp p)) < 0
  stop {p} : p ∈ L.U → b.r p ∈ Icc 0.1874 0.1876 →
    (Cone.ofSlice (L.g p)).temporal (fun j => pd j b.r p)

  -- Seam marker
  precise {y : V 3} : tx 0 y ∈ L.U → 0.135 ≤ b.r (tx 0 y) →
    α =ᶠ[𝓝 y] (fun w => a / 2 - b.g (tx 0 w))
  low {y : V 3} : tx 0 y ∈ L.U → b.r (tx 0 y) < 0.135 → a < α y
  outer {y : V 3} : L.D < rad y → a < α y
  internal : 0 ≤ L.D

  -- Floor
  top {w} : rad w ∈ Icc (radiusAt (1 / 20)) 0.188 →
    b.i (tx 0 w) ∈ L.U ∧ b.i (tx 0 w) = L.base (x (Panel.invert w))
  front {z} : L.base (x z) ∈ L.U → -1 ≤ radClock z → b.r (L.base (x z)) < 0.135
  base {y : V 3} : L.base y ∈ L.U → 0.135 ≤ b.r (L.base y) →
    b.e (L.base y) 0 = 0 ∧ ∀ᶠ w in 𝓝 y, L.b w = L.b y
  radial {z} : L.base (x z) ∈ L.U → 0.135 ≤ b.r (L.base (x z)) →
    fderiv ℝ (b.r ∘ L.base ∘ x) z z < 0

variable {b} {L : Layer} {k k' : ℕ} {x : V 3 ≃ₜ V 3} {α : V 3 → ℝ} {a : ℝ}

lemma Sound.of_le (s : b.Sound k L x α a) (hk : k' ≤ k) :
    b.Sound k' L x α a :=
  { s with
    cd_r := fun hp => (s.cd_r hp).of_le (by exact_mod_cast hk)
    cd_g := fun hp => (s.cd_g hp).of_le (by exact_mod_cast hk) }

variable (s : b.Sound k L x α a)
include s

lemma Sound.cdi {u} (hu : u ∈ b.slab) : ContDiffAt ℝ 1 b.i u :=
  (s.cdi4 hu).of_le (by decide)

lemma Sound.cde {p} (hp : p ∈ L.U) : ContDiffAt ℝ 1 b.e p :=
  (s.cde4 hp).of_le (by decide)

lemma Sound.ie {p} (hp : p ∈ L.U) : b.i (b.e p) = p :=
  (s.ie_germ hp).eq_of_nhds

lemma Sound.cone {p} (hp : p ∈ L.U) (he : b.e p ∈ b.slab) :
    ∃ c : ℝ, 0 < c ∧ Cone.ofSlice (L.g p) =
      ((Cone.ofSlice (b.ge (b.e p))).pull (jacmat b.e p)).scale c :=
  ⟨_, Real.exp_pos _, (s.cone_germ hp he).self_of_nhds⟩

end Bay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon
