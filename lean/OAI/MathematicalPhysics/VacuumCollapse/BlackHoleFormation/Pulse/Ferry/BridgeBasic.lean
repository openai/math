module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stage

/-!
# From the pulse to the auxiliary spacetime: coordinates

Ingoing affine coordinates (chart P) and the global late Kerr coordinates (chart F)
are particularly simple to relate. The compact part of the ingoing evolution
gives P across the Cauchy horizon and up to a seam (the time-zero slice in F).
Still using P we track through this evolution one whole null front without caustics,
the regular Cauchy horizon of the collapsing interior; the part we need to *retain*
lies outside this front. At the far end of this seam nothing is cut off until we
reach future null infinity in F.

The later gluing uses closed sets and two-sided margins throughout, including around
the front and the seam. This file is coordinate data only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Kerr

/-- Concrete-coordinate data for a piece from the first pulse out through the
closed Kerr cylinder.

* P chart: incoming coordinates `(v,x,n)` (AP wherever truly used as
  ingoing gauge; here extended everywhere, not necessarily in that gauge).
* F chart: late coordinates `(t,x,n)`.
* Both use `polar` and at positive x overlap via `toF`, inverse `toP`.
* Unphysical metrics in these charts are `hP`, `hF`. To recover physical
  metric divide by `(x/R)^2`.
-/
structure Ferry where
  hP : Lor (flat 4)
  hF : Lor (flat 4)
  R : ℝ
  toF : V 4 → V 4
  toP : V 4 → V 4
  v0 : ℝ -- bottom seam time in P
  height : ℝ → V 3 → ℝ -- front in P
  f : V 3 → ℝ -- edge in F
  addr : V 3 → V 3 -- which generator on bottom seam (F angles → P angles)
  label : V 4 → V 3 -- AP angle of foot, extended away from front
  ray : V 3 → ℝ → V 4 -- generator segment in P
  Kmax : ℝ -- bound for Kretschmann on pre-cylinder early piece

namespace Ferry

/-- Full late cylinder, in F coordinates. -/
def deck : Set (V 4) := {z | 0 ≤ z 0 ∧ x z ∈ Icc 0 wallX}

def face : Set (V 4) := {z | x z = 0}

def strip : Set (V 4) := {z | x z ∈ Ioo 0 0.6}

variable (b : Ferry)

/-- Positive on retained side. -/
def lag (z : V 4) := b.height (z 0) (ang z) - x z

def below (z : V 4) := x z = 0 ∨ b.toF z 0 ≤ 0

/-- Early closed set in the P chart. Includes past Scri. -/
def earlyP : Set (V 4) :=
  {z | b.v0 ≤ z 0 ∧ x z ∈ Ico 0 0.6 ∧ 0 ≤ b.lag z ∧ b.below z}

/-- Also include points of the deck (x>0). -/
def allP := b.earlyP ∪ {z ∈ strip | b.toF z ∈ deck}

/-- Early closed set in the F chart. Includes early future Scri. -/
def earlyF : Set (V 4) :=
  {z | z 0 ≤ 0 ∧ (x z = 0 ∨ (z ∈ strip ∧ b.toP z ∈ b.earlyP))}

def allF := b.earlyF ∪ deck

def minus : Set (V 4) := {z | b.v0 ≤ z 0 ∧ x z = 0}

/-- Cauchy horizon piece including edges at the two seams. -/
def ch : Set (V 4) := {z ∈ b.earlyP | b.lag z = 0}

/-- Bottom in P, including the edge. -/
def bottom : Set (V 4) :=
  {z | z 0 = b.v0 ∧ x z < 2 ∧ x z ∈ Icc 0 (b.height b.v0 (ang z))}

/-- Retained side (with edge) on time-zero section of deck. -/
def top : Set (V 4) := {z ∈ deck | z 0 = 0 ∧ x z ≤ b.f (ang z)}

def topCH : Set (V 4) := {z ∈ deck | z 0 = 0 ∧ x z = b.f (ang z)}

def joint (n : V 3) := polar b.v0 (b.height b.v0 n) n

/-- Inward radial direction in either chart. -/
def inward (z : V 4) := tx 0 (-ang z)

def nr : Set (V 3) := {n | rad n = 1}

/-- Change of coordinates on positive x. -/
structure Change : Prop where
  toF_cd {p} : p ∈ strip → ContDiffAt ℝ ∞ b.toF p
  toP_cd {p} : p ∈ strip → ContDiffAt ℝ ∞ b.toP p
  toF_x {p} : p ∈ strip → x (b.toF p) = x p
  toP_x {p} : p ∈ strip → x (b.toP p) = x p
  toP_toF {p} : p ∈ strip → b.toP (b.toF p) = p
  toF_toP {p} : p ∈ strip → b.toF (b.toP p) = p

/-- The through null rays, indexed by their end angles. -/
structure Guides : Prop where
  lag_cd {z} : z ∈ b.ch → ContDiffAt ℝ 2 b.lag z
  lag_inward {z} : z ∈ b.ch → fderiv ℝ b.lag z (inward z) = -1
  top_inward {z} : z ∈ b.topCH → fderiv ℝ (b.lag ∘ b.toP) z (inward z) < 0

  addr_bij : BijOn b.addr nr nr
  ray_bij : BijOn (Function.uncurry b.ray) (nr ×ˢ Icc 0 1) b.ch
  ray_cd {s n} : s ∈ Icc (0:ℝ) 1 → rad n = 1 →
    ContDiffAt ℝ 2 (Function.uncurry b.ray) (n,s)
  ray_zero {n} : rad n = 1 → b.ray n 0 = b.joint (b.addr n)
  ray_one {n} : rad n = 1 → b.toF (b.ray n 1) = Optics.edgePt b.f n
  ray_v {n s} : rad n = 1 → s ∈ Icc (0:ℝ) 1 → (b.ray n s 0 = b.v0 ↔ s = 0)
  ray_t {n s} : rad n = 1 → s ∈ Icc (0:ℝ) 1 → (b.toF (b.ray n s) 0 = 0 ↔ s = 1)

  label_cd {z} : z ∈ b.ch → ContDiffAt ℝ 2 b.label z
  label_ray {n s} : rad n = 1 → s ∈ Icc (0:ℝ) 1 → b.label (b.ray n s) = b.addr n
  ray_normal {n s} : rad n = 1 → s ∈ Icc (0:ℝ) 1 →
    let z := b.ray n s
    let u := deriv (b.ray n) s
    0 < u 0 ∧ fderiv ℝ b.lag z u = 0 ∧ fderiv ℝ b.label z u = 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v, bil (b.hP.mat z) u v = c * fderiv ℝ b.lag z v

/-- Coordinate conditions. -/
structure Shape : Prop extends b.Change, b.Guides where
  Rpos : 0 < b.R

  -- through top
  earlyF_deck : b.earlyF ∩ deck = b.top
  ch_top {z} : z ∈ deck → (z ∈ b.topCH ↔ z ∈ strip ∧ b.toP z ∈ b.ch)
  edge_val {n} : rad n = 1 → b.f n ∈ Ioo 0 wallX

  -- through bottom
  bottom_sub : b.bottom ⊆ b.earlyP
  bottom_iff {z} : z ∈ b.earlyP → (z ∈ b.bottom ↔ z 0 = b.v0)
  bottom_compact : IsCompact b.bottom
  bottom_val {n} : rad n = 1 → b.height b.v0 n ∈ Ioo 0 0.6
  bottom_inward {z} : z ∈ b.bottom → b.hP.causal z (inward z)
  minus_sub : b.minus ⊆ b.earlyP
  minus_smooth {z} : z ∈ b.minus → ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ b.hP.mat p
  minus_inward {z} : z ∈ b.minus → b.hP.causal z (inward z)

  -- interior boundary
  ch_strip : b.ch ⊆ strip
  ch_compact : IsCompact b.ch
  ray_path {n} : rad n = 1 → b.hP.CausalOn (b.ray n) (Icc 0 1)
  t_advance {z} : z ∈ b.ch → b.toF z 0 = 0 →
    ∀ v, b.hP.causal z v → v ≠ 0 → 0 < fderiv ℝ (fun y => b.toF y 0) z v

/-- Smooth dependence along a parameter segment near the through path.
The coordinates `toP` and `toF` are fixed. No dependence of any manifold is
needed. -/
structure Series (I : Set ℝ) (B : ℝ → Ferry) : Prop where
  stationary {s t} : s ∈ I → t ∈ I →
    (B s).R = (B t).R ∧ (B s).toP = (B t).toP ∧ (B s).toF = (B t).toF ∧
    (B s).v0 = (B t).v0 ∧ (B s).Kmax = (B t).Kmax
  path_cd {s n t} : s ∈ I → rad n = 1 → t ∈ Icc (0:ℝ) 1 →
    ContDiffAt ℝ 2 (fun z : ℝ × V 3 × ℝ => (B z.1).ray z.2.1 z.2.2) (s,n,t)
  h_cd {s z} : s ∈ I → z ∈ (B s).ch →
    ContDiffAt ℝ 2 (fun p : ℝ × V 4 => (B p.1).hP.mat p.2) (s,z)
  lag_cd {s z} : s ∈ I → z ∈ (B s).ch →
    ContDiffAt ℝ 2 (fun p : ℝ × V 4 => (B p.1).lag p.2) (s,z)
  label_cd {s z} : s ∈ I → z ∈ (B s).ch →
    ContDiffAt ℝ 2 (fun p : ℝ × V 4 => (B p.1).label p.2) (s,z)
  inward_near {s z} : s ∈ I → z ∈ (B s).ch →
    ∀ᶠ p : ℝ × V 4 in 𝓝 (s,z), p.1 ∈ I →
      ((B p.1).hP.cone p.2).Good ∧
      (B p.1).hP.causal p.2 (inward p.2) ∧ ∀ w, (B p.1).hP.causal p.2 w → 0 ≤ w 0

end Ferry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
