module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRound

/-!
# Sectors and aperture

Open tests of Xc, used on the Raw family and propagated for calibration
(Xd–g etc.). I chamber with a gentle horizon, vertical rails in a small
tube. Through-rays based at rail points and with directions in the sectors
can be used all the way through a spacelike cap level. The aperture test
requires good directions for *both* types of central cone incidence and
includes the limiting test with past asymptotic labels.

The test for probes near the E pin uses a separate patch of rays with good
label mapping, avoiding the tube.

Directions `n` in the sector rule correspond to **minus** the spatial ray
momentum (normalized). In the tube it doesn't matter whether one uses the
Cartesian or chamber momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Cyl Bichar

/-! ## Sector data, fixed through calibration -/

abbrev Rule := V 3 → V 3 → ℝ

/-- Third axis. The first axis is reserved for poles in I. -/
def axis : V 3 := Pi.single 2 1

structure Base (rho : ℝ) (ok : Rule) (locus : Set (V 3)) : Prop where
  pos : 0 < rho
  small : rho < 0.001
  cont : Continuous (Function.uncurry ok)
  safe : ∀ x, rad x ≤ rho → ∀ n, rad n = 1 →
    0.000001 ≤ rad (n - axis) → 0.000001 ≤ rad (n + axis) → 0 < ok x n
  compact : IsCompact locus
  band : ∀ x ∈ locus, rad x ∈ Icc 0.169 0.171

/-! ## Tests in I, in addition to `Sheet.Arena` -/

/-- Tube vertical and a cone around it are timelike. -/
def WideAt (speed rho : ℝ) (f : Met) : Prop :=
  ∀ z, rad (sp z) ≤ rho →
    ∀ v, rad v ≤ speed → (SmoothBranching.Cone.ofSlice (f z)).time (tx 1 v)

/-- The standard velocity test (speed 0.01). -/
abbrev Wide := WideAt 0.01

/-- Arena shell radius. -/
abbrev R : ℝ := 0.138

/-- Aperture, with optional uniform margin: on a patch of rails,
candidate directions to a given finite receiver or with a given past
label have sector clearance. -/
structure Spread (rho : ℝ) (ok : Rule) (h : Sheet) (f : Met) (δ : ℝ) : Prop where
  finite : ∀ d : ℝ, |d| = 1 → ∀ y ∈ h.recvRegion R d, h.gap y ≤ 0 →
    ∃ x, ∀ x', rad (x' - x) ≤ δ →
      rad x' ∈ Ioo δ (rho - δ) ∧
      ∀ s p, Incidence f R d (tx s x') p y → δ < ok x' (-p) ∧ δ < |y 0 - s|
  infinite : ∀ t θ, rad θ = 1 →
    ∃ x, ∀ x', rad (x' - x) ≤ δ →
      rad x' ∈ Ioo δ (rho - δ) ∧
      ∀ s, |s - t| ≤ 1 → ∀ p, rad p = 1 →
        h.labelAt f s (x', p) t = θ → δ < ok x' (-p)

structure I (rho : ℝ) (ok : Rule) (h : Sheet) (f : Met) : Prop where
  rail : ∀ x, rad x ≤ rho → h.Rail f R x
  outgoing : ∀ z, rad (sp z) ≤ rho → ∀ p y, Incidence f R 1 z p y → h.gap y = 0 →
    rad (angle (sp y) + p) < 0.000001
  incoming : ∀ s x, rad x ≤ rho → ∀ p, rad p = 1 →
    rad (h.label f s (x, p) - p) < 0.000001
  spread : Spread rho ok h f 0

/-! ## Cartesian through-rays -/

/-- Working domain up to and including the cap edge. -/
def stage (cap : ℝ) : Set (V 4) := X ∩ {z | lat z ≤ cut cap}

/-- Tube, in Cartesian coordinates. -/
def tube (rho : ℝ) : Set (V 4) := domI ∩ {z | rad (sp (toI z)) ≤ rho}

/-- Pin zone (same spatial position in I and E coordinates). -/
def zone (locus : Set (V 3)) : Set (V 4) := domI ∩ {z | sp (toI z) ∈ locus}

/-- Physical metric has nearly-round skies in tube. -/
def Round (rho : ℝ) (g : Fabric) : Prop :=
  ∀ z ∈ tube rho, IsRound (met g z) (tx 1 0) (10⁻¹ ^ 10)

/-- Reach cap edge. -/
def Exit (g : Fabric) (cap q : ℝ) (e : Phase) : Prop :=
  ∃ t, q < t ∧ Through (met g) (stage cap) q e t ∧
    lat (tx t (ray (met g) q e t).1) = cut cap

/-- Admissible sector vertex and direction. -/
structure Allowed (rho : ℝ) (ok : Rule) (q : ℝ) (e : Phase) : Prop where
  mem : tx q e.1 ∈ tube rho
  ne : e.2 ≠ 0
  score : 0 ≤ ok (sp (toI (tx q e.1))) (-dir e.2)

/-- All admissible rays exit to future, no conjugacy, injection,
avoiding pin zone along the way. -/
structure Cone (rho : ℝ) (ok : Rule) (locus : Set (V 3)) (cap : ℝ) (g : Fabric) : Prop where
  exit {q : ℝ} {e : Phase} : Allowed rho ok q e → Exit g cap q e
  lens {q : ℝ} {e : Phase} : Allowed rho ok q e →
    ∀ {t}, q < t → Through (met g) (stage cap) q e t → Lens (met g) q e t
  avoids {q : ℝ} {e : Phase} : Allowed rho ok q e →
    ∀ {t}, q ≤ t → Through (met g) (stage cap) q e t →
      tx t (ray (met g) q e t).1 ∉ zone locus
  inj {q : ℝ} {e e' : Phase} : Allowed rho ok q e → Allowed rho ok q e' → e.1 = e'.1 →
    ∀ {t}, q < t → Through (met g) (stage cap) q e t → Through (met g) (stage cap) q e' t →
      (ray (met g) q e t).1 = (ray (met g) q e' t).1 → dir e.2 = dir e'.2

/-! ## Test for pin probes -/

/-- Inner chart, time in chamber to physical slice. -/
def slice (s : ℝ) : ℝ := -Real.exp (-s)

/-- Physical phase to chamber at chamber time s, inner chart. -/
def inPhase (s : ℝ) (e : Phase) : Phase :=
  (Real.exp s • e.1, Real.exp (-s) • e.2)

/-- Physical ray to an inner chart slice. -/
def enter (g : Fabric) (s q : ℝ) (e : Phase) : Phase :=
  inPhase s (ray (met g) q e (slice s))

/-- Test on a single ray from the pin zone. s witnesses past
entrance into the inner chart. Here f is to represent `gi g`. -/
structure Probe (rho cap : ℝ) (g : Fabric) (h : Sheet) (f : Met) (s q : ℝ) (e : Phase) : Prop where
  exit : Exit g cap q e
  lens : ∀ {t}, t ≠ q → Through (met g) (stage cap) q e t → Lens (met g) q e t
  avoids : ∀ {t}, Through (met g) (stage cap) q e t →
    tx t (ray (met g) q e t).1 ∉ tube rho
  past : slice s < q
  through : Through (met g) (stage cap) q e (slice s)
  small : rad (enter g s q e).1 < 0.114
  rank : ∀ v : V 3, e.2 ⬝ᵥ v = 0 →
    fderiv ℝ (h.label f s ∘ enter g s q) e (0, v) = 0 → v = 0

/-- Probe available at every event in the pin zone. -/
def Pin (rho : ℝ) (locus : Set (V 3)) (cap : ℝ) (g : Fabric) (h : Sheet) (f : Met) : Prop :=
  ∀ z ∈ zone locus, ∃ s p, Probe rho cap g h f s (z 0) (sp z, p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector
