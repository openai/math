module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Incidence.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Lattice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusKnot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.PassCover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# Geometry for activation

Cf. ADS breact (running activation passes on an approximation at the
current stage, with the new year already present).

In a pass we open a rank (here: of "pens", with three clocks each). The
pens help to absorb errors and thereby improve the solution, particularly
on some spacetime footprints. We then peel them off. We'd like:

* footprints compatible with launching the corrections;
* very controlled outward leakage (the footprints should in particular
  be tolerant of certain nonlocal operations);
* precise angular illumination out to peeled accuracy; we allow outages
  where an incidence-repair scheme has a certificate;
* reservation regions (even exact quiet where needed).

This file sets the stage and formulates the hypotheses on such placement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Silo Set

variable [Zoom]

/-- One cell on the shelf, at every spectator. -/
structure Actor where
  gear : Stave.Gear
  stave : K → Stave K
  mast : K → Mast
  glass : K → Pen.Glass K
  /-- The point `x` can read from `y`. -/
  roll : K → K4 → K4 → Prop

/-- Geography supplements the solver data (the fields `V`, `W` are spatial
scores for the current and next years). -/
structure Geography where
  hall : Hall K
  X : K
  V : ℤ → K → K4 → K
  W : ℤ → K → K4 → K
  /-- Slightly enlarged current-year footprints. -/
  rim : Year.Rank → ℝ → K → Set K4
  plan : Year.Rank → Incidence.Plan

structure Scene [Request] [Design] [Forecast] extends Geography where
  y : Year
  group : Credit.Lattice
  nom : K → K4 → KMat 4 4
  active : Finset Year.Cell
  ahead : Finset Year.Cell
  now : Year.Cell → Actor
  next : Year.Cell → Actor

/-- Footprint. Frozen up to the standard part so we can recover or
compare on the very same set. -/
def patch (f : K → K4 → K) (h : ℝ) (v : K) : Set K4 :=
  { x | ∀ t : ℝ, t < h → K.real t ≤ f v x }

theorem patch_anti (f : K → K4 → K) {h h' : ℝ} (he : h ≤ h') (v : K) :
    patch f h' v ⊆ patch f h v :=
  fun _ hx t ht => hx t (ht.trans_le he)

namespace Geography
variable (g : Geography)

abbrev core (j : ℤ) := patch (g.V j)

abbrev shoal (j : ℤ) := patch (g.W j)

def scan [Request] [Design] (θ : ℝ) : Set K4 :=
  { x | g.hall.Scan g.X (K.real θ) x }

def cone (θ : ℝ) (z : Plate.Pt K) : Prop :=
  g.hall.Cone (g.hall.coneWidth g.X (K.real θ)) z.1 z.2

end Geography

/-! ## Spatial scores and stability -/

def shift (t θ : K) (x : K4) : K4 :=
  AxK.rot θ x + Pi.single 0 t

theorem shift_eq (t θ : K) (x : K4) : shift t θ x = AxK.shiftT t (AxK.rot θ x) := by
  unfold shift AxK.shiftT
  ext i
  cases i using Fin.cases <;> simp [ksp]

theorem shift_pos (t θ : K) (x : K4) : shift t θ x = (Rotate.Iso.az t θ).pos x :=
  (shift_eq ..).trans (Rotate.Iso.pos_az_eq ..).symm

/-- Patches are nested and jointly stable (on `D`). -/
structure Terrain (a : Credit.Lattice) (b : ℝ) (f : ℤ → K → K4 → K)
    (I : Set ℝ) (D : Set K4) : Prop where
  lifts (i) (_ : i ∈ Icc (-1) 31) : Lifts (Function.uncurry (f i))
  period {i} : i ∈ Icc (-1) 31 → ∀ {v v' t θ}, a.Jump v v' t θ →
    ∀ x, f i v' (shift t θ x) = f i v x
  empty {h} : h ∈ I → ∀ v, patch (f (-1)) h v = ∅
  mono {i j h} : -1 ≤ i → i ≤ j → j ≤ 31 → h ∈ I → ∀ v, patch (f i) h v ⊆ patch (f j) h v
  stable {i h v v' x x'} : i ∈ Icc (-1) 31 → h ∈ I → x ∈ D → x' ∈ D →
    (v', x') ∈ disc b (v, x) → x ∈ patch (f i) h v → x' ∈ patch (f i) h v'

/-- Heights used actively for the current-year core. -/
def stations : Set ℝ := Ioo 0.06 0.95

/-- Enough height resolution to anticipate all *price-separated*
leakage opportunities. -/
def berth : ℝ := (2 ^ 4080)⁻¹

/-- Second footprint, handles more sources of movement. -/
structure Mantle (g : Geography) (b : ℝ) : Prop where
  inner (j : Year.Rank) {h} : h ∈ stations → ∀ v,
    g.core j.val h v ⊆ g.rim j h v
  outer (j : Year.Rank) {h} : h ∈ stations → ∀ v,
    g.rim j h v ⊆ g.core j.val (h - berth) v
  stable (j : Year.Rank) {h} : h ∈ stations → ∀ v x,
    x ∈ g.rim j h v → disc b x ⊆ g.rim j h v

/-- Information starting in `R` can travel only to `R`. -/
def Trap (m : K → K4 → K4 → Prop) (R : K → Set K4) : Prop :=
  ∀ ⦃v x y⦄, m v x y → y ∈ R v → x ∈ R v

def StableCore (g : Geography) (j : Year.Rank) (m : K → K4 → K4 → Prop) : Prop :=
  ∀ h ∈ stations, Trap m (g.core j.val h)

def StableRim (g : Geography) (j : Year.Rank) (m : K → K4 → K4 → Prop) : Prop :=
  ∀ h ∈ stations, Trap m (g.rim j h)

/-- Guest movement criterion (separate from the per-pen geometry). -/
def SafeGuest (g : Geography) (m : K → K4 → K4 → Prop) : Prop :=
  ∀ j, StableCore g j m ∧ StableRim g j m

/-! ## Illumination -/

/-- Full intensity as a germ. -/
def White (χ : K4 × K4 → K) (z : K4 × K4) : Prop :=
  NearZ z { t | χ t = 1 }

abbrev dt : K4 := Pi.single 0 1

namespace Actor
variable (w : Actor)

abbrev wing (v : K) := (w.stave v).wing

abbrev pad (v : K) (e : Bool) := (w.wing v e).chart.pad

/-- Broad sleeve. -/
structure Lit (v : K) (e : Bool) (z : K) (a : Coord K) : Prop where
  band : z ∈ w.gear.band (-1) 1
  shine : 0.05 ≤ (w.wing v e).shine a.1
  canvas : 0.05 ≤ (w.wing v e).canvas a

/-- No canvas transition landing in this region. -/
def Clean (D : K → Set K4) : Prop :=
  ∀ ⦃v e z a⦄, w.Lit v e z a → (w.wing v e).hit z a ∈ D v → 0.9 ≤ (w.wing v e).canvas a

/-- Pose hits stay on display. -/
def Display (D : K → Set K4) : Prop :=
  ∀ ⦃v e z a⦄, w.Lit v e z a → (w.wing v e).hit z a ∈ D v

/-- Hard/mask Glass at a conjugate knot from a pose. -/
def Focused (g : K → K4 → KMat 4 4) : Prop :=
  ∀ ⦃v e z a⦄, w.Lit v e z a →
    let k := (w.wing v e).poseFrame (g v) dt z a
    Low w.gear.b (k.amp dt) ∧ ExactPrice 0 (k.send 0) ∧
    White (w.glass v).χH ((w.wing v e).hit z a, k.send 0)

/-- Clear for peeling past this angle. -/
structure ClearAt (v : K) (p : K4 × K4) : Prop where
  hard (e : Bool) : 0.24 ≤ w.pad v e p.1 → White (w.glass v).χH p
  tile : w.gear.tiled = true → 0.24 ≤ (w.mast v).mark p.1 → White (w.glass v).χT p

/-- At this wing we're through a **central** launch point, reaching
no further than `R` at canvas ≥ .05. -/
def Through (R : K → Set K4) (v : K) (e : Bool) (x : K4) : Prop :=
  let f := w.wing v e
  ∃ a, f.chart.pos a = x ∧ 0.98 ≤ f.shine a.1 ∧ 0.9 ≤ f.canvas a ∧
    (∀ s, 0.05 ≤ f.canvas (a.1, s) → f.chart.pos (a.1, s) ∈ R v)

end Actor

variable [Request] [Design]

/-- The region where we may need this pass to get full accuracy. -/
def Geography.test (g : Geography) (j : Year.Rank) (v : K) : Set K4 :=
  g.scan 0.03 \ g.core ((j.val : ℤ) - 1) 0.96 v

/-- The ahead analogue. -/
def Geography.testAhead (g : Geography) (j : Year.Rank) (v : K) : Set K4 :=
  g.scan 0.03 \ g.shoal ((j.val : ℤ) - 1) 0.99 v

/-- Angles at which we need illumination. -/
structure Query (g : Geography) (j : Year.Rank) (v : K) (z : Plate.Pt K) : Prop where
  unit : z.2 ⬝ᵥ z.2 = 1
  test : z.1 ∈ g.test j v
  cone : g.cone 0.03 z
  haze : (g.plan j).haze v z ≤ 0.99

namespace Scene
variable [Forecast] (s : Scene)

/-- Nominal energy. -/
def energy : Plate.Family K :=
  fun v z => OpticK.root (s.nom v z.1) z.2

abbrev Wings (j : Year.Rank) := (s.active.filter fun c => c.rank = j) × Bool

/-- Plan for after peeling: repair the fit by an incidence transport and a
canonical homotopy. -/
structure Wind (j : Year.Rank) : Prop where
  permit : Incidence.Permit s.y.B0 s.energy (s.plan j)
  route {v z} : z ∈ Plate.band → z ∈ (s.plan j).route v →
    z.1 ∈ s.scan 0.03 ∧ s.cone 0.03 z
  waste {v z} : z ∈ Plate.band → z.1 ∈ s.test j v → s.cone 0.03 z →
    z ∉ (s.plan j).waste v
  scale (v) : ∀ z ∈ Plate.band, (s.plan j).haze v z ∈ Icc 0 1
  period {vs t} : Round s.group.f s.group.slow vs t →
    Plate.Holds (s.plan j).haze vs t ∧ Plate.Holds (s.plan j).τ vs t
  still : s.group.mz ≠ 1 → ∀ v, ∀ z ∈ Plate.band, (s.plan j).haze v z = 0

structure Plays (c : Year.Cell) : Prop where
  core (j : Year.Rank) : c.rank ≤ j → StableCore s.toGeography j (s.now c).roll
  rim (j : Year.Rank) : c.rank ≤ j → StableRim s.toGeography j (s.now c).roll
  clean : (s.now c).Clean (s.test c.rank)
  focused : (s.now c).Focused s.nom
  clear {v z} : Query s.toGeography c.rank v z →
    (s.now c).ClearAt v (Plate.shell (s.energy v) z)

structure Waits (c : Year.Cell) : Prop where
  rim (j : Year.Rank) : StableRim s.toGeography j (s.next c).roll
  clean : (s.next c).Clean (s.testAhead c.rank)

/-- Placement hypothesis (to be complemented by coverage). -/
structure Verdict : Prop where
  terrain : Terrain s.group (1000 * s.y.B0) s.V (Icc 0.05 0.96) univ
  shoals : Terrain s.group (1000 * s.y.B0) s.W (Icc 0.982 0.99) (s.scan 0.03)
  mantle : Mantle s.toGeography (1000 * s.y.B0)
  wind (j) : s.Wind j
  plays : ∀ c ∈ s.active, s.Plays c
  waits : ∀ c ∈ s.ahead, s.Waits c

/-- Display all on a region; we'll want bare vacuum there. -/
def Display (D : K → Set K4) : Prop :=
  ∀ c ∈ s.active, (s.now c).Display D

/-- Reservation criterion. -/
structure Quiet (v : K) (x : K4) : Prop where
  core : x ∉ s.core 31 0.05 v
  pad : ∀ c ∈ s.active, ∀ e, (s.now c).pad v e x < 0.2
  mast : ∀ c ∈ s.active, ((s.now c).mast v).mark x < 0.2
  route (j : Year.Rank) : ∀ z ∈ Plate.band, z.1 ∈ disc (1000 * s.y.B0) x →
    z ∉ (s.plan j).route v

/-! ## Opening a rank -/

/-- Launches on the cores, with waste outside the arena of accuracy
or on lower cores. -/
def door (j : Year.Rank) (h H p P θ φ : ℝ) : Pass.Cover.Problem (s.Wings j) where
  b := s.y.B0
  lattice := s.group
  nom := Function.uncurry s.nom
  demand := {z | z.2 ∈ (s.scan θ ∩ s.core j.val H z.1) \ s.core ((j.val : ℤ) - 1) P z.1}
  waste := {z | z.2 ∈ s.core ((j.val : ℤ) - 1) p z.1 ∪ (s.scan φ)ᶜ}
  thru i := {z | (s.now i.1).Through (s.core j.val h) z.1 i.2 z.2}

/-- Coverage criterion. -/
def Open : Prop :=
  ∀ (j : Year.Rank) (h H p P θ φ : ℝ),
    0.07 < h → h < H → H < 0.95 → 0.06 < p → p < P → P < h →
    0.03 < θ → θ < φ → φ < 0.95 → (s.door j h H p P θ φ).Coverage

end Scene

omit [Request] [Design] in
theorem map_ofScientific (n : ℕ) (b : Bool) (m : ℕ) :
    K.real (OfScientific.ofScientific n b m) = OfScientific.ofScientific n b m :=
  map_nnratCast K.real (OfScientific.ofScientific n b m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
