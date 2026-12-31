module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Frame

/-!
# Plate currency and snapshots

Handoff vocabulary for the compact iteration. The shared plate values
of a step (`TrayPlate`, etc.) will come with laws, from the start or
the checkpoint, over various kinds of amendments, and for the passage
to a new checkpoint. Here are common conditions, and access to the
checkpoint fields.

We're comparing Hamiltonians on slit momentum space over spacetime.
In particular:

* Our mixed phase has caps on its lowest jets.
* We maintain period and finite rotation symmetry.
* We maintain full axial symmetry of the reference Hamiltonian
  through a radial bound except for a reserved zone.
  There can be islands with other normal forms.
* New islands are described by stamps (see `Stamp`); what we need
  of them can survive checkpointing.
* Some simple support rules or references to marker fields provide
  more exact constraints (special regions where the phase is
  untouched, regions of symmetry).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

/-! ## Sites, frames -/

class Rules [Request] [Design] [Forecast] [Block] where
  /-- For the new stamps of the outgoing checkpoint. -/
  island : Rule
  /-- For the stamp in a private start-up. -/
  vortex : Rule

variable [Request] [Design] [Forecast] [Block]

/-- At a year of the iteration: raw site parameters, arena and calendar. -/
structure Date where
  site : Hy Stage.Site
  hall : Hy (Hall ℝ)
  slip : Hy (Almanac ℝ)

section
variable {R : Type} [Field R]

def hem (X : R) : R := (X ^ 10)⁻¹
def floorLevel (X : R) : R := 10^9 * hem X

def radius (X : R) : R := 6 - X⁻¹
def line (X : R) : R := 103/1000 + X⁻¹
def seam (X : R) : R := 103/1000 + 2/X

def tight (a : Hall R) : R :=
  if a.lane = .main then a.d ^ s 770 else a.d ^ s 560

end

/-- Dates and intervals for a frame (requirements to keep as we
advance the calendar, including size and lattice conditions). -/
structure Dated (a : Hall ℝ) (y : Almanac ℝ) (p : Frame ℝ) : Prop extends p.Sane where
  lo_bound : floorLevel y.X ≤ p.lo
  hi_bound : a.lane = .main → p.hi ≤ a.d ^ s 640
  q_bound : p.q ≤ y.X ^ c 80
  freq_pos : 0 < p.freq
  freq_div : ∃ z : ℤ, p.freq / y.time.inherited = z
  mz : p.m = a.mz

/-! ## Marking births -/

section
variable [Zoom]

/-- Protected zone for stamps. -/
def Zone (a : Hall K) (X : K) (x : Fin 4 → K) : Prop :=
  Reef a x ∧ floorLevel X ≤ a.level x ∧ (a.lane = .main → a.level x ≤ a.d ^ s 640)

/-- A stamp and its reading. -/
structure Badge where
  raw : Hy Stamp
  frame : Frame K
  g : Graft K

/-- A legal stamp and representation of the patch at its creation. -/
structure Birth (rule : Rule) (d : Date) (a : Hall K) (y : Slip) (b : Badge) : Prop where
  dated : Ev (Dated d.hall d.slip b.raw.frame)
  legal : Ev (rule d.site b.raw)
  link : b.frame.Link b.raw.frame
  ok : b.g.OK (y.x*c 84) b.frame a (a.aperture/2) (a.d ^ s 350)
  ink : Inscribed b.raw (y.x*c 84) b.g

/-- Relation to reference Hamiltonian: the stamp's local field
really is its covered part. -/
def Marked (b : Badge) (H : Fn K) : Prop :=
  ∀ z ∈ slit, b.g.H z = b.g.cover z * H z

theorem Marked.congr {r d a y} {b : Badge} {H H' : Fn K}
    (h : Marked b H) (hb : Birth r d a y b)
    (he : ∀ z ∈ slit, b.frame.Inside (a.level z.1) → Reef a z.1 → H z = H' z) :
    Marked b H' := by
  intro z hz
  rw [h z hz]
  by_cases hz' : b.g.ZeroAt z
  · rw [hz'.1, zero_mul, zero_mul]
  obtain ⟨i,j⟩ := hb.ok.support z hz hz'
  rw [he z hz i j]

/-! ## Yearly currency -/

/-- Outer support for the mixed phase. -/
def Confined (X : K) (f : Fn K) : Prop :=
  ∀ z ∈ slit, radius X < Hall.radius z.1 → f z = 0

def OnNear (a : Hall K) (r : K) (f : Fn K) : Prop :=
  ∀ z ∈ slit, |a.level z.1| ≤ r → f z = 0

structure Periods (a : Hall K) (y : Slip) (f : Family K) : Prop where
  round : ∀ v t, Round y.time.inherited y.time.slow v t → Holds f v t
  spin (v) : Spin a.mz (f v)

/-- General plate currency. -/
structure Currency (w : ℝ) (a : Hall K) (y : Slip) (P : Suite K) : Prop where
  works : Works w P
  mix_periods : Periods a y fun v => (P v).S
  graph_periods : Periods a y fun v => (P v).H
  compact (v) : Confined y.X (P v).S

structure Clad (w : ℝ) (a : Hall K) (y : Slip) (P : Suite K) : Prop
    extends Currency w a y P where
  neat (v) : Neat belt (tight a) (P v).S
  axial (v) : ∀ z ∈ slit, a.R z.1 ≤ line y.X → ¬ Zone a y.X z.1 → AxialAt (P v).H z

structure Ready (a : Hall K) (y : Slip) (P : Suite K) : Prop
    extends Clad (y.x*c 94) a y P where
  near (v) : OnNear a (200 * hem y.X) (P v).S

/-! ## Start-up -/

/-- On start-up the reference satisfies a stronger condition than just
axial off the zone: either it's axial throughout, or it does this up
to one stamp (at the specialization used for carryover). -/
structure Debut (rule : Rule) (d : Date) (a : Hall K) (y : Slip) (H : Fn K) : Prop where
  main : a.lane = .main →
    ∀ z ∈ slit, a.R z.1 ≤ line y.X → AxialAt H z
  disk : a.lane ≠ .main →
    ∃ b : Badge, Birth rule d a y b ∧ Marked b H ∧
      ∀ z ∈ slit, a.R z.1 ≤ line y.X → b.g.cover z ≠ 1 → AxialAt H z

structure Warm (rule : Rule) (d : Date) (a : Hall K) (y : Slip) (P : Suite K) : Prop
    extends Ready a y P where
  paid (v) : Paid (y.x*c 180) (P v).S
  debut : Debut rule d a y (P 0).H

/-! ## Amendments -/

/-- A near or far renewal of the reference Hamiltonian, by addition. -/
structure Edit (a : Hall K) (y : Slip) (P : Suite K) (heat : Family K) : Prop where
  joint : Joint (y.x*c 99.95) heat
  periods : Periods a y heat
  zero (v) : ∀ z ∈ slit, Zone a y.X z.1 → heat v z = 0
  axial (v) : ∀ z ∈ slit, a.R z.1 ≤ 11/100 → AxialAt (P v).H z → AxialAt (heat v) z

/-- Combine the two edits. -/
def blend (P : Suite K) (near far : Family K) : Suite K := fun v =>
  ⟨(P v).S, (P v).H + near v + far v⟩

/-- Next amendment (high normalization). In particular, the axial
property holds through slightly beyond next year's line. -/
structure Polished (a : Hall K) (y y' : Slip) (P Q : Suite K) : Prop where
  works : Works (y.x*c 99.99) Q
  graph_periods : Periods a y fun v => (Q v).H
  mix (v) : (Q v).S = (P v).S
  zone (v) : ∀ z ∈ slit, Zone a y.X z.1 → (Q v).H z = (P v).H z
  axial (v) : ∀ z ∈ slit, a.R z.1 ≤ seam y'.X → ¬ Zone a y.X z.1 → AxialAt (Q v).H z

/-- After correction passes. -/
structure Peeled (a : Hall K) (y : Slip) (P Q : Suite K) : Prop where
  works : Works (y.x*c 160) Q
  graph (v) : (Q v).H = (P v).H
  mix_periods : Periods a y fun v => (Q v).S
  compact (v) : Confined y.X (Q v).S
  paid (v) : Paid (y.f*c 180) ((Q v).S - (P v).S)

/-! ## Closing -/

/-- Pair of new stamps belonging to the next allocation. These stamps are
separated, also from all possible old stamps (above this year's floor).
Use strict comparisons in the zoom field, also ensuring the raw frames
will stay in order. -/
def Finale (rule : Rule) (d' : Date) (a : Hall K) (y y' : Slip) (H : Fn K) : Prop :=
  ∃ l r : Badge, Birth rule d' a y' l ∧ Marked l H ∧
    Birth rule d' a y' r ∧ Marked r H ∧
    l.frame.hi < r.frame.lo ∧ r.frame.hi < floorLevel y.X ∧
    ∀ z ∈ slit, a.R z.1 ≤ seam y'.X → ¬ Zone a y.X z.1 →
      l.g.cover z ≠ 1 → r.g.cover z ≠ 1 → AxialAt H z

/-- Amendment for outgoing checkpoint. -/
structure Handover (rule : Rule) (d' : Date) (a : Hall K) (y y' : Slip)
    (p q : Plate K) : Prop where
  valid : Valid (y'.x*c 79) q
  mix_time : Time y'.time.inherited q.S
  graph_time : Time y'.time.inherited q.H
  mix_spin : Spin a.mz q.S
  graph_spin : Spin a.mz q.H
  paid : Paid (y'.x*c 180) (q.S - p.S)
  compact : Confined y.X q.S
  near : OnNear a (10^7 * hem y'.X) q.S
  zone : ∀ z ∈ slit, Zone a y.X z.1 → q.H z = p.H z
  high : ∀ z ∈ slit, 85/1000 ≤ a.R z.1 → q.H z = p.H z
  finale : Finale rule d' a y y' q.H

/-! ## Markers -/

structure Marker (w : ℝ) (a : Hall K) (y : Slip) (M : Fn K) : Prop where
  regular : Regular0 w M
  time : Time y.time.inherited M
  spin : Spin a.mz M

/-- Far marker on the outgoing side. -/
structure FarTag (a : Hall K) (y' : Slip) (p : Plate K) (M : Fn K) : Prop
    extends Marker (y'.x*c 80) a y' M where
  tag : ∀ z ∈ slit, M z ≠ 1 → p.S z = 0

/-- Sky marker, furnished at the high normalization. -/
structure SkyTag (a : Hall K) (y' : Slip) (p : Plate K) (M : Fn K) : Prop
    extends Marker (y'.x*c 80) a y' M where
  tag : ∀ z ∈ slit, M z ≠ 1 →
    92/1000 ≤ a.R z.1 ∧ a.R z.1 ≤ 109/1000 ∧ AxialAt p.H z

/-- Guarantees at reconstruction. -/
structure Tagged (a : Hall K) (y : Slip) (p : Plate K) (far sky : Fn K) : Prop where
  far_marker : Marker (y.x*c 94) a y far
  sky_marker : Marker (y.x*c 94) a y sky
  far_zero : ∀ z ∈ slit, far z ≤ 1/5 → p.S z = 0
  sky_axial : ∀ z ∈ slit, 9/100 ≤ a.R z.1 → a.R z.1 ≤ 11/100 →
    (∀ θ, sky (rot θ z) ≤ 1/5) → AxialAt p.H z

end

/-! ## Snapshots -/

/-- Accessors for the raw checkpoint state. -/
class Gallery [Request] [Design] [Forecast] [Block] where
  plate : Hall ℝ → Almanac ℝ → Bus → Plate ℝ
  target : Hall ℝ → Almanac ℝ → Bus → Fn ℝ
  far : Hall ℝ → Almanac ℝ → Bus → Fn ℝ
  sky : Hall ℝ → Almanac ℝ → Bus → Fn ℝ

variable [Zoom]

/-- Link between zoomed fields and checkpoint. -/
structure Image [Gallery] (d : Date) (b : Hy Bus) (p : Plate K) (far sky : Fn K) : Prop where
  mix : ModelsOn p.S (Gallery.plate d.hall d.slip b).S band
  graph : ModelsOn p.H (Gallery.plate d.hall d.slip b).H band
  target : ModelsOn p.target (Gallery.target d.hall d.slip b) band
  far_link : ModelsOn far (Gallery.far d.hall d.slip b) band
  sky_link : ModelsOn sky (Gallery.sky d.hall d.slip b) band

/-! ## Low integral test -/

def Pool (a : Hall K) (z : Pt K) : Prop :=
  98/10^6 ≤ a.R z.1 ∧ a.R z.1 ≤ 10202/10^5 ∧
    95/100 ≤ Hall.length z.2 ∧ Hall.length z.2 ≤ 105/100 ∧
    a.Cone (a.aperture/3) z.1 z.2

/-- Integral for low tests. -/
structure Compass (a : Hall K) (y : Slip) (p : Plate K) (Y : Fn K) : Prop where
  conic : Conic Y
  hol (z) : z ∈ band → Hol Y (disc (y.x*c 100) z)
  lifts : LiftsOn Y band
  paid : ∀ z ∈ band, Hall.radius z.1 ≤ 8 → Price (-(y.x*c 100)) (Y z)
  invariant : ∀ z, Pool a z → drift p.target Y z = 0
  low : ∀ z, Pool a z → a.d ^ s 400 ≤ |Y z|
  edges : ∀ z, Pool a z → a.R z.1 ≤ 5/10000 ∨ 98/1000 ≤ a.R z.1 →
    |Y z - pPhi z| ≤ a.d ^ s 500
  quiet : ∀ z, Pool a z → ¬ Zone a y.X z.1 → (∀ᶠ x in nhdsZ z, p.S x = 0) →
    Y z = pPhi z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
