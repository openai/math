module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth.VintageChalice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotSpot

/-!
# Camera interface for layer C

Credentials we request of the crossing geometry in the private disk
passes (ADS `tprivate`). These are after placing the disk and costing
the nominal metric (`Birth.Home`, `Birth.Chalice`). The weather and
billing criteria, entry and transition conditions and rescue criteria
are phrased on just this one sector. The actual activation may need to
combine with short chords; the lapel condition via
`Silo.Passport.Outer` prepares for this step.

A camera holds staves at three settings. Ax interpolates, in an extra
sky variable, between Ca (long extension, to use in correction)
and Cb (actual crossing geometry). Ax is for showing the effect of
Ca correction persists far enough inland with the actual taper.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Ultra Stage
open Stage.Scenario
open Silo Disk
open Silo.Tabs Disk.Silver

variable [Request] [Design] [Forecast] [Block]

structure Finder where
  stave : Pass → D.Sky → Stave K
  band : Pass → D.Sky → KV 4 → K
  mast : Pass → Mast

abbrev Camera := Year.Cell → Finder

variable [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Script] [Desk] [Desk.Compact] [Scenario]

/-- Rooms with the standard-part convention:
    level/quiet ≥ₛ -0.01 t. -/
def room (t : ℝ) : Set (KV 4) :=
  {x | ∀ a : ℝ, a < -0.01 * t → K.real a * ann.quiet ≤ ann.level x}

abbrev toll : Toll := ⟨silver.width, today.year.η, 0, 0⟩

/-- Occupation zone for short chords. -/
def occ : Set (KV 4) := {x | |ann.level x| ≤ 2 * today.dial.Hdiam}

variable [Relay.Press] [Engine]

abbrev full := cells lane .full

/-- Crossing pens (in a disk lane). -/
abbrev C := Passport.outer full

namespace Finder

variable (d : Finder)

abbrev glass (p : Pass) (R : KMat 2 2) (a : Year.Cell) (v : D.Sky) :=
  Pen.Glass.make (today.leaflet.tau a) (nom R v) (d.stave p v) (d.band p v)

def op (p : Pass) (e : Bool) (m : DSL.Move) (f : State (Fin 3) → KC)
    (s : State (Fin 3)) : KC :=
  m.op (Passport.ruling (d.stave p) e s.1) (fun y => f (s.1, y)) s.2

abbrev wing (p : Pass) (v : D.Sky) := (d.stave p v).wing

variable [Ridge] [Glide.Loop]

/-- Angular and movement criteria on one cell, and geometry for
facing, windows, and passage between settings. -/
structure Shot (j : Center) (l : Lamp) (R : KMat 2 2) (a : Year.Cell) : Prop where
  rank : a.rank = 3
  dyedχ (p i) : Dyed (p.wx j l) 0 (fun v z => (d.glass p R a v).χ i z)
  dyedI (p i) : Dyed (p.wx j l) 0 (fun v z => (d.glass p R a v).I i z)
  motion (p) : p ≠ .cb → ∀ e m, m.Legal toll.wide →
    ∀ {f}, Cue (p.wx j l) f → Cue (p.wx j l) (d.op p e m f)
  splice (e m) : m.Legal toll.wide → silver.Splice (PA j l) (d.op .cb e m)
  facing (p v i) : Ward.Lattice hall.mz i →
    Passport.Facing (today.year.pen a 20000) (today.leaflet.ratio a) Set.univ i false true
      (d.stave p v) (d.stave p v) (d.band p v) (d.band p v)
  tiled (p v) : (d.stave p v).tiled = false
  twin [Pen.Press] {q q' v v' x} :
    q.mill = today.leaflet.mill today.year.menu a → q'.mill = q.mill →
    q.stave = d.stave .ca v → q'.stave = d.stave .ca v' →
    (site j l).Rim x → Pen.Snap.Twin q q' x
  hit (p v e z q) : (d.wing p v e).hit z q = (d.wing p v e).chart.pos q
  shine (p v e) : (d.wing p v e).shine = (d.wing .ca v e).shine
  pos (p v e) : (d.wing p v e).chart.pos = (d.wing .ca v e).chart.pos
  canvas (p v e q) : (d.wing p v e).canvas q ≤ (d.wing .ca v e).canvas q
  danger (p v e q) :
    let w := d.wing p v e
    let x := w.chart.pos q
    0 < w.shine q.1 → 0 < w.canvas q → w.canvas q ≠ 1 →
    if p = .ca then x ∉ sleeve j l else ann.level x ≤ 0.5 * today.dial.Hdiam
  light (p v) : (d.wing p v true).shine = 0
  swoop (v e) {X Y} : D.Geo.Swoop (d.wing .cb v e) X Y →
    0 ≤ ann.level Y → ann.level X ≤ 3 * today.dial.Hdiam → ann.level Y ≤ ann.level X

end Finder

namespace Camera

variable (d : Camera)

abbrev stave (p : Pass) (a : Year.Cell) := (d a).stave p
abbrev band (p : Pass) (a : Year.Cell) := (d a).band p
abbrev mast (p : Pass) (a : Year.Cell) := (d a).mast p

def pose (p : Pass) (R : KMat 2 2) : Passport.Portfolio (Fin 3) where
  year := today.year
  leaflet := today.leaflet
  base := nom R
  stave := d.stave p
  band := d.band p
  mast a _ := d.mast p a

/-- Rescue booths for layer C; first wing. -/
def booths (a : ↥C) (v : D.Sky) := (d a).wing .ca v false

variable [Ridge] [Glide.Loop]

variable [Glide.Early]

/-- Criteria for the crossing sector of the private year.
`Outer` prepares to merge with short chords for Cb.
The last two fields are rescue geometry for Ca. -/
structure Deck (j : Center) (l : Lamp) (R : KMat 2 2) : Prop where
  year (a v) : 3 ≤ a.rank.val →
    d.stave .cb a v = Engine.staveK (diskPrint nowTicket.print) (nom R v) a
  year_band (a v) : 3 ≤ a.rank.val →
    d.band .cb a v = fun _ => Engine.bandK (diskPrint nowTicket.print) (nom R v) a
  start (a) : d.stave .ax a 0 = d.stave .ca a 0
  start_band (a) : d.band .ax a 0 = d.band .ca a 0
  finish (a) : d.stave .ax a ![0, 0, 1] = d.stave .cb a 0
  finish_band (a) : d.band .ax a ![0, 0, 1] = d.band .cb a 0
  valid (p) : (d.pose p R).Valid (p.wx j l) toll C
  outer : Passport.Outer (Pass.cb.wx j l) toll (d.pose .cb R) full ann occ 0
  shot {a} : a ∈ C → (d a).Shot j l R a
  sheltered : (site j l).Sheltered d.booths room
  split : (site j l).Partition d.booths (room 1) (nom R)

end Camera

/-! ## Adding the short-chord sector data -/

namespace Camera

variable [Glide.Early] [D.Geo.Widget]

def short : Camera := fun a =>
  { stave := fun _ _ => D.Geo.Widget.staveK nowTicket.print.hall nowTicket.print.year false a
    band := fun _ _ _ => D.Geo.bandK today
    mast := fun _ => ⟨0, 0⟩ }

def load (d : Camera) : Camera := fun a => if 3 ≤ a.rank.val then d a else short a

variable (d : Camera)

omit [Relay.Press] [Engine] in
lemma load_outer {a : Year.Cell} (h : 3 ≤ a.rank.val) : d.load a = d a := ite_eq_left h

lemma load_outer' {a} (ha : a ∈ C) : d.load a = d a := d.load_outer (Passport.mem_outer.mp ha).2

lemma load_coincide (p R) : (d.pose p R).Coincide (d.load.pose p R) C where
  year := rfl
  leaflet := rfl
  base := rfl
  stave ha := congrArg (fun f => f.stave p) (d.load_outer' ha).symm
  band ha := congrArg (fun f => f.band p) (d.load_outer' ha).symm
  mast ha := funext fun _ => congrArg (fun f => f.mast p) (d.load_outer' ha).symm

lemma load_booths : d.load.booths = d.booths := by
  funext a v
  rw [booths, booths, d.load_outer' a.prop]

variable [Ridge] [Glide.Loop]

/-- Deck with short chords installed. -/
structure Loaded (j : Center) (l : Lamp) (R : KMat 2 2) : Prop extends d.Deck j l R where
  inner {a : Year.Cell} : a.rank.val < 3 → d a = short a

variable {d} {j : Center} {l : Lamp} {R : KMat 2 2}

lemma Deck.load (h : d.Deck j l R) : d.load.Loaded j l R where
  inner ha := ite_eq_right ha.not_ge
  year a v ha := by rw [stave, d.load_outer ha]; exact h.year _ _ ha
  year_band a v ha := by rw [band, d.load_outer ha]; exact h.year_band _ _ ha
  start a := by
    rw [stave, stave, Camera.load]
    split
    · exact h.start a
    · rfl
  start_band a := by
    rw [band, band, Camera.load]
    split
    · exact h.start_band a
    · rfl
  finish a := by
    rw [stave, stave, Camera.load]
    split
    · exact h.finish a
    · rfl
  finish_band a := by
    rw [band, band, Camera.load]
    split
    · exact h.finish_band a
    · rfl
  valid p := (d.load_coincide _ _).valid (h.valid p)
  outer := (d.load_coincide _ _).transport_outer h.outer
  shot ha := by rw [d.load_outer' ha]; exact h.shot ha
  sheltered := by rw [d.load_booths]; exact h.sheltered
  split := by rw [d.load_booths]; exact h.split

namespace Loaded
variable (H : d.Loaded j l R) (h : Home j) (u : Relay.Ledger K)
include H h

lemma actual (hu : u.nom = nom R 0) (a) :
    d.stave .cb a 0 = nowTicket.stave u .full a ∧ d.band .cb a 0 = nowTicket.band u .full a := by
  by_cases ha : a.rank.val < 3
  · have s : sector nowTicket.hall.lane a = .inner := sector_inner.mpr ha
    rw [stave, band, H.inner ha, Ticket.stave, Ticket.band, s]
    exact ⟨rfl, rfl⟩
  · have s : sector nowTicket.hall.lane a = .disk := sector_disk.mpr
      ⟨le_of_not_gt ha, show lane ≠ .main by rw [h.lane]; nofun⟩
    rw [H.year _ _ (le_of_not_gt ha), H.year_band _ _ (le_of_not_gt ha), Ticket.stave, Ticket.band, hu, s]
    exact ⟨rfl, rfl⟩

end Loaded
end Camera

omit [Relay.Press] [Engine]
section
omit [Aperture] [Vista]

lemma toll_wide : toll.wide = 0 := zero_mul _

lemma toll_valid : toll.Valid today.year 0 where
  charge_min := by
    show _ ≤ today.year.x * c 70
    eprice [today.year.pos]
  charge_max := by
    show today.year.x * c 70 ≤ _
    eprice [today.year.pos]
  η := rfl
  fee_nonneg := le_rfl
  fee_max := by
    show 0 ≤ today.year.η
    eprice [today.year.pos]
  cap := silver.width_pos.le
  start := (zero_mul _).le
  finish := by
    show 0 + 0 * _ ≤ 0
    rw [zero_mul, zero_add]

variable [Ridge] [Glide.Loop] [Glide.Cap] [Glide.Echo]
namespace Home
variable {j : Center} (h : Home j)
include h

lemma quiet_pos : 0 < ann.quiet := by
  rw [h.quiet_eq]; exact mon_pos _

lemma quiet_exact : ExactPrice (s 475) ann.quiet := by
  rw [h.quiet_eq]; exact ExactPrice.mon _

lemma wide_room [Forecast.Ready] (t : ℝ) : Patch.Wide (room t) := by
  intro x hx y hy a ha
  obtain ⟨b, ab, hb⟩ := exists_between ha
  exact (realMul_lt ab h.quiet_pos h.quiet_exact.low (hx b hb)
    ((h.weight.level_brass (mem_disc.mp hy)).mono (by price []))).le

lemma zero_room {x} (hx : 0 ≤ ann.level x) : x ∈ room 0 := by
  intro a ha
  rw [mul_zero] at ha
  exact (mul_nonpos_of_nonpos_of_nonneg ((realLT ha).trans_eq (map_zero _)).le h.quiet_pos.le).trans hx

end Home

end

variable [Ridge] [Glide.Loop]

omit [Bell] [AlmanacTables] in
lemma Chalice.room_inside {j l R} (g : Chalice j l R) {t : ℝ} (ht : t ≤ 1) : room t ⊆ sleeve j l := by
  intro x hx
  apply g.contains
  have v := hx (-0.02) (by karith [ht])
  rwa [show K.real (-0.02) = -0.02 by
    rw [map_neg, show (0.02 : ℝ) = 1 / 50 by norm_num, map_div₀, map_one, map_ofNat]
    karith] at v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth
