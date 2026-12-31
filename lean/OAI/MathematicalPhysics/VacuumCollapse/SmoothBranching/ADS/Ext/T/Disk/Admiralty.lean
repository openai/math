module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth.VintageCamera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Flotilla
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API

/-!
# Standing up a disk camera

We split its verification into the standing geometry (mounting a
Bow portfolio with warm geometry, sleeve, angular facts) and the
shimmer (core profiles and sharp movement checks). This interface
specifies standing geometry as needed by the shimmer verification;
in turn the camera acceptance criteria are to follow, conditional
on passing shimmer.

A single flotilla, which describes all three passes merely by
changing its load (wall signals). For profiles we will also use
economical settings, using that

* untiled calibration can have zero cost allowance,
* in the first pass wall signals are constant, so we can work with
  substantially less width than even the taper would cost.

See `Camera`, `Flotilla`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Glide Fill Fill.Birth Stage Stage.Scenario Silo
open Silo.Tabs Bow

namespace Admiralty
variable [Zoom]

/-- Bounded and quiet along a probe. -/
structure Temper (s : Scale) (f : s.I → K) : Prop where
  price : Price 0 (f s.o)
  ok : s.ok f
  little : s.Little 0 f

/-- If the ruling is lit, the velocity and heading probe fields
are temperate. -/
def Tempo (s : Scale) (x : s.I → K4) (w : s.I → Wing K) : Prop :=
  Stave.Bright ((w s.o).chart.pad (x s.o)) →
    (∀ j, Temper s (fun i => (ruling (w i)).velocity (x i) j)) ∧
    ∃ a, Lit s x (fun i => (w i).chart) a ∧
      ∀ z j, Temper s (fun i => (w i).jac z (a i) j 3)

end Admiralty

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Ridge] [Loop] [Net] [Relay.Press] [Engine] [Early]

namespace Admiralty

variable [Desk] [Desk.Compact] [Scenario]

/-- Amount of wall taper, first dropped, then varied, finally applied. -/
def wax (p : Pass) (v : BreezeArg) : K :=
  match p with
  | .ca => 0
  | .ax => v 2
  | .cb => 1

def shutter (a b i j : K) (p : Pass) (v : BreezeArg) (x : K4) : K :=
  1 - ramp ops a b (wax p v) * (1 - ramp ops i j (ann.level x / today.dial.Hdiam))

def glazed (cfg : Setup K) (g : BreezeArg → Metric K) (p : Pass) (v : BreezeArg) : Load K :=
  ⟨g v,
    shutter 0.2 0.4 0.4 0.5 p v ∘ cfg.port,
    shutter 0.5 0.7 0.2 0.3 p v ∘ cfg.port⟩

/-- An economical calibration toll. -/
def cheap (p : Pass) : Toll :=
  ⟨if p = .ca then s 476.81 else today.year.x * c 69, 0, 0, 0⟩

/-- Passage on a line: at a tapered crossing, carry the root's
condition to the child as long as necessary and estimate how far. -/
def Way (cfg : Setup K) (g : Load K) : Prop :=
  ∀ (a : Space K) (t : K),
    cfg.mount.Band 0.52 1.65 0.77 (a 2) → |a 3| ≤ 1.5 → |t| ≤ 1.5 →
    ((a 3 ≤ t ∧ t ≤ 0.1 * cfg.mount.ℓ) ∨ (t ≤ a 3 ∧ -(0.1 * cfg.mount.ℓ) ≤ t)) →
    let x := ann.level ((cfg.shot g).chart.pos (cfg.out a))
    let y := ann.level ((cfg.shot g).chart.pos (cfg.out (Function.update a 3 t)))
    0 ≤ x → y ≤ 0.01 * ann.quiet → |a 3 - t| ≤ 10 * (y - x)

abbrev cameraGear (d : Finder) (a : Year.Cell) (p : Pass) :=
  Passport.gear (cheap p) today.year today.leaflet a (d.stave p)

structure Lines (cfg : Bool → Setup K) (g : BreezeArg → Metric K) (w : ℝ)
    (a : Year.Cell) (d : Finder) (p : Pass) : Prop where
  fit (e) : ∃ D, Fit w D (cfg e) (glazed (cfg e) g p) (cameraGear d a p)
  quality : Stave.Quality (cameraGear d a p) g (d.stave p)
  mast : Mast.Quality (cameraGear d a p) (d.stave p) (fun _ => d.mast p)
  band (v x) : d.band p v x = 1e-12
  wing (v e) : d.wing p v e = Relay.Lens.lens.wing ((cfg e).shot (glazed (cfg e) g p v))

structure Brigade (j : Center) (R : KMat 2 2) (d : Camera) (f : Flotilla) : Prop where
  cells : C = Net.cells
  sails : f.Sails
  belt : f.belt = Belt.base (.disk j)
  nom : f.g = Birth.nom R
  awake {a} : a ∈ C → ∀ e, (f.cfg a e).awake = !e
  lines {a} : a ∈ C → ∀ p, Lines (f.cfg a) f.g f.w a (d a) p
  way {a} : a ∈ C → ∀ e v, Way (f.cfg a e) (f.load a e v)

/-! ## Shimmer-side checks -/

structure Glint (j : Center) (l : Lamp) (R : KMat 2 2) (d : Camera) (a : Year.Cell)
    : Prop where
  solo (p : Pass) :
    let o := d.pose p R
    Solo (p.wx j l) (o.gear toll a) toll.wide o.base (o.stave a) (o.mast a)
  tempo (p : Pass) (e) (c) : c ∈ p.wx j l →
    Tempo c.scale (fun i => (c.visit i).2) (fun i => (d a).wing p (c.visit i).1 e)
  dyedχ (p i) : Silver.Dyed (p.wx j l) 0 (fun v z => ((d a).glass p R a v).χ i z)
  dyedI (p i) : Silver.Dyed (p.wx j l) 0 (fun v z => ((d a).glass p R a v).I i z)
  motion (p) : p ≠ .cb → ∀ e m, m.Legal toll.wide →
    ∀ {f}, Cue (p.wx j l) f → Cue (p.wx j l) ((d a).op p e m f)
  splice (e m) : m.Legal toll.wide → silver.Splice (PA j l) ((d a).op .cb e m)
  twin [Pen.Press] {q q' v v' x} :
    q.mill = today.leaflet.mill today.year.menu a → q'.mill = q.mill →
    q.stave = (d a).stave .ca v → q'.stave = (d a).stave .ca v' →
    (site j l).Rim x → Pen.Snap.Twin q q' x

structure Shimmer (j : Center) (l : Lamp) (R : KMat 2 2) (d : Camera) : Prop where
  temper (p : Pass) (c) : c ∈ p.wx j l →
    ∀ a b, Temper c.scale (fun i => Function.uncurry (nom R) (c.visit i) a b)
  glint {a} : a ∈ C → Glint j l R d a
  split : (site j l).Partition d.booths (room 1) (nom R)

end Admiralty

open Admiralty

/-- Standing geometry: produce the candidate fleet. Its official
acceptance follows if the remaining shimmer-side checks are passed.
-/
class Commodore : Prop where
  assemble [Desk] [Desk.Compact] [Scenario] (j : Center) (l : Lamp) (R : KMat 2 2) :
    Home j → Chalice j l R → Plays l (Belt.base (.disk j)) (nom R) →
    ∃ d f, Brigade j R d f ∧ (Shimmer j l R d → d.Deck j l R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
