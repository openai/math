module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Picard
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Measuring an inverse return

Paper II A18.6. We have to know where a family of trajectories comes from
in order to issue commands which will place a whole array into that region.
For the feedback, even with intermediate settings we need to predict the
return, using the *combined* velocity.

Here is the procedure at field level. We must handle different velocities
in different phases — in fact our trial fields need not agree at
endpoints. On the actual matched layer and commands, there's just **one**
velocity in the parent frame, one in the child, and we will have, in
particular:

* the paths (and the measurement) that were used really are valid for that
  actual motion;
* the chart comes with velocity estimates on buffers;
* in the parent frame, any clearance from bodies verified on the solver
  zones also applies to the buffers.

We also do the variant needed later for the pocket estimate, starting
(in backward time) from a wider set. That one needn't participate
in matching.

We split the parent-frame voyage into four phases (in order of forward time):

1. Layover: packing commands through the flip, region containing
   the paths far exterior. We use the proxy exterior field from
   the outer feedback dials.
2. Shuttle: packing through geometry entry, moving to the center.
3. Inlet: through neck and a good part of quiet.
4. Collection: from the quiet seam to issue (or to the room start).

In particular it is **not** necessary to do a trajectory calculation
with a field interpolated at the flip. And the flattening graph refers
just to the pure geometry in (3).

`CompassLaw` is the target. Also specified here: our predetermined
model for the two packing phases (`Fleet`), inlet solver (`Inlet.Law`),
and final collection step (`Collect.Law`). The accompanying geometry
lemmas give zone thickness and bounds for label tickets and offsets,
in preparation for composing the four phases.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc AsymptoticField.Flow
open AsymptoticField.SeparatedParameters
open scoped AsymptoticField.StandardScale NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Return

open AsymptoticField TwoRegionControl Set Metric Slot
open ChamberSolution (seam)
open Guard (switchTime)
open scoped FastCol

variable [Scale]

/-- Input velocities in slot units. Only used on certain zones. -/
structure Voyage where
  lay : Wind
  shuttle : Wind
  late : Wind

/-! ## Packing phases -/

section

/-- A model transport through packing motions. -/
structure Deck where
  v : Wind
  map : Wind

/-- A zone depending only on the model, including buffers. -/
def Deck.zone (d : Deck) (t : 𝓡) : Set AsymptoticVector3 :=
  portZone (d.map t)

/-- Predetermined models for both stretches of packing phases. -/
class Fleet where
  firstDeck : Deck
  secondDeck : Deck

export Fleet (firstDeck secondDeck)

namespace Deck

variable (d : Deck)

theorem in_zone (t) {x} (hx : ‖x‖ < 1) : d.map t x ∈ d.zone t :=
  ⟨x, hx, by simp⟩

theorem thick (t) {r : ℝ} (hr : r < 1) : Thick r (d.zone t) := by
  rintro x ⟨y, hy, hx⟩ z hz
  refine ⟨y, hy, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  exact um_trans_lt (hz.trans_lt hr) hx

theorem zone_open (t) : IsOpen (d.zone t) :=
  (d.thick t (show 0.5 < 1 by norm_num)).isOpen (by norm_num)

end Deck

variable [Params]

abbrev layTimes := Icc tBack Slot.flip
abbrev shuttleTimes := Icc Slot.flip ChargingGeometry.entry

/-- Model velocity itself sound (not an error comparison). -/
abbrev Deck.Mild (d : Deck) (I : Set 𝓡) :=
  Sound I d.zone 1 (fee 266) d.v

/-- A small difference from model for a packing phase. -/
abbrev Deck.Accept (d : Deck) (I : Set 𝓡) (w : Wind) :=
  Sound I d.zone 1 (e 160)⁻¹ (w - d.v)

/-- Predetermined model. Includes a path chart of volume ratio 1
for each stage, and a return to the initial position at the end of the layover.
Shuttling then takes positions to their offsets alone. -/
class FleetLaw [Fleet] : Prop where
  lay : Layover tBack Slot.flip firstDeck.v firstDeck.map
  lay_mild : firstDeck.Mild layTimes
  shuttle : Portage Slot.flip ChargingGeometry.entry secondDeck.v secondDeck.map
  shuttle_mild : secondDeck.Mild shuttleTimes
  arrive : ∀ x, ‖x‖ < 1 → secondDeck.map ChargingGeometry.entry x = x

theorem lay_zone [FarApart] [Fleet] [FleetLaw] {t x} (ht : t ∈ layTimes)
    (hx : x ∈ firstDeck.zone t) : ‖x‖ = ‖rSide‖ := by
  obtain ⟨y, hy, g⟩ := hx
  trop [FleetLaw.lay.far t ht y hy, g]

end

/-!
## Inlet

Through straining. Here the chart scales horizontal coordinates by
the shrink factor of the A3 program.
-/

namespace Inlet

open MovingLoop

variable [Params] [Contraction]

abbrev r (q : ℝ) := Real.exp (-q * Guard.rfLog)

abbrev times : Set 𝓡 := Icc ChargingGeometry.entry seam
abbrev patch : Set AsymptoticVector3 := closedBall 0 (r 0.2)

def leg : Leg where
  a := ChargingGeometry.entry
  b := seam
  D := shrink
  L := patch
  r := r 0.2
  m := 1
  M := r 0.4
  δ := 1

/-- From chart to slot coordinates. -/
def pos (t : 𝓡) := MovingLoop.tube (shrink t)

/-- Pull back the velocity by the spatial derivative only. -/
def wind (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) :=
  MovingLoop.tube (shrink t)⁻¹ (v t (pos t x))

/-- Reference linear strain. After also accounting for motion
of the chart, only its axial part will contribute. -/
def linear (t : 𝓡) (x : AsymptoticVector3) :=
  MovingLoop.strainRate t • ![x 0, x 1, -(2 * x 2)]

def move (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) := leg.solve (wind v - linear)

/-- Actual positions in slot coordinates, labeled by endpoint (at seam)
in chart coordinates. -/
def solve (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) :=
  pos t (move v t x)

variable [Score] [Track]

/-- Nominal slot offset at entry for an endpoint in the plane at seam.
Input is in chart coordinates; its axial coordinate is ignored. -/
def profile (y : AsymptoticVector3) :=
  pos ChargingGeometry.entry
    (leg.solve (Function.curry thinWind - linear) ChargingGeometry.entry (plane y))

/-- Predicted return in side coordinates, labeled by arrival. -/
def predict (x : AsymptoticVector3) :=
  rSide⁻¹ • profile ((rSide / Nscl / shrink seam) • x)

/-- Hypotheses for the inlet solver in its own coordinates.
Particularly, **value** control against the shape model (`thinWind`),
and spatial jets even without a quantitative bound. -/
structure Accept (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn (Function.uncurry (wind v)) (times ×ˢ patch)
  reg : ∀ t ∈ times, RegularOn (wind v t) patch
  jet : ∀ t ∈ times, ∃ M, ∀ x ∈ patch, JetBound patch (wind v t) x M
  error : ∀ t ∈ times, ∀ x ∈ patch, ‖wind v t x - thinWind (t, x)‖ ≤ (e 155)⁻¹

structure Solution (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  endpoint : ∀ x ∈ patch, move v seam x = x
  mem : ∀ t ∈ times, MapsTo (move v t) patch patch
  ni : NearlyInternalOn (Function.uncurry (solve v)) (times ×ˢ patch)
  reg : ∀ t ∈ times, RegularOn (solve v t) patch
  traj : ∀ x ∈ patch, CTraj v (fun t => solve v t x) times
  entry : ∀ x ∈ patch, ∀ y, plane y ∈ patch →
    ‖solve v ChargingGeometry.entry x - profile y‖ ≤ max ‖x - plane y‖ (e 155)⁻¹

/-- Law of the strain segment and shore. -/
class Law [Site] : Prop where
  graph : ∀ y, ‖plane y‖ ≤ r 0.3 →
    (rSide⁻¹ • profile y) 2 = Site.shore.g (rSide⁻¹ • profile y)
  size : ∀ y, plane y ∈ patch → ‖profile y‖ ≤ ‖plane y‖
  cove {B : ReturnData} :
    RegularOn B coveBall →
    (∀ x ∈ coveBall, (jacobianWithin univ B x).det = (Nscl ^ 3)⁻¹) →
    (∀ x ∈ coveBall, RigOn B (ball x (e 170)⁻¹)) →
    (∀ x ∈ coveBall, ‖B x - predict x‖ ≤ (e 167)⁻¹) →
      Cove Site.shore B
  solution : ∀ {v}, Accept v → Solution v
  disc {v : 𝓡 → 𝓡 → AsymptoticVector3 → AsymptoticVector3} {x : 𝓡 → AsymptoticVector3} :
    (∀ z, ‖z‖ < 1 → Accept (v z)) →
    (∀ t ∈ times, ∀ y ∈ patch, Disc (fun z => v z t (pos t y))) →
    Disc x → (∀ z, ‖z‖ < 1 → x z ∈ patch) →
    ∀ t ∈ times, Disc (fun z => solve (v z) t (x z))

end Inlet

/-- Inlet zone in physical space. -/
def channel [Params] [MovingLoop.Contraction] (t : 𝓡) := Inlet.pos t '' Inlet.patch

/-! ## Inlet stretch -/

namespace Inlet

open MovingLoop

def tubeL (c : 𝓡) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  c • planeL + vertical.comp (.proj 2)

theorem tubeL_apply (c x) :
    tubeL c x = c • plane x + vertical (x 2) := rfl

theorem tube_eq (c x) : MovingLoop.tube c x = tubeL c x := by
  rw [tubeL_apply, plane, vertical_apply]
  ext i
  fin_cases i <;> simp [MovingLoop.tube]

theorem regular_tube : Regular (Function.uncurry MovingLoop.tube) := by
  refine ((RegularOn.id.fst.smul (RegularOn.id.snd.clm planeL)).add
    ((RegularOn.id.snd.clm (.proj 2)).clm vertical)).congr ?_
  exact fun _ _ => tube_eq ..

theorem norm_tubeL_apply (c x) :
    ‖tubeL c x‖ ≤ max ‖c‖ 1 * ‖x‖ := by
  rw [tubeL_apply]
  trop [norm_plane_le x, vertical.le_of_opNorm_le norm_vertical_le (x 2), norm_le_pi_norm x 2]

theorem tube_cancel {c : 𝓡} (h : c ≠ 0) (x : AsymptoticVector3) :
    tubeL c (tubeL c⁻¹ x) = x := by
  rw [← tube_eq, ← tube_eq]
  ext i
  fin_cases i <;> simp [MovingLoop.tube, h]

theorem tube_cancel' {c : 𝓡} (h : c ≠ 0) (x : AsymptoticVector3) :
    tubeL c⁻¹ (tubeL c x) = x := by simpa using tube_cancel (inv_ne_zero h) x

variable [Params] [Contraction]

theorem pos_eq (t) : pos t = tubeL (shrink t) := funext (tube_eq _)

theorem regular_pos : Regular (Function.uncurry pos) :=
  regular_tube.comp ((Contraction.reg.comp RegularOn.id.fst (mapsTo_univ ..)).prod RegularOn.id.snd)
    (mapsTo_univ ..)

theorem norm_pos (t x) : ‖pos t x‖ ≤ ‖x‖ := by
  rw [pos_eq]
  exact (norm_tubeL_apply _ _).trans (by rw [max_eq_right (shrink_upper t), one_mul])

lemma tube_bound (t) : ‖tubeL (shrink t)‖ ≤ 1 :=
  (tubeL _).opNorm_le_bound zero_le_one fun x => by
    rw [one_mul, ← pos_eq]; exact norm_pos ..

theorem channel_size (t) {x} (hx : x ∈ channel t) : ‖x‖ ≤ r 0.2 := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (norm_pos _ _).trans (mem_closedBall_zero_iff.mp hy)

variable [FarApart]

theorem shrink_seam : ‖shrink seam‖ = ‖rStar‖ := Contraction.terminal ChamberSolution.calm_seam.le

theorem channel_thick (t) : Thick (fee 266)⁻¹ (channel t) := by
  rintro _ ⟨x, hx, rfl⟩ y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  let L := tubeL (shrink t)⁻¹
  have nz := (Contraction.pos t).ne'
  refine ⟨L y, ?_, by rw [pos_eq]; exact tube_cancel nz y⟩
  apply (Thick.closedBall le_rfl).mem hx
  have h : L (pos t x) = x := by rw [pos_eq]; exact tube_cancel' nz x
  rw [← h, ← map_sub]
  exact (norm_tubeL_apply ..).trans (by trop [shrink_lower t, hy])

theorem channel_open (t) : IsOpen (channel t) :=
  (channel_thick t).isOpen (by trop [])

end Inlet

/-!
## Collection

We start **in backward time** either at issue from
a ball of aperture labels, or at room startup from a wider pocket.
The aim is to reach a thin patch with preserved transverse labels
(within tolerance) before we begin pulling through the strain.
-/

namespace Collect

section

/-- Two backward trips: the actual issue diagnosis and the pocket variant. -/
inductive Trip
| issue | pocket

variable [Params]

/-- Label width in aperture coordinates. -/
abbrev width := scalePowerNorm (-Ex.side / 2)

/-- Wider transverse extent for pockets. -/
abbrev rim := Real.exp (-0.35 * Guard.rfLog)

def stop : Trip → 𝓡
  | .issue => 1
  | .pocket => switchTime

abbrev times (k : Trip) := Icc seam (stop k)

/-- Endpoint labels, in aperture coordinates. -/
def patch : Trip → Set AsymptoticVector3
  | .issue => closedBall 0 width
  | .pocket => {x | ‖x‖ ≤ ‖J‖ ^ 3 ∧ ‖plane x‖ ≤ rim}

/-- A buffer where the returning particles are confined. -/
def zone : Set AsymptoticVector3 :=
  {x | ‖x‖ ≤ ‖rStar‖ * Real.exp 0.16 ∧ ‖plane x‖ ≤ ‖rStar‖ * rim}

/-- A solver from the two different endpoint conventions.
`fast` is a spatial jet condition on the velocity inside the zone. -/
class Barge where
  fast : Wind → Prop
  solve : Trip → Wind → 𝓡 → AsymptoticVector3 → AsymptoticVector3

export Barge (fast solve)

variable [Barge]

structure Accept (v : Wind) : Prop where
  ni : NearlyInternalOn (Function.uncurry v) (Icc seam 1 ×ˢ zone)
  reg : ∀ t ∈ Icc seam 1, RegularOn (v t) zone
  fast : fast v

structure Solution (k : Trip) (v : Wind) : Prop where
  endpoint : ∀ x ∈ patch k, solve k v (stop k) x = center (stop k) + rStar • x
  ni : NearlyInternalOn (Function.uncurry (solve k v)) (times k ×ˢ patch k)
  reg : ∀ t ∈ times k, RegularOn (solve k v t) (patch k)
  traj : ∀ x ∈ patch k, CTraj v (fun t => solve k v t x) (times k)
  zone : ∀ t ∈ times k, MapsTo (solve k v t) (patch k) zone
  close : ∀ x ∈ patch k,
    ‖plane (solve k v seam x) - rStar • plane x‖ ≤ ‖rStar‖ * Real.exp (-0.6 * Ex.g)

/-- Solver for collection. Its `fast` condition allows adding a
small velocity priced on a narrow width. Solver dependence includes
disc-varying endpoints within a small step. -/
class Law : Prop where
  nearby {v v'} : fast v →
    (∀ t ∈ Icc seam 1, ∀ y ∈ zone,
      JetBound (closedBall 0 (‖rStar‖ * width)) (v' t - v t) y (scalePowerNorm (-0.2))) → fast v'
  solution (k) {v} : Accept v → Solution k v
  disc (k) {v : 𝓡 → Wind} {x : 𝓡 → AsymptoticVector3} :
    (∀ z, ‖z‖ < 1 → Accept (v z)) →
    (∀ t ∈ Icc seam 1, ∀ y ∈ zone, Disc (fun z => v z t y)) →
    Disc x → x 0 ∈ patch k → (∀ z, ‖z‖ < 1 → ‖x z - x 0‖ ≤ width) →
    ∀ t ∈ times k, Disc (fun z => solve k (v z) t (x z))

end

open ChamberSolution ThroughLayer
open scoped FastPack

variable [Params] [Capacity] [Stress] [Annals]

/-- On trial solutions the combined layer satisfies the `fast` condition,
and comes with clearance and rigidity. -/
class Gather [Barge] : Prop where
  speed {p : Prompt} : p.OK → fast (Annals.layer p).combined
  rig {s x} : s ∈ Icc seam 1 → x ∈ zone →
    RigOn (fun p : Prompt => (Annals.layer p).combined s x) promptSet
  vacuum {p : Prompt} {s x σ} : p.OK → s ∈ Icc seam 1 → x ∈ zone → σ ∈ disk →
    Annals.layer p (s, σ) x = 0

end Collect

theorem thickness {r a b : ℝ} (ha : r ≤ a) (hb : r ≤ b) :
    Thick r {x | ‖x‖ ≤ a ∧ ‖plane x‖ ≤ b} := by
  rintro x ⟨hx, hx'⟩ y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  refine ⟨um_transfer hx hy ha, um_transfer hx' ?_ hb⟩
  rw [← plane_sub]
  exact (norm_plane_le _).trans hy

variable [Params]

abbrev collecting := Icc seam 1

theorem in_second : collecting ⊆ ChamberSolution.second :=
  fun _ h => ⟨ChamberSolution.after_of_le h.1, le_mem_collar (h.2.trans one_lt_last.le)⟩

abbrev pond (_ : 𝓡) := Collect.zone

theorem pond_thick [FarApart] (t) : Thick (fee 266)⁻¹ (pond t) :=
  thickness (by trop []) (by trop [])

/-! ## Seam timing -/

theorem seam_lt_switch [FarApart] : seam < Guard.switchTime := by
  rw [seam, Guard.switchTime, phi, neg_div, ← sub_eq_add_neg, sub_lt_sub_iff_left]
  by_contra! h
  trop [AsymptoticField.norm_mono t0_pos.le h]

namespace Collect.Trip

theorem collects [FarApart] (k : Trip) : seam ≤ stop k := by
  cases k
  · exact (seam_lt_switch.trans Guard.switchTime_lt_one).le
  exact seam_lt_switch.le

theorem times_sub (k : Trip) : times k ⊆ collecting := by
  cases k
  · exact subset_rfl
  exact Icc_subset_Icc_right Guard.switchTime_lt_one.le

end Collect.Trip

/-!
## Inverse return

The full voyage and measurement procedure; the solver zones
allow pricing velocities even on buffers.
-/

def Through (I : Set 𝓡) (d : 𝓡 → Set AsymptoticVector3) (p : 𝓡 → AsymptoticVector3 → Prop) : Prop :=
  ∀ t ∈ I, ∀ x ∈ d t, p t x

def FieldDisc (I : Set 𝓡) (d : 𝓡 → Set AsymptoticVector3) (w : 𝓡 → Wind) : Prop :=
  Through I d (fun t x => Disc (fun z => w z t x))

abbrev Priced (I : Set 𝓡) (d : 𝓡 → Set AsymptoticVector3) :=
  Sound I d (fee 266)⁻¹ (fee 266)

structure Strains [MovingLoop.Contraction] [MovingLoop.Score]
    [MovingLoop.Track] (v : Wind) : Prop where
  accept : Inlet.Accept v
  price : Priced Inlet.times channel v

structure Gathers [Collect.Barge] (v : Wind) : Prop where
  fast : Collect.fast v
  price : Priced collecting pond v

namespace Voyage

variable [Fleet] [MovingLoop.Contraction]

/-- Solver inputs, region by region. -/
structure Accept [MovingLoop.Score] [MovingLoop.Track] [Collect.Barge] (w : Voyage) : Prop where
  lay : firstDeck.Accept layTimes w.lay
  shuttle : secondDeck.Accept shuttleTimes w.shuttle
  strains : Strains w.late
  gathers : Gathers w.late

/-- Test the input on a disc: at fixed time and point on the solver zones. -/
structure Plot (w : 𝓡 → Voyage) : Prop where
  lay : FieldDisc layTimes firstDeck.zone (fun z => (w z).lay)
  shuttle : FieldDisc shuttleTimes secondDeck.zone (fun z => (w z).shuttle)
  inlet : FieldDisc Inlet.times channel (fun z => (w z).late)
  collection : FieldDisc collecting pond (fun z => (w z).late)

/-- In fact these phase fields give one field in the parent frame.
The field in the child frame is zero through arrival.
`free` allows noting a clearance condition on the specified zones. -/
structure Lands (w : Voyage) (v u : Wind) (free : 𝓡 → AsymptoticVector3 → Prop) : Prop where
  lay : Through layTimes firstDeck.zone (fun t x => v t x = w.lay t x ∧ free t x)
  shuttle : Through shuttleTimes secondDeck.zone
    (fun t x => v t x = w.shuttle t x ∧ free t x)
  inlet : Through Inlet.times channel (fun t x => v t x = w.late t x ∧ free t x)
  collection : Through collecting pond (fun t x => v t x = w.late t x ∧ free t x)
  child : EqOn u 0 childTimes

end Voyage

/-- Location through both types of trips. -/
structure Location (I : Set 𝓡) (L : Set AsymptoticVector3) (map : Wind) : Prop where
  size : ∀ t ∈ I, ∀ x ∈ L, ‖map t x‖ ≤ ‖rSide‖
  far : ∀ t ∈ layTimes, ∀ x ∈ L, ‖map t x‖ = ‖rSide‖

/-- Close to the side point and still closer (in axial coordinate)
to the shore graph. -/
def OnGraph (l : Shore) (x : AsymptoticVector3) : Prop :=
  ‖toSide x‖ ≤ wi 2 ∧ ‖toSide x 2 - l.g (toSide x)‖ ≤ (e 193)⁻¹

abbrev pocketTimes := Icc tBack switchTime
abbrev ovalLabels := Collect.patch .pocket

/-- The wider, inverse-ellipsoid estimate. -/
structure Landfall (l : Shore) (v map : Wind) : Prop where
  rides : Rides pocketTimes ovalLabels (fee 266) v map
  endpt : ∀ x ∈ ovalLabels,
    map switchTime x = center switchTime + rStar • x
  loc : Location pocketTimes ovalLabels map
  near : ∀ x ∈ ovalLabels, OnGraph l (map tBack x)

/-- Measuring the return, before resolving final match. -/
class Compass where
  measure : Voyage → ReturnData

section

open Compass
variable [Site] [Fleet] [MovingLoop.Contraction] [MovingLoop.Score] [MovingLoop.Track] [Collect.Barge]

/-- Measure on suitable phase fields; the return always meets the
geometric criteria, and varies analytically along discs. After matching,
the corresponding actual paths through these phases work with a single
velocity throughout (in each frame), affording a diagnosis. -/
class CompassLaw [Compass] : Prop where
  cove {w} : Voyage.Accept w → Cove Site.shore (measure w)
  disc {w} : (∀ z, ‖z‖ < 1 → Voyage.Accept (w z)) → Voyage.Plot w →
    CoveDisc (measure ∘ w)
  issues {w v u free} : Voyage.Accept w → w.Lands v u free →
    ∃ c : Chart,
      Diagnoses (fee 266) Site.shore v u c ∧
      c.inverse = measure w ∧
      Location parentTimes coveBall c.parent ∧
      Through parentTimes (fun t => tube coveBall (fee 266)⁻¹ (c.parent t)) free
  pockets {w v u free} : Voyage.Accept w → w.Lands v u free →
    ∃ map, Landfall Site.shore v map

end

section

open Transfer

/-- Pocket measurement on the final winds. -/
class Reaches [Capacity] [Nominal] [Stress] [Event] : Prop where
  pocket : ∃ map, Landfall Nominal.shore (combo + regular) map

end

/-! ## Label geometry across the trips -/

/-- Disc-motion step for trip labels. -/
abbrev ripple := (e 170)⁻¹

namespace Collect.Trip

/-- Overall label set. On the issue trip these labels are at
**arrival**, not at issue itself. -/
def labels : Trip → Set AsymptoticVector3
  | .issue => coveBall
  | .pocket => ovalLabels

/-- When starting the issue trip, scale from CW units.
This accounts for no motion until arrival in the child frame,
unit change between frames, and using aperture units in the aperture. -/
def factor : Trip → 𝓡
  | .issue => rSide / Rc
  | .pocket => 1

variable (k : Trip)

/-- Endpoint label for collection. -/
def ticket (x : AsymptoticVector3) := k.factor • x

variable [FarApart]

theorem thick : Thick ripple k.labels := by
  cases k
  · exact Thick.closedBall (by trop [])
  exact thickness (by trop []) (by trop [])

theorem labels_open : IsOpen k.labels := k.thick.isOpen (by trop [])

theorem valid : MapsTo k.ticket k.labels (patch k) := by
  cases k
  · intro x hx
    apply mem_closedBall_zero_iff.mpr
    rw [ticket, factor]
    have b : ‖x‖ ≤ wi 0.70 := mem_closedBall_zero_iff.mp hx
    trop [b]
  intro x hx
  rwa [ticket, factor, one_smul]

theorem vary {x y} (h : ‖x - y‖ ≤ ripple) :
    ‖k.ticket x - k.ticket y‖ ≤ ripple := by
  rw [ticket, ticket, ← smul_sub]
  cases k <;> rw [factor] <;> trop [h]

theorem transverse {x} (h : x ∈ k.labels) : ‖plane (k.ticket x)‖ ≤ rim := by
  have b := k.valid h
  cases k
  · exact (norm_plane_le _).trans ((mem_closedBall_zero_iff.mp b).trans (by trop []))
  exact b.2

/-! ## Predicted geometry -/

variable [MovingLoop.Contraction]

/-- Corresponding nominal argument for the inlet profile. -/
def aim (x) :=
  (MovingLoop.shrink seam)⁻¹ • (rStar • k.ticket x)

omit [FarApart] in
theorem aim_issue (x) :
    issue.aim x = (rSide / Nscl / MovingLoop.shrink seam) • x := by
  rw [aim, ticket, factor, rStar, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (Rc / _), div_mul_div_cancel₀ Rc_pos.ne', mul_comm,
    ← div_eq_mul_inv]

theorem aim_small {x} (h : x ∈ k.labels) : ‖plane (k.aim x)‖ ≤ rim := by
  rw [aim, plane_smul, plane_smul, norm_smul, norm_inv, Inlet.shrink_seam]
  trop [k.transverse h]

theorem aim_in {x} (h : x ∈ k.labels) : plane (k.aim x) ∈ Inlet.patch :=
  mem_closedBall_zero_iff.mpr ((k.aim_small h).trans (by trop []))

theorem aim_vary {x y} (h : ‖x - y‖ ≤ ripple) :
    ‖plane (k.aim x) - plane (k.aim y)‖ ≤ ripple := by
  rw [← plane_sub, aim, aim, ← smul_sub, ← smul_sub]
  apply (norm_plane_le _).trans
  rw [norm_smul, norm_inv, Inlet.shrink_seam]
  trop [k.vary h]

wvariable MovingLoop.Track

/-- Predicted offset in slot units from the side point. -/
def offset (x : AsymptoticVector3) := Inlet.profile (k.aim x)

wvariable Inlet.Law

theorem offset_small {x} (h : x ∈ k.labels) : ‖k.offset x‖ ≤ rim :=
  (Inlet.Law.size _ (k.aim_in h)).trans (k.aim_small h)

/-- Sufficient accuracy implies the graph test. -/
theorem onGraph {x y} (h : x ∈ k.labels)
    (hy : ‖(y - pSide) - k.offset x‖ ≤ (e 162)⁻¹) :
    OnGraph Site.shore y := by
  let z := rSide⁻¹ • k.offset x
  have height : z 2 = Site.shore.g z :=
    Inlet.Law.graph _ ((k.aim_small h).trans (by trop []))
  have dist : ‖toSide y - z‖ ≤ (e 193)⁻¹ := by
    unfold z toSide
    rw [← smul_sub]
    trop [hy]
  constructor
  · have b : ‖z‖ ≤ wi 2 := by unfold z; trop [k.offset_small h]
    exact um_transfer b dist (by trop [])
  have v := (norm_le_pi_norm (toSide y - z) 2).trans dist
  rw [Pi.sub_apply, height] at v
  exact um_trans' v ((Site.good.lip _ _).trans dist)

end Collect.Trip

namespace Inlet

/-- Convert an actual position at the seam to label coordinates. -/
def landing [MovingLoop.Contraction] :=
  tubeL (MovingLoop.shrink seam)⁻¹

variable [MovingLoop.Contraction]

theorem pos_landing (x) : pos seam (landing x) = x := by
  rw [pos_eq]
  exact tube_cancel (MovingLoop.Contraction.pos seam).ne' x

variable [FarApart]

/-- Inlet endpoint from collection has its transverse part under
control, while the whole zone is axially tiny. -/
theorem landing_close (k : Collect.Trip) {x y} (hy : y ∈ Collect.zone)
    (h : ‖plane y - rStar • plane (k.ticket x)‖ ≤ ‖rStar‖ * Real.exp (-0.6 * Ex.g)) :
    ‖landing y - plane (k.aim x)‖ ≤ (e 155)⁻¹ := by
  rw [landing, tubeL_apply, Collect.Trip.aim, plane_smul, plane_smul,
    add_sub_right_comm, ← smul_sub]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [norm_smul, norm_inv, shrink_seam]
    trop [h]
  · rw [vertical_apply, Pi.norm_single]
    exact (norm_le_pi_norm y 2).trans (hy.1.trans (by trop []))

end Inlet

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
