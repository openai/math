module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.MeasuringInverseReturn
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Perturb
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The compass: four crossings to measure the inverse return (Paper II A18.6)

Each piece of the return provides paths that ride a velocity field
on a prescribed zone. We only verify this *after* assembling the
pieces — we then have the full paths, and the labels on which to
estimate derivatives (using rigidity).

This file sets up what we'll thus want from the pieces (`Follows`
plus disc behavior). Also works out what this means for a passage
through a packing operation.

* `Deck` solver: solve one stretch (small variation from
  the packing program alone).
* `Trip.sails`: starting from the endpoint in the collecting phase,
  generate paths back through all four phases. At the transition into
  the straining phase the new labels are accurately known: the
  transverse error was controlled on the aperture scale. Thus we
  recover its nominal profile to excellent accuracy — and this is
  carried through packing, giving the known-graph geometry.
* `Trip.disc`: replay with moving fields and labels. In particular,
  since these profile estimates give the intermediate packing labels
  to a known radius, they are OK for composition on discs.
* `Trip.crosses`: ride on each interval with derivative estimates.
  Switch transports in case of an actual solution.
* `Voyage.cove`: for the issue trip, return chart in both frames;
  determinant, analyticity, geometry, even on trials.
* Thus we have a compass, measuring this return and recovering both
  it and the pocket paths.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Return

open ChamberSolution (entry_seam)
open Analysis.AsymptoticField Set Metric Slot TwoRegionControl
open scoped FastCol

section
variable [Scale] [Params]

section Follow

/-- Single passage on a speed field, before charging the buffer
or derivatives. -/
structure Follows (I : Set 𝓡) (L : Set AsymptoticVector3) (d : 𝓡 → Set AsymptoticVector3)
    (v F : Wind) : Prop where
  ni : NearlyInternalOn (Function.uncurry F) (I ×ˢ L)
  reg : ∀ t ∈ I, RegularOn (F t) L
  traj : ∀ x ∈ L, CTraj v (fun t => F t x) I
  size : ∀ t ∈ I, ∀ x ∈ L, ‖F t x‖ ≤ ‖rSide‖
  in_zone : ∀ t ∈ I, MapsTo (F t) L (d t)

/-- Paths after paying for derivatives and a tube. -/
structure Crossing (I : Set 𝓡) (L : Set AsymptoticVector3) (d : 𝓡 → Set AsymptoticVector3)
    (v F : Wind) : Prop where
  rides : Rides I L (fee 266) v F
  tube : ∀ t ∈ I, tube L (fee 266)⁻¹ (F t) ⊆ d t

variable {I : Set 𝓡} {L L' : Set AsymptoticVector3} {d : 𝓡 → Set AsymptoticVector3} {v F F' : Wind}

theorem Follows.relabel (h : Follows I L d v F) {l : AsymptoticVector3 → AsymptoticVector3}
    (hl : RegularOn l L') (hm : MapsTo l L' L) :
    Follows I L' d v (fun t => F t ∘ l) where
  ni := h.ni.comp
    (NearlyInternalOn.id.fst.prod (hl.ni.comp NearlyInternalOn.id.snd (fun _ hx => hx.2)))
    (fun _ hx => ⟨hx.1, hm hx.2⟩)
  reg _ ht := (h.reg _ ht).comp hl hm
  traj _ hx := h.traj _ (hm hx)
  size _ ht _ hx := h.size _ ht _ (hm hx)
  in_zone _ ht := (h.in_zone _ ht).comp hm

theorem Follows.congr (h : Follows I L d v F) (he : ∀ t ∈ I, EqOn (F' t) (F t) L) :
    Follows I L d v F' where
  ni := h.ni.congr fun _ hp => he _ hp.1 hp.2
  reg _ ht := (h.reg _ ht).congr (he _ ht)
  traj _ hx := (h.traj _ hx).congr fun _ ht => he _ ht hx
  size _ ht _ hx := by rw [he _ ht hx]; exact h.size _ ht _ hx
  in_zone _ ht _ hx := by rw [he _ ht hx]; exact h.in_zone _ ht hx

/-- Small label balls admit disc testing. -/
def Shiny (I : Set 𝓡) (L : Set AsymptoticVector3) (F : Wind) :=
  ∀ t ∈ I, ∀ x ∈ L, RigOn (F t) (ball x ripple)

theorem Follows.crossing [FarApart] (h : Follows I L d v F)
    (rig : Shiny I L F) (price : Priced I d v)
    (labels : Thick ripple L) (thick : ∀ t, Thick (fee 266)⁻¹ (d t)) :
    Crossing I L d v F := by
  have buffers := fun t ht => (thick t).tube_sub (h.in_zone t ht)
  refine ⟨⟨h.ni, h.reg, ?_, price.mono subset_rfl buffers le_rfl le_rfl, h.traj⟩, buffers⟩
  intro t ht x hx
  have sub := ball_subset_closedBall.trans (labels x hx)
  exact (cjet_of_rigOn_ball (by trop []) (rig t ht x hx)
    ((h.reg t ht).ni.mono sub)
    (fun y hy => (h.size t ht _ (sub hy)).trans (show _ ≤ fee 266 by trop []))).mono_set
      (fun _ hy => (mem_closedBall_zero_iff.mp hy).trans (by trop []))

/-- In the actual field, re-certified with zone given by the freedom condition. -/
theorem Crossing.cleared {u : Wind} {free : 𝓡 → AsymptoticVector3 → Prop} (h : Crossing I L d v F)
    (g : Through I d (fun t x => u t x = v t x ∧ free t x)) :
    Crossing I L (fun t => {x | free t x}) u F where
  rides := h.rides.switch (Real.exp_pos _) fun t ht x hx => (g t ht x (h.tube t ht hx)).1
  tube t ht x hx := (g t ht x (h.tube t ht hx)).2

theorem Crossing.join {a b c : 𝓡} (h : Crossing (Icc a b) L d v F)
    (k : Crossing (Icc b c) L d v F) : Crossing (Icc a c) L d v F :=
  ⟨h.rides.join k.rides, adjacent h.tube k.tube⟩

end Follow

/-! ## Deck crossing -/

namespace Deck

abbrev pass : Set AsymptoticVector3 := ball 0 1

structure Carries (d : Deck) (a b : 𝓡) : Prop where
  portage : Portage a b d.v d.map
  le : a ≤ b
  times : Icc a b ⊆ Icc 0 Slot.last

variable [FarApart]

/-- In this label domain both thickness and spatial width are at least `ripple`. -/
abbrev budget : Relay.Budget where
  L := pass
  A := e 175
  b := (e 175)⁻¹
  ε := (e 160)⁻¹
  r := ripple
  thick := Thick.ball (by trop [])
  one_le := by trop []
  nonneg := by trop []
  error := by trop []
  buffer := le_rfl
  pos := by trop []
  rad := by trop []
  compose := by trop []
  small := by trop []

def stretch (d : Deck) (a b : 𝓡) : Relay.Stretch budget :=
  ⟨a, b, d.v, d.map⟩

def solve (d : Deck) (a b : 𝓡) : Wind → Wind := (d.stretch a b).solve

structure Solution (d : Deck) (a b : 𝓡) (w : Wind) : Prop where
  follows : Follows (Icc a b) pass d.zone w (d.solve a b w)
  stop : EqOn (d.solve a b w b) (d.map b) pass
  near : ∀ x ∈ pass, ‖(d.solve a b w a x - pSide) - x‖ ≤ (e 162)⁻¹

variable {a b : 𝓡} {d : Deck} {w : Wind}

theorem Carries.valid (h : d.Carries a b) : (d.stretch a b).Valid where
  le := h.le
  times := h.times
  ni := h.portage.ni
  reg := h.portage.reg
  jet _ ht _ hx := h.portage.jet _ ht _ (mem_ball_zero_iff.mp hx)
  traj _ hx := h.portage.traj _ (mem_ball_zero_iff.mp hx)
  det := ⟨1, by trop [], fun _ ht _ hx => h.portage.det _ ht _ (mem_ball_zero_iff.mp hx)⟩

theorem admits (hw : d.Accept (Icc a b) w) : (d.stretch a b).Admits w :=
  hw.mono subset_rfl
    (fun t _ => (d.thick t (by trop [])).tube_sub
      (fun _ hx => d.in_zone t (mem_ball_zero_iff.mp hx)))
    (by trop []) le_rfl

theorem Carries.solution (h : d.Carries a b)
    (hw : d.Accept (Icc a b) w) : d.Solution a b w := by
  have v := h.valid
  have g := admits hw
  have visit {t} (ht : t ∈ Icc a b) {x} (hx : x ∈ pass) :
      ‖(d.stretch a b).label w t x‖ < 1 :=
    mem_ball_zero_iff.mp ((v.slide g ht).maps hx)
  refine ⟨⟨v.ni_solve g, fun _ => v.reg_solve g, fun _ => v.traj_solve g,
    fun _ ht _ hx => h.portage.loc _ ht _ (visit ht hx),
    fun _ ht _ hx => d.in_zone _ (visit ht hx)⟩, ?_, ?_⟩
  · exact fun x hx => congrArg (d.map b) (v.endpoint g hx)
  · intro x hx
    have ha := left_mem_Icc.mpr h.le
    change ‖(d.map a _ - _) - _‖ ≤ _
    rw [h.portage.start _ (visit ha hx), add_sub_cancel_left]
    exact ((v.slide g ha).diff _ hx).norm.trans (by trop [])

theorem Carries.disc (h : d.Carries a b)
    {v : 𝓡 → Wind} {x : 𝓡 → AsymptoticVector3}
    (hw : ∀ z, ‖z‖ < 1 → d.Accept (Icc a b) (v z))
    (hd : FieldDisc (Icc a b) d.zone v)
    (hx : Disc x) (hp : x 0 ∈ pass)
    (hm : ∀ z, ‖z‖ < 1 → ‖x z - x 0‖ ≤ ripple) :
    ∀ t ∈ Icc a b, Disc (fun z => d.solve a b (v z) t (x z)) :=
  h.valid.disc (fun z hz => admits (hw z hz))
    (fun t ht _ hy => hd t ht _ (d.in_zone _ (mem_ball_zero_iff.mp hy)))
    hx hp hm

theorem priced {I : Set 𝓡} (hw : d.Accept I w) (m : d.Mild I) :
    Priced I d.zone w := by
  have h := hw.add m
  rw [sub_add_cancel] at h
  exact h.mono subset_rfl (fun _ _ => subset_rfl) (by trop []) (by trop [])

end Deck

/-! ## The trips -/

open Collect (Trip)
open JoinedLayer (Tick)

def window (k : Trip) := Icc tBack (Collect.stop k)

theorem four {k} {P : 𝓡 → Prop}
    (a : ∀ t ∈ layTimes, P t)
    (b : ∀ t ∈ shuttleTimes, P t)
    (c : ∀ t ∈ Inlet.times, P t)
    (d : ∀ t ∈ Collect.times k, P t) :
    ∀ t ∈ window k, P t := adjacent (adjacent (adjacent a b) c) d

theorem lay_len [Tick] : tBack < Slot.flip := Tick.rt.lt.trans Tick.tip.lt

section
variable [Tick] [Fleet] [FleetLaw]

theorem first_carries : firstDeck.Carries tBack Slot.flip where
  portage := FleetLaw.lay.toPortage
  times := Icc_subset_Icc watch.back_pos.le
    ((Tick.fold.trans Tick.arch).le.trans onset_lt_last.le)
  le := lay_len.le

theorem second_carries : secondDeck.Carries Slot.flip ChargingGeometry.entry where
  portage := FleetLaw.shuttle
  times := Icc_subset_Icc (watch.back_pos.le.trans lay_len.le)
    (Tick.arch.le.trans onset_lt_last.le)
  le := Tick.fold.le

end

namespace Collect.Trip

variable (k : Collect.Trip) (w : Voyage)
variable [Collect.Barge] [MovingLoop.Contraction] [Fleet]

/-- Build the trip recursively (back in time). At each seam
convert position to a label for the next leg. -/
def pondPath (t) := Collect.solve k w.late t ∘ k.ticket

def landing := Inlet.landing ∘ pondPath k w ChamberSolution.seam

def inletPath (t) := Inlet.solve w.late t ∘ landing k w

def boarding := inletPath k w ChargingGeometry.entry

variable [FarApart]

def shuttlePath (t) := secondDeck.solve Slot.flip ChargingGeometry.entry w.shuttle t ∘ boarding k w

def transfer (x) := shuttlePath k w Slot.flip x - pSide

def layPath (t) := firstDeck.solve tBack Slot.flip w.lay t ∘ transfer k w

def path (t) :=
  if t < Slot.flip then layPath k w t
  else if t < ChargingGeometry.entry then shuttlePath k w t
  else if t < ChamberSolution.seam then inletPath k w t
  else pondPath k w t

variable [MovingLoop.Score] [MovingLoop.Track]

/-- Taking the two late legs, through the strain. -/
structure Approach : Prop where
  collection : Follows (times k) k.labels pond w.late (k.path w)
  endpoint : ∀ x ∈ k.labels,
    k.path w (stop k) x = center (stop k) + rStar • k.ticket x
  land : MapsTo (k.landing w) k.labels Inlet.patch
  inlet : Follows Inlet.times k.labels channel w.late (k.path w)
  board_near : ∀ x ∈ k.labels, ∀ y ∈ k.labels,
    ‖k.boarding w x - k.offset y‖ ≤
      max ‖plane (k.aim x) - plane (k.aim y)‖ (e 155)⁻¹

/-- What we need of the pasted paths, before the derivative estimate.
We keep the validity of the intermediate labels to replay with discs. -/
structure Sails : Prop extends Approach k w where
  lay : Follows layTimes k.labels firstDeck.zone w.lay (k.path w)
  shuttle : Follows shuttleTimes k.labels secondDeck.zone w.shuttle (k.path w)
  near : ∀ x ∈ k.labels,
    ‖(k.path w tBack x - pSide) - k.offset x‖ ≤ (e 162)⁻¹
  boards : MapsTo (k.boarding w) k.labels Deck.pass
  transfers : MapsTo (k.transfer w) k.labels Deck.pass
  transfer_near : ∀ x ∈ k.labels,
    ‖k.transfer w x - k.boarding w x‖ ≤ (e 162)⁻¹

variable {k w}

omit [FarApart] in
theorem collecting_ok (h : w.Accept) : Collect.Accept w.late where
  ni := h.gathers.price.ni.mono (fun _ hp => ⟨hp.1, hp.2⟩)
  reg := h.gathers.price.reg
  fast := h.gathers.fast

section
variable [Tick] {t : 𝓡}

omit [MovingLoop.Score] [MovingLoop.Track]

theorem path_col (ht : t ∈ times k) : k.path w t = k.pondPath w t := by
  have ha := entry_seam.le.trans ht.1
  rw [path, ite_eq_right (Tick.fold.le.trans ha).not_gt,
    ite_eq_right ha.not_gt, ite_eq_right ht.1.not_gt]

theorem path_in (ha : ChargingGeometry.entry ≤ t) (hb : t < ChamberSolution.seam) :
    k.path w t = k.inletPath w t := by
  rw [path, ite_eq_right (Tick.fold.le.trans ha).not_gt, ite_eq_right ha.not_gt, ite_eq_left hb]

omit [Tick]

theorem path_shuttle (ha : Slot.flip ≤ t) (hb : t < ChargingGeometry.entry) :
    k.path w t = k.shuttlePath w t := by
  rw [path, ite_eq_right ha.not_gt, ite_eq_left hb]

theorem path_lay (ht : t < Slot.flip) : k.path w t = k.layPath w t := by
  rw [path, ite_eq_left ht]

end

wvariable Tick Collect.Law Inlet.Law

theorem approach (k : Trip) (h : w.Accept) : k.Approach w := by
  -- Solve the collecting phase, relabel for the trip in question.
  have c := Law.solution k (collecting_ok h)
  have i := Inlet.Law.solution h.strains.accept
  have ts : ChamberSolution.seam ∈ times k := left_mem_Icc.mpr k.collects
  have u : Follows (times k) (patch k) pond w.late (solve k w.late) :=
    ⟨c.ni, c.reg, c.traj, fun t ht _ hx => (c.zone t ht hx).1.trans (by trop []), c.zone⟩
  have v := u.relabel ((RegularOn.const _).smul RegularOn.id) k.valid
  have close (x) (hx : x ∈ k.labels) :
      ‖k.landing w x - plane (k.aim x)‖ ≤ (e 155)⁻¹ :=
    Inlet.landing_close k (v.in_zone _ ts hx) (c.close _ (k.valid hx))
  have land (x) (hx : x ∈ k.labels) : k.landing w x ∈ Inlet.patch :=
    mem_closedBall_zero_iff.mpr (by trop [close x hx, k.aim_small hx])
  -- Pasting uses the exact endpoint formula of the inlet solver.
  -- For board_near use the small landing error (plus plane variation to allow a
  -- second moving label; this estimate is there for replaying on discs).
  refine ⟨v.congr (fun _ ht x _ => congrFun (path_col ht) x), ?_, land, ?_, ?_⟩
  · rw [path_col (right_mem_Icc.mpr k.collects)]
    exact fun _ hx => c.endpoint _ (k.valid hx)
  · have zone (t) (ht : t ∈ Inlet.times) :
        MapsTo (Inlet.solve w.late t) Inlet.patch (channel t) :=
      fun _ hx => ⟨_, i.mem t ht hx, rfl⟩
    have j : Follows Inlet.times Inlet.patch channel w.late (Inlet.solve w.late) :=
      ⟨i.ni, i.reg, i.traj, fun t ht _ hx =>
        (Inlet.channel_size t (zone t ht hx)).trans (by trop []), zone⟩
    refine (j.relabel ((v.reg _ ts).clm Inlet.landing) land).congr ?_
    intro t ht x hx
    rcases ht.2.lt_or_eq with hb | rfl
    · exact congrFun (path_in ht.1 hb) x
    rw [path_col ts]
    change _ = Inlet.solve _ _ (k.landing w x)
    rw [Inlet.solve, i.endpoint _ (land x hx)]
    exact (Inlet.pos_landing _).symm
  · intro x hx y hy
    refine (i.entry _ (land x hx) _ (k.aim_in hy)).trans ?_
    rw [← sub_add_sub_cancel (k.landing w x) (plane (k.aim x)) (plane (k.aim y))]
    trop [close x hx]

variable [FleetLaw]

theorem sails (k : Trip) (h : w.Accept) : k.Sails w := by
  have a := k.approach h
  have close (x) (hx : x ∈ k.labels) :
      ‖k.boarding w x - k.offset x‖ ≤ (e 162)⁻¹ := by
    apply (a.board_near x hx x hx).trans
    rw [sub_self, norm_zero]
    trop []
  have board (x) (hx : x ∈ k.labels) : ‖k.boarding w x‖ < 1 := by
    trop [close x hx, k.offset_small hx]
  have bh : MapsTo (k.boarding w) k.labels Deck.pass :=
    fun x hx => mem_ball_zero_iff.mpr (board x hx)
  have reg : RegularOn (k.boarding w) k.labels := by
    have g := a.inlet.reg ChargingGeometry.entry (left_mem_Icc.mpr entry_seam.le)
    rwa [path_in le_rfl entry_seam] at g
  -- Now carrying back through shuttle. Translate to get transfer label for lay.
  -- Both must start near boarding + pSide: chain the two near estimates.
  have shuttle := second_carries.solution h.shuttle
  have s := shuttle.follows.relabel reg bh
  have shift (x) (hx : x ∈ k.labels) :
      ‖k.transfer w x - k.boarding w x‖ ≤ (e 162)⁻¹ := shuttle.near _ (bh hx)
  have th : MapsTo (k.transfer w) k.labels Deck.pass :=
    fun x hx => mem_ball_zero_iff.mpr (by trop [shift x hx, board x hx])
  have lay := first_carries.solution h.lay
  have l := lay.follows.relabel
    ((s.reg _ (left_mem_Icc.mpr Tick.fold.le)).sub (RegularOn.const pSide)) th
  refine ⟨a, l.congr ?_, s.congr ?_, ?_, bh, th, shift⟩
  · intro t ht x hx
    rcases ht.2.lt_or_eq with g | rfl
    · exact congrFun (path_lay g) x
    change _ = firstDeck.solve _ _ _ _ (k.transfer w x)
    rw [path_shuttle le_rfl Tick.fold.lt, lay.stop (th hx),
      FleetLaw.lay.stop _ (mem_ball_zero_iff.mp (th hx)), transfer, add_sub_cancel]
  · intro t ht x hx
    rcases ht.2.lt_or_eq with g | rfl
    · exact congrFun (path_shuttle ht.1 g) x
    change _ = secondDeck.solve _ _ _ _ (k.boarding w x)
    rw [path_in le_rfl entry_seam, shuttle.stop (bh hx), FleetLaw.arrive _ (board x hx)]
    rfl
  intro x hx
  rw [path_lay lay_len, layPath, Function.comp_apply]
  exact um_trans (lay.near _ (th hx)) (um_trans (shift x hx) (close x hx))

/-- Following through variable fields and labels on discs. -/
theorem disc (k : Trip) {w : 𝓡 → Voyage} {x : 𝓡 → AsymptoticVector3}
    (hw : ∀ z, ‖z‖ < 1 → (w z).Accept) (hd : Voyage.Plot w)
    (hx : Disc x) (hx0 : x 0 ∈ k.labels)
    (hm : ∀ z, ‖z‖ < 1 → ‖x z - x 0‖ ≤ ripple) :
    ∀ t ∈ window k, Disc (fun z => k.path (w z) t (x z)) := by
  have mem (z) (hz : ‖z‖ < 1) : x z ∈ k.labels :=
    k.thick.mem hx0 (hm z hz)
  have sail := fun z hz => k.sails (hw z hz)
  have zero : ‖(0 : 𝓡)‖ < 1 := by simp
  have c (t) (ht : t ∈ times k) : Disc (fun z => k.pondPath (w z) t (x z)) :=
    Law.disc k (fun z hz => collecting_ok (hw z hz)) hd.collection
      ((Disc.const _).smul hx) (k.valid hx0)
      (fun z hz => (k.vary (hm z hz)).trans (by trop [])) t ht
  have land : Disc (fun z => k.landing (w z) (x z)) :=
    (c _ (left_mem_Icc.mpr k.collects)).map Inlet.landing
  have i (t) (ht : t ∈ Inlet.times) : Disc (fun z => k.inletPath (w z) t (x z)) :=
    Inlet.Law.disc (fun z hz => (hw z hz).strains.accept)
      (fun s hs y hy => hd.inlet s hs _ ⟨y, hy, rfl⟩)
      land (fun z hz => (sail z hz).land (mem z hz)) t ht
  /- Control the packing label variations through the *fixed* profile at x 0. -/
  have board (z) (hz : ‖z‖ < 1) :
      ‖k.boarding (w z) (x z) - k.offset (x 0)‖ ≤ ripple :=
    ((sail z hz).board_near _ (mem z hz) _ hx0).trans
      (max_le (k.aim_vary (hm z hz)) (by trop []))
  have trans (z) (hz : ‖z‖ < 1) :
      ‖k.transfer (w z) (x z) - k.offset (x 0)‖ ≤ ripple :=
    um_trans (((sail z hz).transfer_near _ (mem z hz)).trans (by trop [])) (board z hz)
  have vary {f : 𝓡 → AsymptoticVector3} (b : ∀ z, ‖z‖ < 1 → ‖f z - k.offset (x 0)‖ ≤ ripple)
      (z) (hz : ‖z‖ < 1) : ‖f z - f 0‖ ≤ ripple :=
    um_trans' (b z hz) (b 0 zero)
  have s (t) (ht : t ∈ shuttleTimes) : Disc (fun z => k.shuttlePath (w z) t (x z)) :=
    second_carries.disc (fun z hz => (hw z hz).shuttle) hd.shuttle
      (i _ (left_mem_Icc.mpr entry_seam.le)) ((sail 0 zero).boards hx0) (vary board) t ht
  have l (t) (ht : t ∈ layTimes) : Disc (fun z => k.layPath (w z) t (x z)) :=
    first_carries.disc (fun z hz => (hw z hz).lay) hd.lay
      ((s _ (left_mem_Icc.mpr Tick.fold.le)).sub (Disc.const pSide))
      ((sail 0 zero).transfers hx0) (vary trans) t ht
  intro t ht
  rcases lt_or_ge t Slot.flip with h | h
  · simpa only [path_lay h] using (l t ⟨ht.1, h.le⟩)
  rcases lt_or_ge t ChargingGeometry.entry with g | g
  · simpa only [path_shuttle h g] using (s t ⟨h, g.le⟩)
  rcases lt_or_ge t ChamberSolution.seam with e | e
  · simpa only [path_in g e] using (i t ⟨g, e.le⟩)
  have tc : t ∈ times k := ⟨e, ht.2⟩
  simpa only [path_col tc] using (c t tc)

theorem shiny (k : Trip) (hw : w.Accept) : Shiny (window k) k.labels (k.path w) := by
  intro t ht x hx y hy hm
  have tick (z) (hz : ‖z‖ < 1) : ‖y z - x‖ ≤ ripple := by
    simpa [dist_eq_norm] using (mem_ball.mp (hm z hz)).le
  have y0 : y 0 ∈ k.labels :=
    k.thick _ hx (ball_subset_closedBall (hm 0 (by simp)))
  have var (z) (hz : ‖z‖ < 1) : ‖y z - y 0‖ ≤ ripple :=
    um_trans' (tick z hz) (tick 0 (by simp))
  have hd : Voyage.Plot (fun _ => w) := by
    constructor <;> exact fun _ _ _ _ => Disc.const _
  exact k.disc (fun _ _ => hw) hd hy y0 var t ht

/-- Paths on each interval ride with buffers, even when
trial fields are discontinuous across a seam. -/
structure Crosses (k : Trip) (w : Voyage) : Prop where
  lay : Crossing layTimes k.labels firstDeck.zone w.lay (k.path w)
  shuttle : Crossing shuttleTimes k.labels secondDeck.zone w.shuttle (k.path w)
  inlet : Crossing Inlet.times k.labels channel w.late (k.path w)
  collection : Crossing (times k) k.labels pond w.late (k.path w)

theorem crosses (k : Trip) (hw : w.Accept) : k.Crosses w := by
  have r := k.sails hw
  have a := lay_len.le
  have b := Tick.fold.le
  have c := entry_seam.le
  have d := k.collects
  have small : (fee 266)⁻¹ < 1 := by trop []
  have rig := k.shiny hw
  exact {
    lay := r.lay.crossing (fun _ ht => rig _ ⟨ht.1, ht.2.trans (b.trans (c.trans d))⟩)
      (Deck.priced hw.lay FleetLaw.lay_mild) k.thick (fun t => firstDeck.thick t small)
    shuttle := r.shuttle.crossing
      (fun _ ht => rig _ ⟨a.trans ht.1, ht.2.trans (c.trans d)⟩)
      (Deck.priced hw.shuttle FleetLaw.shuttle_mild) k.thick
      (fun t => secondDeck.thick t small)
    inlet := r.inlet.crossing
      (fun _ ht => rig _ ⟨(a.trans b).trans ht.1, ht.2.trans d⟩)
      hw.strains.price k.thick Inlet.channel_thick
    collection := r.collection.crossing
      (fun _ ht => rig _ ⟨((a.trans b).trans c).trans ht.1, ht.2⟩)
      (hw.gathers.price.mono k.times_sub (fun _ _ => subset_rfl) le_rfl le_rfl)
      k.thick pond_thick }

theorem cleared {v u free} (k : Trip) (hw : w.Accept) (h : w.Lands v u free) :
    Crossing (window k) k.labels (fun t => {x | free t x}) v (k.path w) := by
  have r := k.crosses hw
  exact (((r.lay.cleared h.lay).join (r.shuttle.cleared h.shuttle)).join
    (r.inlet.cleared h.inlet)).join (r.collection.cleared
      (fun t ht => h.collection t (k.times_sub ht)))

theorem location (k : Trip) (hw : w.Accept) :
    Location (window k) k.labels (k.path w) := by
  have r := k.sails hw
  refine ⟨four r.lay.size r.shuttle.size r.inlet.size r.collection.size, ?_⟩
  intro t ht x hx
  exact lay_zone ht (r.lay.in_zone t ht hx)

end Collect.Trip

/-! ## Reading the chart -/

namespace Voyage

open Collect.Trip (issue pocket)

theorem preserved {a b : 𝓡} {F v : Wind}
    (h : Rides (Icc a b) coveBall (fee 266) v F) : Preserved coveBall a b F :=
  h.preserved (Real.exp_pos _) isOpen_coveBall

/-- No motion before arrival in the child. -/
def enter (_ : 𝓡) (x : AsymptoticVector3) := rSide • x

variable [FarApart]

theorem enter_follow : Follows childTimes coveBall (fun _ => univ) 0 enter where
  ni := (NearlyInternalOn.const _).smul NearlyInternalOn.id.snd
  reg _ _ := (RegularOn.const _).smul RegularOn.id
  traj _ _ := ⟨NearlyInternalOn.const _, fun _ _ => hasDerivWithinAt_const ..⟩
  size _ _ _ hx := by unfold enter; trop [mem_closedBall_zero_iff.mp hx]
  in_zone _ _ := mapsTo_univ ..

theorem enter_rides : Rides childTimes coveBall (fee 266) 0 enter :=
  (enter_follow.crossing
    (fun _ _ _ _ _ d _ => (Disc.const _).smul d)
    (Sound.zero (Real.exp_pos _).le) issue.thick (fun _ _ _ => subset_univ _)).rides

wvariable Tick FleetLaw Collect.Law Inlet.Law

def chart (w : Voyage) : Chart :=
  ⟨issue.path w, enter⟩

variable {w : Voyage}

theorem seam (hw : w.Accept) (x) (hx : x ∈ coveBall) :
    w.chart.parent 1 x = Nscl⁻¹ • w.chart.child 0 x := by
  refine ((issue.sails hw).endpoint x hx).trans ?_
  change center 1 + (Rc / Nscl) • ((rSide / Rc) • x) = _ • rSide • x
  rw [center_one, zero_add, smul_smul, smul_smul, mul_comm (Rc / Nscl),
    div_mul_div_cancel₀ Rc_pos.ne', mul_comm _ rSide, ← div_eq_mul_inv]

theorem disc
    {w : 𝓡 → Voyage} (hw : ∀ z, ‖z‖ < 1 → (w z).Accept) (hd : Voyage.Plot w) :
    CoveDisc (fun z => (w z).chart.inverse) := by
  intro x hx hm
  have b := hm 0 (by simp)
  have x0 : x 0 ∈ coveBall := mem_closedBall_zero_iff.mpr (b.trans (by trop []))
  have d := issue.disc hw hd hx x0 (fun z hz => by trop [b, hm z hz]) tBack back_mem
  exact (Disc.const _).smul (d.sub (Disc.const _))

theorem pockets {v u free} (hw : w.Accept) (h : w.Lands v u free) :
    Landfall Site.shore v (pocket.path w) where
  rides := (pocket.cleared hw h).rides
  endpt x hx := by
    refine ((pocket.sails hw).endpoint x hx).trans ?_
    rw [Trip.ticket, Trip.factor, one_smul]; rfl
  loc := pocket.location hw
  near _ hx := pocket.onGraph hx ((pocket.sails hw).near _ hx)

/-- Even on trial fields: by preservation through all four pieces,
the chart has the required determinant. Thus (using the geometry
and spatial derivative estimates) it already qualifies for
recoding. -/
theorem cove (hw : w.Accept) : Cove Site.shore w.chart.inverse := by
  have r := issue.crosses hw
  have p : Preserved coveBall tBack 1 w.chart.parent :=
    (((preserved r.lay.rides).join (preserved r.shuttle.rides) Tick.fold.le).join
      (preserved r.inlet.rides) entry_seam.le).join (preserved r.collection.rides) issue.collects
  have vol := Chart.volumes p (preserved enter_rides) (seam hw) (fun _ _ => rfl)
  refine Inlet.Law.cove ?_ vol.inverse ?_ ?_
  · exact (RegularOn.const _).smul
      ((r.lay.rides.reg _ (left_mem_Icc.mpr lay_len.le)).sub (RegularOn.const _))
  · intro x hx _ d m
    exact (Disc.const _).smul ((issue.shiny hw tBack back_mem x hx d m).sub (Disc.const _))
  intro x hx
  rw [Chart.inverse, toSide, Inlet.predict, ← smul_sub, ← Trip.aim_issue,
    norm_smul]
  exact (mul_le_mul_of_nonneg_left ((issue.sails hw).near x hx)
    (norm_nonneg _)).trans (by trop [])

theorem diagnosis {v u free} (hw : w.Accept) (h : w.Lands v u free) :
    Diagnoses (fee 266) Site.shore v u w.chart where
  parent := (issue.cleared hw h).rides
  child := enter_rides.switch (Real.exp_pos _) (fun _ ht _ _ => congrFun (h.child ht) _)
  parent_loc := (issue.location hw).size
  child_loc := enter_follow.size
  issue := seam hw
  arrival _ _ := rfl
  cove := cove hw

end Voyage
end

public theorem compass :
    WStep
      (FarApart JoinedLayer.Tick FleetLaw Inlet.Law Collect.Law)
      (Compass : CompassLaw) := by
  filter_upwards
  intros
  let c : Compass := ⟨fun w => w.chart.inverse⟩
  refine ⟨c, {
    cove := Voyage.cove
    disc := Voyage.disc
    issues := fun hw h => ⟨_, Voyage.diagnosis hw h, rfl,
      Collect.Trip.issue.location hw, fun t ht _ hx => (Collect.Trip.issue.cleared hw h).tube t ht hx⟩
    pockets := fun hw h => ⟨_, Voyage.pockets hw h⟩ }⟩

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
