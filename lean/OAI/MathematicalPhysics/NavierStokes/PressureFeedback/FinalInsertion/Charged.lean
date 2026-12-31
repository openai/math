module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Leader
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.HarpQ
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Rehearsal.Aisle

/-!
# Forecast at leading order

After the actual dial. Frame tests in **relative** leader.
All on the station slab in **phases**.
Compared to actual motions separately (`Sketch`).

May be used together with Helm.Checked: through **all** nodes
on a watch, movement prices needed for RR.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack MovingDomain DifferentialLayer Cadence
open BufferedCylinder (Day Hall)
open LaunchLabels (Address)
open Real (exp)
open VR (bill)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-!
## Readout for the Q island

Postlude, including active tilt and critical shear at the Q-lane
stations (Paper III RR and RY). Through walks of any legal dials.
-/

section

wvariable BufferedCylinder.Day BufferedCylinder.Hall Encore Act
  WindingPlacement.Interlude Address Material.Farm
  InsertionBounds Stage Gates Marker Harp

class Chime : Prop where
  quartz {dark x} : relay.Walk (flag dark) (pantry dark) rootStrain x 2 →
    Quartz (relay.frame x)

end

section
variable [Params] [Room]
variable [Stage] [Marker] [Radio] [Writer] [Chosen]
variable [Curtain]

/-- KH chamber on chosen flight. -/
class Elegant [Address] [BufferedCylinder.Day] [BufferedCylinder.Hall]
    [Act] [Encore] [WindingPlacement.Interlude]
    [Material.Farm] : Prop where
  silk : Silk Chosen.flight.F

namespace Leader

abbrev finale := read Chosen.flight.F 17

/-- At the final node: station bounds on the angles; elsewhere in the
sector workspace, unchanged from the root. -/
class Charged [Address] [BufferedCylinder.Day] [BufferedCylinder.Hall]
    [Act] [Encore] [WindingPlacement.Interlude]
    [Material.Farm] [VorticityClearance.Rough] : Prop where
  blank : ∀ x ∈ Room.world.W \ angle, ∀ θ, ∀ t ∈ slab,
    finale (t, x, θ) = (MovingDomain.frame VorticityClearance.Rough.y (t, x), 0)
  vol : ∀ x ∈ angle, ∀ θ, ∀ t ∈ slab, (finale (t, x, θ)).1.det = 1
  coarse : ∀ x ∈ angle, ∀ θ, ∀ t ∈ slab,
    ‖(finale (t, x, θ)).1‖ ≤ bill 811.8
  price : ∀ x ∈ angle, ∀ θ, ∀ t ∈ slab,
    ‖strain (finale (t, x, θ))‖ ≤ strainFee t

  moves : Moves Stage.reed Curtain.u angle 17 (read Chosen.flight.F)
  slit (x) (hx : x ∈ angle) (θ) : Shears finale x θ

end Leader

end

/-!
## The slots traverse by intrinsic strokes

Root in relative geometry. Which regions can have activity, and
how to be charged for propagation through a slot.

Also an entrance point for boarding the rough-motion sector flight.
-/

namespace Leader.Forecast
open SymbolAlgebra

theorem panel_eq [Room] (f : Flight Room.world 16) (x) :
    Vertical.panel f x = panel (read f.F) x := by
  rw [Vertical.panel, panel]
  refine congrArg (Vertical.Panel.mk _) ?_
  funext n θ t
  exact World.path_beta ..

/-- Relative leader read from flight at the actual dial. -/
abbrev movie [Room] [Writer] [Radio] [Chosen] : Frame :=
  read Chosen.flight.F

variable [p : Params]
variable {x y : AsymptoticVector3}

section

open Atlas

wvariable GridOK Calendar Routes

lemma late_window : WL ⊆ slab :=
  fun _ h => watch_screen ⟨start_turn.trans h.1, h.2⟩

wvariable HarmonicTransfer.FarApart Depth₁ Depth₂

/-- Dipped depth remains high through a collar of the turn. -/
lemma deep [DipOrder] {t s} (ht : t ≤ s) (hs : ‖s - turn‖ < Cadence.collar) :
    exp (4 * p.B 700) ≤ dipped nodeV t := by
  have e := ((Depth₂.line true).nearby nodeV_le hs).trans (depth_gate nodeV_le GridOK.b.lt.le)
  rcases dock nodeV_le t with h | h
  · exact GridOK.b.lo.trans (e.symm.trans_le ((Depth₂.anti _ ht).trans_eq h.symm))
  · exact le_trans (by tfast) h.2

end

section Charts
wvariable Location

theorem times : Room.world.U = slab := Location.U

lemma intoSea : Room.world.W ⊆ VorticityClearance.front := by
  rw [Location.W]; exact fun _ h => ⟨h.1, .inl h.2⟩

wvariable Zoned

lemma lanes_in : lanes ⊆ Room.world.W := by
  rw [Location.W]
  exact fun _ h => ⟨yard_mono (by norm_num : (7.4 : ℝ) ≤ 8) h.1, (Zoned.lanes_inner h).2⟩

lemma angle_in : angle ⊆ Room.world.W := Zoned.inset.trans lanes_in

end Charts

section
open Relay.Helm
wvariable Fitted

lemma fits : deck.toWatch = watch := by
  rw [watch, ← Fitted.start, show Slot.last = deck.stop from Fitted.stop.symm]

end

omit p in
lemma workspace_large [Material.Farm] :
    workspace ⊆ yard 8 := yard_mono (by norm_num)

/-! ## Who can be seen where -/

section Zones
wvariable Zoned

omit p [Zoned] in
lemma inner : angle ⊆ workspace := fun _ h => yard_mono (by norm_num : (7.2 : ℝ) ≤ 7.6) h.1

lemma island (hx : x ∈ angle) : ∃ s : Station, x ∈ s.U := by
  obtain ⟨s, h⟩ := Zoned.painted hx.2
  exact ⟨s, inner hx, h⟩

omit p [Zoned] in
lemma same_island (s : Station) (hx : x ∈ s.U) (hy : y ∈ angle)
    (h : y 2 = x 2) : y ∈ s.U := by
  refine ⟨inner hy, ?_⟩
  change WindingPlacement.phase (y 2) ∈ s.arc 0.03
  rw [h]; exact hx.2

wvariable StationLaw

lemma must_port (s : Station) (hx : x ∈ s.U)
    (h : x ∈ litPort 0.9) : s.isPort = true := by
  obtain ⟨i, h⟩ := Zoned.has h
  rw [StationLaw.unique hx.2 h]; rfl

omit [Marker] [Zoned] in
lemma must_not_port (s : Station) (hx : x ∈ s.U)
    (h : x ∈ Qpatch 0.03) : s.isPort = false := by
  obtain ⟨_, e, h⟩ := h
  rwa [StationLaw.unique hx.2 h]

end Zones

section
variable [Stage]

abbrev axis (x : AsymptoticVector3) := Stage.reed.axis (x 2)

wvariable Issued LongitudeLaw

lemma axis_station [Material.Farm] {s : Station} (hs : x ∈ s.U) : axis x = s.e := by
  rw [axis, Issued.reed]
  exact LongitudeLaw.island _ hs.2 _ (by rw [sub_self, norm_zero]; exact Real.exp_pos _)

end

variable {i : Fin 17} {θ : Ang}

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.cells
    [Room] [Stage] [Gates] :
    (score true).cell = (score false).cell := (Rehearsal.dark_cell false).symm

section Occupancy
variable [Room] [Stage] [Gates] {d : Bool}

lemma main_active (h : (score d).Active i (x, θ)) :
    ∃ a, (∀ k, Master.slot k ≠ i → a k = 0) ∧ (x, θ) ∉ Gates.main i a := by
  cases d
  · exact h
  · exact Rehearsal.active_lift (d := false) h

wvariable QMandate

lemma low_active (hx : x ∈ Room.world.W)
    (h : (score d).Active i (x, θ)) (hi : i < 2) :
    x ∈ yard 7.2 ∩ Qpatch 0.03 :=
  let ⟨a, h, e⟩ := main_active h
  QMandate.occupy _ hi _ hx a h e

wvariable PortMandate

omit [QMandate] [LaunchLabels.Address] [BufferedCylinder.Day] [Act] in
lemma high_active (hx : x ∈ Room.world.W)
    (h : (score d).Active i (x, θ)) (hi : 2 ≤ i) :
    x ∈ yard 7.2 ∩ litPort 0.9 :=
  let ⟨a, h, e⟩ := main_active h
  PortMandate.occupy _ hi _ hx a h e

lemma active_angle (hx : x ∈ Room.world.W)
    (h : (score d).Active i (x, θ)) : x ∈ angle := by
  rcases lt_or_ge i 2 with l | l
  · exact ⟨(low_active hx h l).1, .inr (low_active hx h l).2⟩
  · exact ⟨(high_active hx h l).1, .inl (high_active hx h l).2⟩

end Occupancy

/-! ## Root -/

section
wvariable Location Opened Agreement

lemma base_movie (hx : x ∈ Room.world.W) (θ) {t} (ht : t ∈ slab) :
    movie 0 (t, x, θ) = (MovingDomain.frame InsertionBounds.base.Y (t, x), 0) := by
  rw [← times] at ht
  change Room.world.pathF _ ((flight Chosen.dial).F _) _ = _
  rw [Agreement.zero]
  exact Prod.ext (Opened.root_eq (t, x, θ) ⟨ht, hx, trivial⟩) (A.mat_zero _)

end

section
wvariable Location Atlas.Publish VorticityClearance.Across

lemma base_on : EqOn InsertionBounds.base.Y VorticityClearance.Rough.y (Room.world.U ×ˢ Room.world.W) := by
  rw [Atlas.Publish.y, times]
  exact VorticityClearance.Across.active.symm.mono (prod_mono Subset.rfl intoSea)

wvariable Opened Agreement

/-- Node zero also agrees with rough motion in the actual lane. -/
lemma root_movie (hx : x ∈ Room.world.W) (θ) {t} (ht : t ∈ slab) :
    Room.world.pathF (x, θ) (Chosen.flight.F 0) t =
      (MovingDomain.frame VorticityClearance.Rough.y (t, x), 0) := by
  rw [show Room.world.pathF _ _ _ = _ from base_movie hx θ ht]
  rw [← times] at ht
  congr 1
  exact MovingDomain.frame_congr (base_on.eventuallyEq_of_mem
    ((Opened.ok.open_U.prod Opened.ok.open_W).mem_nhds ⟨ht, hx⟩))

end

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]

/-- The slot traverses without change. -/
def EmptyAt (F : Frame) (x : AsymptoticVector3) (i : Fin 17) (θ : Ang) : Prop :=
  ∀ t ∈ slab, F i.succ (t, x, θ) = F i.castSucc (t, x, θ)

def Empty (F : Frame) (x : AsymptoticVector3) (i : Fin 17) : Prop :=
  ∀ θ, EmptyAt F x i θ

abbrev route (F : Frame) (x : AsymptoticVector3) (θ : Ang)
    (i : Fin 18) : Haul.Route := fun t => F i (t, x, θ)

end

section Evolution
wvariable Agreement
wvariable Tuned

lemma tread (hx : x ∈ Room.world.W) (i) (θ) :
    (Chosen.flight.cup i).Tread (score true) i (Chosen.flight.m i)
      (Chosen.flight.F i.castSucc) (Chosen.flight.F i.succ) (x, θ) :=
  Agreement.path.tread (Tuned.ok true) i (x := (x, θ)) hx

wvariable Location

lemma empty (hx : x ∈ Room.world.W)
    (h : ¬ (score true).Active i (x, θ)) : EmptyAt movie x i θ :=
  fun _ ht => (tread hx i θ).blank h (times.symm.subset ht)

section
wvariable Opened Atlas.Publish VorticityClearance.Across

lemma vol_movie (hx : x ∈ Room.world.W) (j) (θ) {t} (ht : t ∈ slab) :
    (movie j (t, x, θ)).1.det = 1 :=
  Agreement.path.det_point (Tuned.ok true) (x := (x, θ)) hx
    (fun t ht => by
      change (Room.world.pathF _ (Chosen.flight.F 0) _).1.det = _
      have hu := times.subset ht
      rw [root_movie hx θ hu]
      exact VorticityClearance.Across.run.euler.move.vol _ ⟨hu, (intoSea hx).1⟩)
    j t (times.symm.subset ht)

/-- Stroke account across all slots, using the intrinsic stroke over the actual
parent even where the cup need not agree (inactive). -/
theorem cross_movie (hx : x ∈ Room.world.W) (i : Fin 17) (θ) :
    Haul.Link (route movie x θ i.castSucc) (route movie x θ i.succ) := by
  have h := tread hx i θ
  rw [Haul.Link, ← times, show Haul.launch = Room.world.start from Location.start.symm]
  exact ⟨_, h.good (fun _ ht => vol_movie hx _ _ (times.subset ht)), rfl, h.child, h.rate⟩

end

section
wvariable QMandate PortMandate

lemma empty_off (hx : x ∈ Room.world.W) (ho : x ∉ angle) (i) :
    Empty movie x i := fun _ => empty hx fun h => ho (active_angle hx h)

lemma single_off (hx : x ∈ Room.world.W) (ho : x ∉ angle)
    (j) (θ) {t} (ht : t ∈ slab) :
    movie j (t, x, θ) = movie 0 (t, x, θ) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [empty_off hx ho i θ t ht, ih]

end

section
variable {s : Station}
wvariable StationLaw

lemma empty_low [QMandate] (hx : x ∈ Room.world.W) (hs : x ∈ s.U)
    (hp : s.isPort = true) (hi : i < 2) : Empty movie x i := by
  intro θ
  refine empty hx fun h => ?_
  rw [must_not_port _ hs (low_active hx h hi).2] at hp
  contradiction

wvariable Zoned PortMandate

lemma empty_high (hx : x ∈ Room.world.W) (hs : x ∈ s.U)
    (hp : s.isPort = false) (hi : 2 ≤ i) : Empty movie x i := by
  intro θ
  refine empty hx fun h => ?_
  rw [must_port _ hs (high_active hx h hi).2] at hp
  contradiction

end

end Evolution

/-! ## Forecast promises

Needed for pricing RR in leader coordinates.
The chamber-specific part is only `Shelf`: tests when on the station,
blanks otherwise. We also extract the shear test and static-shift
promise at the final node.
-/

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [WindingPlacement.Interlude]

variable [Stage] [Marker]

abbrev pitch (x : AsymptoticVector3) := fun i => Stage.reed.slope i (x 2)
abbrev focus (x : AsymptoticVector3) := Marker.focus (x 2)

abbrev Flags (F : Frame) (x : AsymptoticVector3) (i : Fin 17) (θ : Ang) : Prop :=
  Tilt (panel F x) (axis x) i θ (pitch x) (focus x)

structure Tag (F : Frame) (x : AsymptoticVector3) (j : Fin 18) (θ : Ang) : Prop where
  price : ∀ t ∈ slab, ‖strain (F j (t, x, θ))‖ ≤ strainFee t
  axial : ∀ t ∈ watch.span, DifferentialLayer.beta (F j (t, x, θ)) *ᵥ d (axis x) = 0

/-- Station-assembled tilt tests (or blank). -/
def Shelf (F : Frame) (x : AsymptoticVector3) : Prop :=
  ∀ i, Empty F x i ∨ (∀ θ : Ang, Tag F x i.succ θ ∧ Flags F x i θ)

variable [LaunchLabels.Address] [Material.Farm]

/-- Abstract trail through the chamber protocols. Gives `Trailed.checked`. -/
structure Trailed [InsertionBounds] (F : Frame) (x : AsymptoticVector3) : Prop where
  inside : x ∈ VorticityClearance.front
  base (θ : Ang) : ∀ t ∈ slab, F 0 (t, x, θ) = (MovingDomain.frame InsertionBounds.base.Y (t, x), 0)
  cross (i : Fin 17) (θ : Ang) : Haul.Link (route F x θ i.castSucc) (route F x θ i.succ)
  vol (j) (θ) {t} (ht : t ∈ slab) : ((panel F x).F j θ t).det = 1
  shelf : Shelf F x

end Leader.Forecast

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
