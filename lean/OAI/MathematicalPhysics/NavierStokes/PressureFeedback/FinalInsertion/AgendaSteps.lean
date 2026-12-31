module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Agenda
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Pitch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight

/-!
# Steps preparing the K volley

The `K` solver lays waves over a cleared (and then corrected)
base flow. We first have to match the sparsely supported angular
calculus with the actual evolving desk, including the change in
width regime over time.

* `openBook`: symbolic arena, flat pantry, relative frame anchor on
  cleared flow, with no gate commitments yet.
* `light`: after Q and KH gates are designed, install them; allow
  using either aperture schedule, i.e. either without or with the
  extra gate at the last angle (see `solo`).
* `tune`: get pitch quotes and bring up the symbolic solver setup
  for each schedule.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open Cadence PortEnvironment

/-!
## Opening the pantry
-/

section

variable [Scale] [p : Params]

wvariable HarmonicTransfer.FarApart GridOK Settled Location

-- Static pitch rate ≤ solver rate ≤ world symbol rate.
lemma short (d t v) : ‖Room.dxStatic * v‖ ≤ ‖(desk d).L.cap t v‖ := by
  rw [Location.dxStatic, desk_cap]
  exact StressInverse.cap_mono width_pos width_wind (Era.wind_cap t) v

wvariable Strung

/-- Theater for either K pantry. -/
lemma playhouse (d) (c : (desk d).Climate) :
    Room.world.Theater (desk d).eraLedger (desk d).stars (desk d).pier := by
  have start : Room.world.start ∈ Room.world.U := by
    rw [room_time d, room_start d]
    exact c.timing.start
  have rate (t) : exp (-Room.world.bt) ≤ (desk d).clock.span t := by
    refine le_trans ?_ (c.timing.dial.span_lower t)
    rw [Location.bt, station_eq]
    tfast
  have cap (t v) : ‖(desk d).L.cap t v‖ ≤ ‖Room.world.dx * v‖ := by
    rw [desk_cap, Location.dx]
    exact StressInverse.cap_mono width_pos (width_wind.trans (Era.wind_cap t)) (Era.cap_small t) v
  have move (t x v) (hx : x ∈ Room.world.W) (hv : ‖(desk d).L.cap t v‖ < 1) :
      x + v ∈ Room.world.W :=
    Strung.add hx ((short d t v).trans_lt hv)
  exact {
    world := {
      bt := by rw [Location.bt]; tfast
      dx := by rw [Location.dx]; exact labels_pos _
      da := Location.da_pos
      start := start
      ord := by rw [room_time d]; exact c.timing.ord
      span := by rw [room_time d, room_start d]; exact fun _ h => c.timing.norm_sub h c.timing.start
      u_add := by
        rw [room_time d]
        intro t s ht hs
        apply c.clock.mem ht
        change ‖t + s - t‖ ≤ _
        rw [add_sub_cancel_left]
        exact hs.le.trans (rate t)
      w_add := fun hx hv => move 0 _ _ hx ((cap _ _).trans_lt hv)
      ne := Strung.ne
    }
    epoch := by rw [room_start d]; exact c.layout.epoch
    dom := (room_time d).symm
    sub := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      have era := room_D d (show (Room.world.start, x) ∈ _ from ⟨start, hx⟩)
      rw [room_start d] at era
      exact ⟨(room_time d).le ht, era⟩
    op := Strung.space
    rate := fun t _ => rate t
    cap := fun t _ v hv => (cap t v).trans hv
    move := fun _ => move _ _ _
  }

end

section

variable [Scale] [p : Params]

wvariable Settled Room

public lemma root_anchor (d) : root = Motor.anchor (desk d) Room.world := by
  rw [Motor.anchor, desk_tier, ite_eq_left rfl]
  rfl

end

public theorem openBook :
    WStep (HarmonicTransfer.FarApart GridOK Location WindingPlacement.ArcOK Strung
      Settled VorticityClearance.Vanguard Atlas.Publish Motor.Canteen)
      (: Opened) := by
  filter_upwards
  intros
  have c d := (Atlas.Publish.world d).toClimate
  have hall d := playhouse d (c d)
  have safe := Asymptotic.Prism.safeKit (hall true).world 18
  have arena (d) : Motor.Arena (desk d) (pantry d) := {
    patch := (hall d).patch safe.toTameLaw le_rfl (fun _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    depth := by rw [desk_tier]; intros; rfl
    q0 := rfl
    tame := fun _ h => safe.indep (h _)
  }
  exact {
    climate := c
    arena := arena
    -- On this workspace the cleared pivot is actually dry.
    dry := by
      intro q hq
      have h := room_D true hq
      rw [desk_D] at h
      rw [Location.W] at hq
      rw [Atlas.Publish.y]
      by_contra e
      have : q.2 ∈ WindingPlacement.lanes true := Sloop.spark_lanes
        (VorticityClearance.Vanguard.spark 0 q h e)
      exact Set.disjoint_left.mp WindingPlacement.ArcOK.disjoint hq.2.2 this
    root_eq := by
      rw [root_anchor true]
      exact fun q hq => (((arena true).base (c true)).read q hq).1
    root_fee := by
      intro d
      rw [root_anchor d]
      exact ((arena d).base (c d)).exactK (desk_tier d) (by rw [desk_tier])
    terms_ok := Phrase.terms_ok
  }

/-!
## Installing the gates
-/

section

variable [Scale] [p : Params]

variable [Room] [Stage]

lemma change_band {g g' : Gate} {i}
    (h : Wick.Laws (banner Stage.reed g) i)
    (e : (banner Stage.reed g').gate i = (banner Stage.reed g).gate i) :
    Wick.Laws (banner Stage.reed g') i where
  shift hx h' := h.shift hx (e ▸ h')
  gate a := by rw [e]; exact h.gate a
  cylinder hx h' := by rw [e]; exact h.cylinder hx (e ▸ h')

lemma laws_solo (ho : IsOpen Room.world.W) {g : Gate} {i}
    (h : Wick.Laws (banner Stage.reed g) i) :
    Wick.Laws (banner Stage.reed (solo g)) i where
  shift hx h' := by
    rcases h' with h' | ⟨rfl, ha⟩
    · exact h.shift hx h'
    · intro k hk
      exact ha k fun h => hk (by rw [h]; rfl)
  gate a := by
    let d := i = 16 ∧ ∀ k : Fin 19, k ≠ 18 → a k = 0
    change IsOpen ((g i a ∪ {_p | d}) ∩ (Room.world.W ×ˢ univ))
    by_cases hd : d
    · simp only [hd, ofPred_true, union_univ, univ_inter]
      exact ho.prod isOpen_univ
    · simp only [hd, ofPred_false, union_empty]
      exact h.gate a
  cylinder hx h' hh := h'.elim (fun hg => Or.inl (h.cylinder hx hg hh)) Or.inr

end

public theorem light : WStep (Strung HungQ HungK) (Gates : BandLaw) := by
  filter_upwards with p
  intros
  let gs : Gates := ⟨fun i => if i < 2 then RibbonQ.band i else RibbonK.band i⟩
  have q (i) (hi : i < 2) : (flag false).gate i = RibbonQ.band i :=
    ite_eq_left hi
  have k (i) (hi : 2 ≤ i) : (flag false).gate i = RibbonK.band i :=
    ite_eq_right (not_lt_of_ge hi)
  have law0 (i) : Wick.Laws (flag false) i := by
    rcases lt_or_ge i 2 with h | h
    · exact change_band (HungQ.laws i h) (q i h)
    · exact change_band (HungK.laws i h) (k i h)
  have law (dark i) : Wick.Laws (flag dark) i := by
    cases dark
    · exact law0 _
    · exact laws_solo Strung.space.isOpen (law0 _)
  refine ⟨gs, ?_, k, ?_⟩
  · intro dark i hi
    rw [← q i hi]
    cases dark
    · rfl
    · change solo Gates.main i = Gates.main i
      funext a
      simp [solo, show i ≠ 16 from (hi.trans (by decide)).ne]
  · intro d
    exact ⟨fun {i} => (law d i).shift, fun i => (law d i).gate, fun {i} => (law d i).cylinder⟩

/-!
## Setting up
-/

public theorem tune [PantryAPI] :
    WStep (HarmonicTransfer.FarApart GridOK HarmonicTransfer.BufferedCylinder.Dates Location Strung
      Settled Motor.Canteen Opened Issued BandLaw)
      (: Tuned) := by
  filter_upwards with p
  intros
  have q d := Strung.room Issued.ready (BandLaw.gates d)
  have fit d := (q d).fits Opened.ok
  have score_ok (d) : (score d).OK := (fit d).score zero_lt_one
  have cost d := (q d).cost_room Opened.ok
  have heading (d) : (flag d).Heading (pantry d) := {
    fits := fit d
    pantry := Opened.pantry_ok d
    cap := fun t _ v h => (max_le_max (short d t _) le_rfl).trans h
  }
  have matches' (d) : Motor.Matches (desk d) (score d) (pantry d) := {
    toArena := Opened.arena d
    score := score_ok d
    d0 := rfl
    start := room_start d
    core := room_core d
    inset := (q d).inset
    vacuum := fun _ => Opened.dry
  }
  have cell (d i) {r} (le : p.B 805 ≤ r) :=
    (heading d).pantry.kit.cell (score_ok d) ((cost d i).raise le)
      (fun k j => (heading d).grad_ready 1 k j
        ((Asymptotic.Prism.safeKit Opened.ok 18).indep
          (((score_ok d).phase.label Opened.ok k j).indep _)))
  exact {
    heading := heading
    wide := by
      intro d z hz
      -- Recovery of the static cap at the designated clock.
      have at_pier : (desk d).L.cap (desk d).pier z.1 = Room.dxStatic * z.1 := by
        rw [desk_cap, station_eq, Launch.pier, Era.cap_pin, Location.dxStatic]
        rfl
      change ‖((desk d).L.cap (desk d).pier z.1, Room.world.da * z.2)‖ ≤ 1
      rwa [at_pier]
    both := matches'
    cost := cost
    cell := cell
    setup := fun d => (score_ok d).setup Opened.terms_ok
      (heading d).pantry.kit.stockOK rfl fun i =>
        cell d i (by tfast)
    root_loc := by
      rw [root_anchor true]
      exact fun _ => ((Opened.arena true).base (Opened.climate true)).loc
  }

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
