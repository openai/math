module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Service
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.ManeuversOfGapAndReserveReturns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Seats
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Booking.Ride
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.OneHarmonicField
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.Analysis.AsymptoticField.MatrixJet

/-!
# Building the journeys

* Direct: Choose the whole ToMain trip without seeing
  the diagnosis. At load hand the ferry passengers over
  to the transit chart; at the turn use the beacon command
  to bring them in.
* Side (all other legs, using the diagnosis): Use the carry
  charts and the return chart as-is, relabelling the latter by
  the arrival labels from CW. Add the ferry trips to and from the
  minus-chamber layout.

We give estimates for entire passenger boxes. For the positive-order
position costs and gaps we transport CW resolution estimates. During
return, use that *all three* bunches on board fit into the same Taylor
patch, giving clearance also between boxes.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.PacketTravel

open Analysis.AsymptoticField StableCascade TwoRegionControl Return NominalLaunch Transfer Set
open Metric
open Guard (sStart sEnd dStart)
open scoped FastCol

namespace Booking

variable [Scale] [Params]

/-! ## Direct -/

/-- The footprint we need to compare Side passengers to. -/
structure Footprint [Offset] [Passage] [Direct] : Prop where
  hits (t) (ht : t ∈ Leg.sail.full) (s) (hs : s ∈ abroad none) :
    (t.col ≤ tLoad → Direct.ticket.pos t s ∈ Passage.sail.low t.col '' sailLow) ∧
    (tLoad ≤ t.col → ‖toSide (Direct.ticket.pos t s)‖ = 1)

theorem extent_of_side [FarApart] {x} (hx : ‖toSide x‖ ≤ 1) :
    ‖x‖ ≤ ‖spanW (-7)‖ := by
  rw [← Assembly.of_to x]
  exact (Assembly.norm_of hx).trans (by trop [])

lemma size_ferry [FarApart] {a b L v u g} (f : FerriesOne a b L v u g) (h : a < b) (x) (hx : x ∈ L) :
    ‖x‖ ≤ fee 340 := by
  rw [← f.start hx]
  exact (f.loc (left_mem_Icc.mpr h.le) hx).trans (by trop [])

namespace Nonstop

abbrev room := abroad none

lemma within [FarApart] : room ⊆ mainRoom :=
  closedBall_subset_closedBall (by trop [])

variable [Offset] [Passage]

def board : Wind :=
  fun t => Passage.sail.low t ∘ depart none

lemma stamp [FarApart] [GoodPassage] : Stamp none sailLow (depart none) := by
  have maps : MapsTo (depart none) room sailLow := by
    intro s hs
    rw [sailLow, depart, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hs).trans (by trop [])
  refine ⟨maps, (RegularOn.const _).add RegularOn.id, ?_⟩
  intro s hs
  exact ((stampId (h := none) Subset.rfl).jet _ hs).toOffset.const_add cabinShift |>.cjet
    (size_ferry GoodPassage.sail.low dates_load.lt _ (maps hs))

variable [Capacity] [Commission] [Routes] [Main]

/-! Choose a fixed response up to the turn, then follow the Main
beacon directly. We need to match all responses; the suppression
guarantee from CW ensures this last leg can run the independent plan
(`Nonstop.provide` below). -/

abbrev calm := Commission.rule.respond 0 0

abbrev beacon : Wind := fun t => VJet.ceval (Main.pulse t)

def plan : Plan := fun t => if t < 0.1 then command calm t.col else beacon t.col

def path (F : Wind) : Wind :=
  fun t => if t < tLoad then board t
    else if t ≤ tTurn then Routes.transit t
    else F t

abbrev route (F : Wind) := log (path F) plan

structure Rail (F : Wind) : Prop extends BeaconCrossing F where
  goes : Transit calm Routes.transit

namespace Rail

variable [FarApart] {F : Wind} (r : Rail F)

include r

lemma early [GoodPassage] {t} (ht : t ≤ tLoad) : EqOn (path F t) (board t) room := by
  intro s hs
  rcases ht.lt_or_eq with lt | rfl
  · rw [path, ite_eq_left lt]
  · rw [path, ite_eq_right (lt_irrefl _), ite_eq_left dates_turn.lt.le, r.goes.start (within hs)]
    rw [board, Function.comp_apply, GoodPassage.sail.low.finish (stamp.maps hs)]
    exact (neg_add_cancel_left ..).symm

omit r [Capacity] [Main] [FarApart] [Commission] in
lemma middle {t} (ht : t ∈ preTime) : path F t = Routes.transit t := by
  rw [path, ite_eq_right ht.1.not_gt, ite_eq_left ht.2]

lemma late {t} (ht : tTurn ≤ t) : EqOn (path F t) (F t) room := by
  intro s hs
  rcases ht.lt_or_eq with lt | rfl
  · rw [path, ite_eq_right (dates_turn.lt.le.trans ht).not_gt, ite_eq_right lt.not_ge]
  · rw [middle ⟨dates_turn.lt.le, le_rfl⟩, r.goes.finish (within hs), (r.loops _ hs).1]
    rfl

lemma plateau {t} (ht : t ∈ Icc tLoad Guard.dStart) {s} (hs : s ∈ room) :
    ‖toSide (path F t s)‖ = 1 := by
  rcases le_total t tTurn with h | h
  · rw [middle ⟨ht.1, h⟩]
    exact r.goes.loc t ⟨ht.1, h⟩ _ (within hs)
  · rw [r.late h hs, toSide]
    trop [r.loc t ⟨h, ht.2⟩ _ hs, Assembly.norm_pSide]

lemma clear [GoodPassage] : Clearance none .toMain (route F) := by
  intro t ht s z hs hz
  change _ ≤ _ * ‖path F t.col s - path F t.col z‖
  have h := dates_sail.mem ht
  rcases le_total t.col tLoad with low | high
  · rw [r.early low hs, r.early low hz]
    have eq : s - z = depart none s - depart none z := (add_sub_add_left_eq_sub ..).symm
    rw [eq]
    exact (GoodPassage.sail.low.co ⟨h.1, low⟩ (stamp.maps hs) (stamp.maps hz)).trans
      (mul_le_mul_of_nonneg_right (by trop []) (norm_nonneg _))
  rcases le_total t.col tTurn with l | l
  · rw [middle ⟨high, l⟩]
    trop [r.goes.co t.col ⟨high, l⟩ (within hs) (within hz)]
  · rw [r.late l hs, r.late l hz]
    trop [r.co t.col ⟨l, h.2⟩ _ hs _ hz]

lemma safeRoute [GoodPassage] [PassageWorks] : SafeLeg none .toMain (route F) := by
  have ferry := GoodPassage.sail.low
  have h1 : Safe none (route F) (dep .sail) 0.07 :=
    .piece dates_load ferry.toRides (by trop []) (by trop []) Subset.rfl
      (fun _ ht _ hz => ferry.loc ht hz) stamp (fun _ ht => r.early ht.2) (fun t ht => by
        rw [plan, ite_eq_left (ht.2.trans dates_turn.slot)]
        exact PassageWorks.sail breeze_zero isBox_anchor.zero _ (dates_load.active ht))

  have h2 : Safe none (route F) 0.07 0.1 :=
    .piece dates_turn r.goes.toRides (by trop []) (by trop []) Subset.rfl
      (fun _ ht _ hz => extent_of_side (r.goes.loc _ ht _ hz).le)
      (stampId within) (fun _ ht _ _ => congrFun (middle ht) _)
      (fun t ht => by rw [plan, ite_eq_left ht.2])
  exact (h1.join h2).join (.piece dates_land r.crosses (by trop []) (by trop []) Subset.rfl
    (fun _ ht _ hz => (r.loc _ ht _ hz).trans (by trop [])) (stampId Subset.rfl)
    (fun _ ht => r.late ht.1) (fun t ht => by rw [plan, ite_eq_right ht.1.not_gt]))

end Rail

variable [FarApart] [GoodPassage] [PassageWorks] [ExactOffset]
  [Gap] [NominalLaunch.Dwell] [Pilot] [CanCross] [NominalLaunch.Early] [Fits]
  [Nominal] [Playback] [BufferedCylinder.Signal] [Program.Reference] [BufferedCylinder.SignalOK]

theorem provide :
    ∃ _ : Direct, DirectOk ∧ DirectLands ∧ DirectSailed ∧ Footprint := by
  obtain ⟨F, ride⟩ := CanCross.crossing
  have run := Playback.plays
  have r : Rail F := ⟨ride, run.transit breeze_zero isBox_anchor.zero⟩
  have left : EqOn ((route F).pos (dep .toMain)) (depart none) room := by
    intro s hs
    change path F (dep .sail).col s = _
    rw [dates_load.left.col, r.early dates_load.lt.le hs]
    exact GoodPassage.sail.low.start (stamp.maps hs)
  have right : EqOn ((route F).pos (arr .toMain)) (land none) room := by
    intro s hs
    change path F (arr .sail).col s = _
    rw [dates_land.right.col, r.late dates_land.lt.le hs]
    exact (r.loops _ hs).2
  obtain ⟨d, ok, ends⟩ := printDirect r.safeRoute r.clear left right
  let direct : Direct := ⟨⟨route F, d⟩⟩
  have foot : Footprint := ⟨fun t ht s hs =>
    ⟨fun h => ⟨_, stamp.maps hs, (r.early h hs).symm⟩,
      fun h => r.plateau ⟨h, (dates_sail.mem ht).2⟩ hs⟩⟩
  refine ⟨direct, ⟨ok⟩, ends, ⟨?_⟩, foot⟩
  intro b a hb ha t ht s hs

  change ‖plan t (path F t.col s) - command _ t.col (path F t.col s)‖ ≤ _
  have date := dates_sail.active ht
  rcases lt_or_ge t 0.1 with early | late
  · have withinDate : t.col ∈ Icc tUnpack tReset :=
      Icc_subset_Icc ((unpack_lt_gap.trans Guard.gap_lt_sStart).trans Guard.sStart_lt_sEnd).le
        Guard.dStart_lt_reset.le date
    have eq : Commission.rule.respond b a t.col = calm t.col :=
      run.adm.fixed hb breeze_zero ha isBox_anchor.zero withinDate
    rw [plan, ite_eq_left early, command, command, eq, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  · have dt := dates_land.active ⟨late, ht.2⟩
    have want : plans.main t.col = Main.pulse t.col := by
      have le : Guard.dStart ≤ BufferedCylinder.Signal.launch :=
        le_trans (by norm_num [Guard.dStart]) BufferedCylinder.SignalOK.lt_launch.le
      change Early.base.main t.col + Nominal.main t.col = _
      rw [Fits.main, Program.Reference.main, BufferedCylinder.SignalOK.rest_launch
        ((dt.2.trans le).trans (le_add_of_nonneg_right BufferedCylinder.gap_pos.le)), add_zero]
    rw [plan, ite_eq_right late.not_gt, r.late dt.1 hs, norm_sub_rev, beacon, ← want]
    exact run.performs.suppresses hb ha _ ⟨dt.1, dt.2.trans Guard.dStart_lt_back.le⟩ _
      ((r.loc _ dt _ hs).trans (by trop []))

end Nonstop

/-! ## Side: resolution and labels -/

abbrev Frame := Fin 3 → AsymptoticVector3 → AsymptoticVector3

abbrev tight (t) := t ∈ Ioo tApproach tPack

def Visible (t : 𝓡) (f : Frame) : Prop :=
  ∃ δ, Resolution ratio toll δ (tight t) f

/-- Labels about to be used for a chart, including their resolution. -/
structure Pass (f : Frame) (L : Set AsymptoticVector3) : Prop where
  maps (i) : MapsTo (f i) (slab i) L
  reg (i) : RegularOn (f i) (slab i)
  res : ∃ δ, Resolution ratio (fee 340) δ False f

section

variable [FarApart] {f : Frame} {δ : ℝ} {P : Prop}

lemma idOffset (x : AsymptoticVector3) : CJetOffset (closedBall 0 carryFee⁻¹) id x carryFee :=
  .ofMap (.id (by simp; exact (Real.exp_pos _).le) (fun _ h =>
    (mem_closedBall_zero_iff.mp h).trans (by trop []))) (Real.exp_pos _).le

/-! Budgeting for postcomposition of a whole CW frame (including
simply relaxing to a higher fee), e.g. for the arrival labels: we take
the chart at one time of the carry and undo its scaling. -/

lemma pay_after (r : Resolution ratio carryFee δ P f)
    (g : AsymptoticVector3 → AsymptoticVector3) {A : ℝ}
    (ha : fee 340 ≤ A)
    (jet : ∀ x, CJetOffset (closedBall 0 carryFee⁻¹) g x carryFee)
    (co : ∀ x y, ‖x - y‖ ≤ carryFee * ‖g x - g y‖) :
    Resolution ratio A δ P (fun i => g ∘ f i) :=
  r.after (cpowN_pos _).ne' (fun _ _ _ => mem_univ _)
    (fun _ _ => jet _) (fun _ _ _ _ => co _ _) (by trop []) (by trop [])
    (le_trans (by trop []) ha)

lemma pay (r : Resolution ratio carryFee δ P f) {A : ℝ} (ha : fee 340 ≤ A) :
    Resolution ratio A δ P f :=
  pay_after r id ha idOffset (fun _ _ =>
    le_mul_of_one_le_left (norm_nonneg _) (by trop []))

variable {L : Set AsymptoticVector3}

lemma Pass.stamp (p : Pass f L) {U} (sub : L ⊆ U) (bd : ∀ x ∈ U, ‖x‖ ≤ fee 340)
    (i) : Stamp (some i) U (f i) := by
  obtain ⟨_, r⟩ := p.res
  exact ⟨(p.maps i).mono_right sub, p.reg i,
    r.affordable i (by trop []) (fun _ hz => bd _ (sub (p.maps i hz)))⟩

lemma Pass.after (p : Pass f L) {t} {A : ℝ} {g : AsymptoticVector3 → AsymptoticVector3}
    (jet : Assembly.Affordable L A g)
    (co : ∀ x y, x ∈ L → y ∈ L → ‖x - y‖ ≤ A * ‖g x - g y‖)
    (ha : 1 ≤ A) (cheap : A ≤ carryFee) : Visible t (fun i => g ∘ f i) := by
  obtain ⟨_, r⟩ := p.res
  exact ⟨_, (r.relax False.elim).after (cpowN_pos _).ne' p.maps
    (fun _ hx => (jet _ hx).toOffset) co (by trop []) ha (by trop [ha, cheap])⟩

end

/-! ## Routes -/

variable [Capacity] [Offset] [Passage]

/-- Data for issuing tickets. All choices remain fixed. -/
structure Route where
  u : Program.Wave degree
  b : Wind
  v : Wind
  w : Wind
  c : Chart
  tr : TwoRegionControl.Trip
  shore : Shore
  base : TwoRegionControl.Base
  ramps : TwoRegionControl.Ramps
  diagnosis : Diagnoses (fee 269) shore v w c
  carry : Carries u base ramps b c.inverse tr
  pull : Pull base.q
  ratio_eq : base.Q = ratio
  ferry : Ferries Guard.sEnd tLoad sailHigh sailLow
    (pSide - recipient) (-cabinShift) Passage.sail
  dock : FerriesOne tGap Guard.sStart dockLow donor Passage.dock.wave Passage.dock.low
  commandFerry (t) (ht : t ∈ Icc Guard.sEnd tLoad) :
    command u t = VJet.ceval (Passage.sail.wave t)
  commandDock (t) (ht : t ∈ Icc tGap Guard.sStart) :
    command u t = VJet.ceval (Passage.dock.wave t)

namespace Route

variable (r : Route)

/-- Labels when boarding ferry trips. -/
def aboard : Frame :=
  fun i s => r.tr.send i tLoad s - (pSide - recipient)

def quay : Frame :=
  fun i => r.tr.receive i tGap

/-! Positions outward (sail+issue), inward (arrive).
Bookending each of the carrying trips are a ferry and a return piece. -/

def out (i : Fin 3) : Wind := fun t =>
  if t < tLoad then Passage.sail.high t ∘ r.aboard i
  else if t ≤ tBack then r.tr.send i t
  else r.c.parent t ∘ r.tr.arrival i

def into (i : Fin 3) : Wind := fun t =>
  if t < tEnter then r.c.child t ∘ r.tr.arrival i
  else if t ≤ tGap then r.tr.receive i t
  else Passage.dock.low t ∘ r.quay i

/-! Velocities: note switches are computed on the Clock, unlike
positions. The Dates track which closed piece of the position formula
applies. -/

def onOut : Plan := fun t =>
  if t < 0.1 then command r.u t.col
  else if t < back then blown r.u r.b t.col
  else r.v t.col

def onIn : Plan := fun t =>
  if t < 0.009 then r.w t.col else command r.u t.col

lemma onShear {t} (ht : t ∈ Ico 0.1 back) :
    r.onOut t = blown r.u r.b t.col := by
  rw [onOut, ite_eq_right ht.1.not_gt, ite_eq_left ht.2]

lemma onParent {t} (ht : back ≤ t) : r.onOut t = r.v t.col := by
  have t1 := (dates_shear.slot.trans_le ht).le
  rw [onOut, ite_eq_right t1.not_gt, ite_eq_right ht.not_gt]

/-! ### Certificates from CW -/

variable {t : 𝓡} {i : Fin 3} {s : AsymptoticVector3}

lemma send_res (ht : t ∈ Icc tLoad tBack) :
    ∃ δ, Resolution ratio carryFee δ (tight t) (fun j => r.tr.send j t) := by
  obtain ⟨δ, d, -⟩ := r.carry.send_res _ ht
  rw [r.ratio_eq] at d
  exact ⟨δ, d⟩

lemma receive_res (ht : t ∈ inTime) :
    ∃ δ, Resolution ratio carryFee δ False (fun j => r.tr.receive j t) := by
  obtain ⟨δ, d, -⟩ := r.carry.receive_res _ ht
  rw [r.ratio_eq] at d
  exact ⟨δ, d⟩

lemma aboard_eq (hs : s ∈ slab i) :
    r.aboard i s = recipient + rSide • loadAt r.base.Q i s := by
  rw [aboard, r.carry.start i s hs, ofSide]
  abel

lemma intoCove (hs : s ∈ slab i) : r.tr.arrival i s ∈ coveBall :=
  (r.carry.aligned _ _ hs).1

variable [FarApart]

lemma aboard_pass : Pass r.aboard sailHigh where
  maps i s hs := by
    have small : ‖r.aboard i s - recipient‖ ≤ ‖spanW 0.92‖ := by
      rw [r.aboard_eq hs, add_sub_cancel_left, loadAt]
      trop [norm_hub i, r.pull.norm_content hs]
    refine ⟨small.trans (by trop []), ?_⟩
    have get := (norm_le_pi_norm (r.aboard i s - recipient) 2).trans small
    simpa [recipient] using get
  reg i := ((r.carry.send i).pre.reg _ (left_mem_Icc.mpr dates_turn.lt.le)).sub (.const _)
  res := by
    have dt := dates_turn.trans dates_shear
    obtain ⟨δ, h⟩ := r.send_res (left_mem_Icc.mpr dt.lt.le)
    refine ⟨δ, pay_after (h.relax fun e => load_lt_approach.not_gt e.1)
      (fun x => x - (pSide - recipient)) le_rfl (fun x => (idOffset x).sub_const _) ?_⟩
    intro x y
    rw [sub_sub_sub_cancel_right]
    trop []

lemma quay_pass : Pass r.quay dockLow where
  maps i s hs := by
    rw [dockLow, mem_closedBall_zero_iff, quay, r.carry.finish _ _ hs, unpackAt]
    trop [norm_hub i, r.pull.norm_content hs]
  reg i := (r.carry.receive i).reg _ (right_mem_Icc.mpr dates_gap.lt.le)
  res := by
    obtain ⟨δ, h⟩ := r.receive_res (right_mem_Icc.mpr dates_gap.lt.le)
    exact ⟨δ, pay h le_rfl⟩

/-- All labels aboard the return. -/
def bunch : Set AsymptoticVector3 := {x | ∃ j s, s ∈ slab j ∧ r.tr.arrival j s = x}

omit [FarApart] in
lemma bunch_sub : r.bunch ⊆ coveBall := by
  rintro _ ⟨_, _, hs, rfl⟩
  exact r.intoCove hs

lemma return_pass : Pass r.tr.arrival r.bunch where
  maps i s hs := ⟨i, s, hs, rfl⟩
  reg i := (RegularOn.const _).smul ((r.carry.receive i).reg _ (left_mem_Icc.mpr dates_gap.lt.le))
  res := by
    obtain ⟨δ, h⟩ := r.receive_res (left_mem_Icc.mpr dates_gap.lt.le)
    exact ⟨δ, pay_after h (rSide⁻¹ • ·) le_rfl
      (fun x => ((idOffset x).const_smul _).mono (by trop []))
      (fun x y => by rw [← smul_sub]; trop [])⟩

/-! ### Clearance through return -/

lemma co {g : AsymptoticVector3 → AsymptoticVector3} (reg : RegularOn g coveBall)
    (jet : Assembly.Affordable coveBall (fee 269) g)
    (det : ∀ z ∈ coveBall, (fee 269)⁻¹ ≤ ‖(jacobianWithin univ g z).det‖)
    (y x) (hy : y ∈ r.bunch) (hx : x ∈ r.bunch) :
    ‖y - x‖ ≤ fee 275 * ‖g y - g x‖ := by
  have close : y ∈ closedBall x (fee 318)⁻¹ := by
    obtain ⟨_, _, hs, rfl⟩ := hy
    obtain ⟨_, _, hz, rfl⟩ := hx
    rw [mem_closedBall, dist_eq_norm]
    exact r.carry.bunch hs hz
  have inside := r.bunch_sub hx
  have sub : closedBall x (fee 318)⁻¹ ⊆ coveBall := by
    rw [coveBall, IsUltrametricDist.closedBall_eq_of_mem inside]
    exact closedBall_subset_closedBall (by trop [])
  have hr : 0 < (fee 269)⁻¹ := by trop []
  have approx := reg.approx_closedBall isOpen_coveBall jet hr sub
    (mem_closedBall_self (by trop [])) close
  have low := det x inside
  have nz := norm_pos_iff.mp (hr.trans_le low)
  have lower := (jet _ inside).dirDerivWithin_lower hr nz (K := fee 275) (by trop [low]) (y - x)
  trop [approx, lower]

lemma return_visible {I v g} (ride : Rides I coveBall (fee 269) v g)
    (ht : t ∈ I) (det : ∀ z ∈ coveBall, (fee 269)⁻¹ ≤ ‖(jacobianWithin univ (g t) z).det‖) :
    Visible t (fun i => g t ∘ r.tr.arrival i) :=
  r.return_pass.after (fun _ hx =>
    ((ride.jet _ ht _ (r.bunch_sub hx)).mono (by trop [])).mono_set
      (closedBall_subset_closedBall (by trop [])))
    (r.co (ride.reg _ ht) (ride.jet _ ht) det) (by trop []) (by trop [])

omit [FarApart] in
lemma volume : Volumes r.c :=
  r.diagnosis.volumes (Real.exp_pos _)

lemma visible_out (ht : t ∈ Icc Guard.sEnd 1) : Visible t (fun i => r.out i t) := by
  unfold out
  rcases lt_or_ge t tLoad with early | sent
  · simp only [ite_eq_left early]
    have date : t ∈ Icc Guard.sEnd tLoad := ⟨ht.1, early.le⟩
    exact r.aboard_pass.after (r.ferry.high.jet _ date)
      (fun _ _ => r.ferry.high.co date) (by trop []) (by trop [])
  simp only [ite_eq_right sent.not_gt]
  rcases le_or_gt t tBack with here | gone
  · simp only [ite_eq_left here]
    obtain ⟨δ, h⟩ := r.send_res ⟨sent, here⟩
    exact ⟨δ, pay h (by trop [])⟩
  · simp only [ite_eq_right gone.not_ge]
    have date : t ∈ parentTimes := ⟨gone.le, ht.2⟩
    exact r.return_visible r.diagnosis.parent
      date (fun _ hz => by rw [r.volume.parent _ date _ hz]; trop [])

lemma visible_into (ht : t ∈ Icc 0 Guard.sStart) : Visible t (fun i => r.into i t) := by
  unfold into
  rcases lt_or_ge t tEnter with early | got
  · simp only [ite_eq_left early]
    have date : t ∈ childTimes := ⟨ht.1, early.le⟩
    exact r.return_visible r.diagnosis.child date
      (fun _ hz => by rw [r.volume.child _ date _ hz]; trop [])
  simp only [ite_eq_right got.not_gt]
  rcases le_or_gt t tGap with here | there
  · simp only [ite_eq_left here]
    obtain ⟨δ, h⟩ := r.receive_res ⟨got, here⟩
    exact ⟨δ, pay (h.relax False.elim) (by trop [])⟩
  · simp only [ite_eq_right there.not_ge]
    have date : t ∈ Icc tGap Guard.sStart := ⟨there.le, ht.2⟩
    exact r.quay_pass.after (r.dock.jet _ date) (fun _ _ => r.dock.co date)
      (by trop []) (by trop [])

/-! ### Seams -/

omit [FarApart] in
lemma atSend (ht : t ∈ Icc tLoad tBack) : r.out i t = r.tr.send i t := by
  rw [out, ite_eq_right ht.1.not_gt, ite_eq_left ht.2]

omit [FarApart] in
lemma atReceive (ht : t ∈ inTime) : r.into i t = r.tr.receive i t := by
  rw [into, ite_eq_right ht.1.not_gt, ite_eq_left ht.2]

lemma atFerry (ht : t ≤ tLoad) :
    EqOn (r.out i t) (Passage.sail.high t ∘ r.aboard i) (slab i) := by
  intro s hs
  rcases ht.lt_or_eq with lt | rfl
  · rw [out, ite_eq_left lt]
  · rw [r.atSend ⟨le_rfl, (dates_turn.lt.trans turn_lt_back).le⟩,
      Function.comp_apply, r.ferry.high.finish (r.aboard_pass.maps i hs),
      aboard, add_sub_cancel]

lemma atDock (ht : tGap ≤ t) :
    EqOn (r.into i t) (Passage.dock.low t ∘ r.quay i) (slab i) := by
  intro s hs
  rcases eq_or_lt_of_le ht with he | lt
  · subst t
    rw [r.atReceive ⟨dates_gap.lt.le, le_rfl⟩]
    exact (r.dock.start (r.quay_pass.maps i hs)).symm
  · rw [into, ite_eq_right (dates_gap.lt.trans lt).not_gt, ite_eq_right lt.not_ge]

omit [FarApart] in
lemma atParent (ht : tBack ≤ t) :
    EqOn (r.out i t) (r.c.parent t ∘ r.tr.arrival i) (slab i) := by
  intro s hs
  have span := dates_turn.lt.trans turn_lt_back
  rcases eq_or_lt_of_le ht with he | lt
  · subst t
    rw [r.atSend ⟨span.le, le_rfl⟩, (r.carry.aligned _ _ hs).2]
    exact Assembly.of_to _
  · rw [out, ite_eq_right (span.trans lt).not_gt, ite_eq_right lt.not_ge]

omit [FarApart] in
lemma atChild (ht : t ≤ tEnter) :
    EqOn (r.into i t) (r.c.child t ∘ r.tr.arrival i) (slab i) := by
  intro s hs
  rcases ht.lt_or_eq with lt | rfl
  · rw [into, ite_eq_left lt]
  · rw [r.atReceive ⟨le_rfl, dates_gap.lt.le⟩, Function.comp_apply,
      r.diagnosis.arrival _ (r.intoCove hs), Trip.arrival,
      smul_inv_smul₀ Assembly.rSide_ne]

abbrev leave (i) := log (r.out i) r.onOut

abbrev arrive (i) := log (r.into i) r.onIn

abbrev page (i) := pages (r.leave i) (r.arrive i)

lemma start : EqOn ((r.leave i).pos (dep .sail)) (depart (some i)) (slab i) := by
  intro s hs
  change r.out i _ s = _
  rw [dates_load.left.col, r.atFerry dates_load.lt.le hs, Function.comp_apply,
    r.ferry.high.start (r.aboard_pass.maps i hs),
    r.aboard_eq hs, r.ratio_eq]
  rfl

omit [FarApart] in
lemma issue :
    EqOn ((r.leave i).pos (arr .issue)) (Nscl⁻¹ • (r.arrive i).pos (dep .arrive)) (slab i) := by
  intro s hs
  change r.out i _ s = Nscl⁻¹ • r.into i _ s
  rw [dates_parent.right.col, dates_child.left.col,
    r.atParent dates_parent.lt.le hs, r.atChild dates_child.lt.le hs]
  exact r.diagnosis.issue _ (r.intoCove hs)

lemma finish : EqOn ((r.arrive i).pos (arr .arrive)) (land (some i)) (slab i) := by
  intro s hs
  change r.into i _ s = _
  rw [dates_dock.right.col, r.atDock dates_dock.lt.le hs, Function.comp_apply,
    r.dock.finish (r.quay_pass.maps i hs),
    quay, r.carry.finish _ _ hs, r.ratio_eq]
  rfl

/-! ### Flying each leg -/

/-! Each segment matches a known ride after suitable fixed
re-labelling. In particular we can later print tickets using that the
position Jacobian determinant has not changed. -/

omit [Capacity] [Offset] [Passage] in
lemma size_cove : ∀ x ∈ coveBall, ‖x‖ ≤ fee 340 :=
  fun _ hx => (mem_closedBall_zero_iff.mp hx).trans (by trop [])

lemma locSend (ht : t ∈ Icc tLoad tBack) (hs : s ∈ slab i) :
    ‖r.tr.send i t s‖ ≤ ‖spanW (-7)‖ :=
  extent_of_side (((r.carry.send i).loc t ht _ hs).trans (by trop []))

lemma shear {a b x y} (d : Dates a b x y)
    (l : 0.1 ≤ a) (h : b ≤ back) :
    Safe (some i) (r.leave i) a b := by
  have sub : Icc x y ⊆ swTime :=
    Icc_subset_Icc (dates_turn.right.le d.left l) (d.right.le dates_back.right h)
  have aft : swTime ⊆ Icc tLoad tBack := Icc_subset_Icc_left dates_turn.lt.le
  exact .piece d (r.carry.send i).sw (by trop []) le_rfl sub
    (fun _ ht _ hz => r.locSend (aft ht) hz) (stampId Subset.rfl)
    (fun _ ht _ _ => congrFun (r.atSend (aft (sub ht))) _)
    (fun _ ht => r.onShear (Ico_subset_Ico l h ht))

lemma sailSafe : SafeLeg (some i) .sail (r.leave i) := by
  have first : Safe (some i) (r.leave i) (dep .sail) 0.07 :=
    .piece dates_load r.ferry.high.toRides (by trop []) (by trop []) Subset.rfl
      (fun _ ht _ hz => r.ferry.high.loc ht hz)
      (r.aboard_pass.stamp Subset.rfl (size_ferry r.ferry.high dates_load.lt) i)
      (fun _ ht => r.atFerry ht.2) (fun _ ht => by
        rw [onOut, ite_eq_left (ht.2.trans dates_turn.slot)]
        exact r.commandFerry _ (dates_load.active ht))
  have sub : preTime ⊆ Icc tLoad tBack := Icc_subset_Icc_right turn_lt_back.le
  have second : Safe (some i) (r.leave i) 0.07 0.1 :=
    .piece dates_turn (r.carry.send i).pre (by trop []) le_rfl Subset.rfl
      (fun _ ht _ hz => r.locSend (sub ht) hz) (stampId Subset.rfl)
      (fun _ ht _ _ => congrFun (r.atSend (sub ht)) _)
      (fun _ ht => by rw [onOut, ite_eq_left ht.2])
  exact (first.join second).join (r.shear dates_land le_rfl dates_back.slot.le)

lemma issueSafe : SafeLeg (some i) .issue (r.leave i) :=
  (r.shear dates_back dates_land.slot.le le_rfl).join
    (.piece dates_parent r.diagnosis.parent (by trop []) (by trop []) Subset.rfl
      (fun _ ht _ hz => (r.diagnosis.parent_loc _ ht _ hz).trans (by trop []))
      (r.return_pass.stamp r.bunch_sub size_cove i)
      (fun _ ht => r.atParent ht.1) (fun _ ht => r.onParent ht.1))

lemma arriveSafe : SafeLeg (some i) .arrive (r.arrive i) := by
  have first : Safe (some i) (r.arrive i) (dep .arrive) 0.009 :=
    .piece dates_child r.diagnosis.child (by trop []) (by trop []) Subset.rfl
      (fun _ ht _ hz => (r.diagnosis.child_loc _ ht _ hz).trans (by trop []))
      (r.return_pass.stamp r.bunch_sub size_cove i)
      (fun _ ht => r.atChild ht.2) (fun _ ht => by rw [onIn, ite_eq_left ht.2])
  have recd := r.carry.receive i
  have second : Safe (some i) (r.arrive i) 0.009 0.015 :=
    .piece dates_gap recd.toRides (by trop []) le_rfl Subset.rfl
      (fun _ ht _ hz => (recd.loc _ ht _ hz).trans (by trop [])) (stampId Subset.rfl)
      (fun _ ht _ _ => congrFun (r.atReceive ht) _)
      (fun _ ht => by rw [onIn, ite_eq_right ht.1.not_gt])
  exact (first.join second).join
    (.piece dates_dock r.dock.toRides (by trop []) (by trop []) Subset.rfl
      (fun _ ht _ hz => r.dock.loc ht hz)
      (r.quay_pass.stamp Subset.rfl (size_ferry r.dock dates_dock.lt) i)
      (fun _ ht => r.atDock ht.1)
      (fun _ ht => by
        rw [onIn, ite_eq_right (dates_gap.slot.trans_le ht.1).not_gt]
        exact r.commandDock _ (dates_dock.active ht)))

/-! ### Tickets -/

def tickets (d : Fin 3 → Leg → Fleet) : Tickets :=
  ⟨fun l i => ⟨r.page i l, d i l⟩⟩

variable {d : Fin 3 → Leg → Fleet}

section

omit [FarApart]

lemma outbound {l} (hl : l = .sail ∨ l = .issue) :
    ((r.tickets d).side l i).toLogbook = r.leave i := by
  rcases hl with rfl | rfl <;> rfl

lemma sailed : (r.tickets d).Sailed r.u r.b r.v r.w r.c where
  command_in _ _ _ t _ late := by
    change r.onIn t _ = _
    rw [onIn, ite_eq_right late.not_gt]
    rfl
  command_out _ _ _ t _ early := by
    change r.onOut t _ = _
    rw [onOut, ite_eq_left early]
    rfl
  shear l hl _ _ _ _ _ dt := by
    rw [r.outbound hl]
    exact congrFun (r.onShear dt) _
  shear_loc l hl i _ hs t _ dt := by
    rw [r.outbound hl]
    have date := Icc_subset_Icc_left dates_turn.lt.le dt
    change ‖toSide (r.out i _ _)‖ ≤ _
    rw [r.atSend date]
    exact (r.carry.send i).loc _ date _ hs
  parent _ _ _ _ _ late := congrFun (r.onParent late) _
  child _ _ _ t _ early := by
    change r.onIn t _ = _
    rw [onIn, ite_eq_left early]
    rfl
  cove _ _ hs := ⟨_, r.intoCove hs,
    fun _ _ ht => r.atParent ht hs, fun _ _ ht => r.atChild ht hs⟩

lemma aperture : (r.tickets d).Aperture r.tr.openChart := by
  intro l hl i s hs t _ date
  rw [r.outbound hl]
  change r.out i t.col s = _
  rw [r.atSend (Icc_subset_Icc load_lt_approach.le watch.pack_back.le date), ← r.ratio_eq]
  exact r.carry.passes _ _ date _ hs

end

lemma apart [Direct] (foot : Footprint) {t} (ht : t ∈ Leg.sail.full)
    (hs : s ∈ slab i) {z} (hz : z ∈ abroad none) :
    toll⁻¹ ≤ ‖r.out i t.col s - Direct.ticket.pos t z‖ := by
  have date := dates_sail.mem ht
  rcases le_total t.col tLoad with low | high
  · obtain ⟨_, hw, e⟩ := (foot.hits t ht z hz).1 low
    rw [r.atFerry low hs, ← e]
    exact le_trans (by trop []) (r.ferry.gap ⟨date.1, low⟩
      (r.aboard_pass.maps i hs) hw)
  · have on : t.col ∈ Icc tLoad tBack := ⟨high, date.2.trans Guard.dStart_lt_back.le⟩
    rw [r.atSend on]
    have away := (foot.hits t ht z hz).2 high
    trop [away, (r.carry.send i).loc _ on _ hs,
      Assembly.dist_to (r.tr.send i t.col s) (Direct.ticket.pos t z)]

lemma visible {l : Leg} (hl : l ≠ .toMain) {t} (ht : t ∈ l.full) :
    Visible t.col (fun i => (r.page i l).pos t) := by
  cases l with
  | toMain => contradiction
  | sail => exact r.visible_out (Icc_subset_Icc_right dates_issue.lt.le (dates_sail.mem ht))
  | issue => exact r.visible_out (Icc_subset_Icc_left dates_sail.lt.le (dates_issue.mem ht))
  | arrive => exact r.visible_into (dates_arrive.mem ht)

lemma clear (i l) (hl : l ≠ .toMain) : Clearance (some i) l (r.page i l) := by
  intro t ht _ _ hx hy
  obtain ⟨_, res⟩ := r.visible hl ht
  exact res.co i hx hy

lemma provide [Direct] [ExactOffset] (foot : Footprint) :
    ∃ T : Tickets, T.Ok ∧ T.Returns ∧ T.Sailed r.u r.b r.v r.w r.c ∧
      ∃ F, T.Aperture F ∧ Sweep r.u r.base r.ramps r.b F := by
  choose d ok receipt using fun i =>
    printSide r.sailSafe r.issueSafe r.arriveSafe (r.clear i) r.start r.issue r.finish
  exact ⟨r.tickets d, ⟨fun l i => ok i l, fun _ hl _ ht => r.visible hl ht,
    fun _ _ ht _ hs _ hz => r.apart foot ht hs hz⟩, holds_of_all (fun k i => receipt i k),
    r.sailed, _, r.aperture, r.carry.aperture⟩

end Route

variable [FarApart]
  [Direct] [ExactOffset] [GoodPassage] [Commission] [PassageWorks]
  [NominalLaunch.Early] [Nominal] [Routes] [Playback]

theorem canSail (ratio_eq : plans.Q = ratio) (foot : Footprint) : CanSail where
  booking {b v w c} hb diag := by
    obtain ⟨tr, carry⟩ := Playback.plays.carry hb diag.cove
    have ha := Playback.plays.adm.recodes.mem diag.cove
    let r : Route := ⟨_, _, _, _, _, tr, _, _, _, diag, carry, Playback.good.q,
      ratio_eq, GoodPassage.sail, GoodPassage.dock.low,
      PassageWorks.sail hb ha, PassageWorks.dock hb ha⟩
    exact r.provide foot

end Booking

public theorem book :
    WStep
      (FarApart GoodPassage PassageWorks CanCross Fits Program.Reference BufferedCylinder.SignalOK
        Playback Booking.ExactOffset)
      (Direct DirectOk DirectLands DirectSailed : CanSail) := by
  filter_upwards
  intros
  obtain ⟨d, ok, lands, sailed, foot⟩ := Booking.Nonstop.provide
  exact ⟨d, ok, lands, sailed, Booking.canSail Fits.q foot⟩

end StableCascade.PacketTravel

end

end OAI.MathematicalPhysics.NavierStokes
