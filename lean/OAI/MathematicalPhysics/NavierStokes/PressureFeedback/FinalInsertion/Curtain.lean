module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Market
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Embarked
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.KPhaseEstimates
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Record
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Badge
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices


open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol
open Cadence VorticityClearance Motor MovingDomain

section

variable [Scale]

/-! ## Locality -/

/-- The score-root description is local. -/
lemma change_root {I : Type} [Fintype I] [DecidableEq I]
    {w : World I} {J : ℕ} {s : Score w J}
    {z y y' P} (h : s.Root z y P) (hs : s.OK)
    (e : EqOn y' y (w.U ×ˢ w.W)) : s.Root z y' P := by
  have near {p} (hp : p ∈ w.U ×ˢ w.W) :=
    e.eventuallyEq_of_mem (hs.open_base.mem_nhds hp)
  refine {
    nice := h.nice.congr hs.world (fun _ hp => e ⟨hp.1, hp.2.1⟩)
    niceP := h.niceP
    vol := fun p hp => by rw [MovingDomain.frame_congr (near hp), h.vol p hp]
    curl := fun p hp => (MovingDomain.curlY_congr (near hp) .rfl).trans (h.curl p hp)
    F := ?_ }
  have edot : EqOn (MovingDomain.dot y' - P) (MovingDomain.dot y - P) (w.U ×ˢ w.W) :=
    fun _ hp => congrArg (· - _) (MovingDomain.dot_congr (near hp))
  have yy := hs.tag_rep h.nice
  have vv b := ((yy b).dot hs).sub (hs.tag_rep h.niceP b)
  rw [h.F, hs.tagFrame_eq yy, hs.tagFrame_eq (fun b => (yy b).congr e),
    hs.tagFrame_eq vv, hs.tagFrame_eq (fun b => (vv b).congr edot)]

/-!
## Probe decay by grading on the seed disc

At actual seed, disc parameter tau/slack.
-/

open Filter Topology in
/-- Velocity prism from position prism. -/
lemma Glitters.dot {w : World (Fin 19)} {f} (g : Glitters w.S f)
    (op : IsOpen w.S) (hr : ∀ z, ‖z‖ < 1 → RegularOn (f z) w.S) :
    Glitters w.S (MovingDomain.dot ∘ f) := by
  intro y hy k
  let e : Pt := (1, 0)
  let d (a z ξ : 𝓡) :=
    a⁻¹ • (f z (VR.cycle y ξ + a • e) - f z (VR.cycle y ξ))
  have pr (a : 𝓡) (ha : y + a • e ∈ w.S) : Asymptotic.Prism (fun z ξ => d a z ξ k) := by
    have l := Asymptotic.Prism.mul (Asymptotic.Prism.const a⁻¹)
      (Asymptotic.Prism.add (g _ ha k) (Asymptotic.Prism.neg (g _ hy k)))
    simpa [d, e, VR.cycle, sub_eq_add_neg, mul_add] using l
  have v : Tendsto (fun a : 𝓡 => y + a • e) (𝓝[≠] 0) (𝓝 y) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu, b⟩ :=
    exists_seq_forall_of_frequently (v.eventually (op.eventually_mem hy)).frequently
  refine Asymptotic.Prism.limit (fun i => pr _ (b i)) ?_
  intro z hz ξ
  have hξ : VR.cycle y ξ ∈ w.S := ⟨hy.1, hy.2.1, trivial⟩
  have hd : HasLineDerivAt 𝓡 (f z) (MovingDomain.dot (f z) (VR.cycle y ξ)) (VR.cycle y ξ) e :=
    hasDerivAt_dirDerivWithin_line ((hr z hz).regAt (op.mem_nhds hξ)).diff e
  exact tendsto_pi_nhds.mp (hd.tendsto_slope_zero.comp hu) k

variable [p : Params]

section

variable [HarmonicTransfer.FarApart]

/-- Oscillation and decay for position or velocity at actual seed. -/
structure Rings (S : Set Pt) (g : Pt → AsymptoticVector3) : Prop where
  spec : Spectral S g
  dim : ∀ y ∈ S, ∀ ξ,
    ‖g (VR.cycle y ξ) - g y‖ ≤ exp (p.B 844 - p.B 900 / 2)

lemma echo_decay {f : 𝓡 → 𝓡 → 𝓡}
    (pr : Asymptotic.Prism f) (b : ∀ z, ‖z‖ < 1 → ∀ ξ, ‖f z ξ‖ ≤ VR.price) :
    VR.Decay (f (tau / slack)) := by
  obtain ⟨band, fee, -⟩ := Asymptotic.Prism.decay pr b seed_disc
  exact ⟨band, fun m => (fee m).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (by tfast) _) (by tfast))⟩

lemma Glitters.rings {w : World (Fin 19)} {f} (pr : Glitters w.S f)
    (b : ∀ z, ‖z‖ < 1 → ∀ y ∈ w.S, ‖f z y‖ ≤ exp (p.B 813)) :
    Rings w.S (f (tau / slack)) := by
  have fee (y) (hy : y ∈ w.S) (k) (z) (hz : ‖z‖ < 1) (ξ) :
      ‖f z (VR.cycle y ξ) k‖ ≤ exp (p.B 813) :=
    (norm_le_pi_norm _ k).trans (b z hz _ ⟨hy.1, hy.2.1, trivial⟩)
  refine ⟨fun y hy k => echo_decay (pr y hy k)
    (fun z hz ξ => (fee y hy k z hz ξ).trans (by tfast)), ?_⟩
  intro y hy ξ
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun k => ?_
  have e : ‖f (tau / slack) (VR.cycle y ξ) k - f (tau / slack) (VR.cycle y 0) k‖ ≤ _ :=
    (Asymptotic.Prism.decay (pr y hy k) (fee y hy k) seed_disc).2.2 ξ 0
  rw [show VR.cycle y 0 = y by simp [VR.cycle]] at e
  exact e.trans (by tfast)

end

/-!
### Warm pieces
-/

section Warm

wvariable Staffed
variable {f} (g : Rainbow f) {i} (hi : i ≤ nodeV)
include g hi

lemma Rainbow.earned {z} (hz : ‖z‖ < 1) :
    LayerMatching.Earned (extra i) (flag false) 17 (f z) (Closet.lend (f z) i) :=
  (Staffed.runs (g.opens z hz)).earned hi

lemma Rainbow.glitters :
    Glitters (audience i) (fun z => (Closet.lend (f z) i).Y) :=
  fun _ hy => (Staffed.rainbow g hi).y _ hy.1 _ hy.2.1 _

omit hi in
/-- A graded family gives probe band control throughout its disc. -/
public lemma Rainbow.spool {z} (hz : ‖z‖ < 1) : (load (f z)).Spool :=
  ⟨Staffed.runs (g.opens z hz), fun hi y hy k =>
    (Asymptotic.Prism.decay (g.glitters hi y hy k)
      (fun _ a _ =>
        (norm_le_pi_norm _ k).trans ((g.earned hi a).y_size _ ⟨hy.1, hy.2.1, trivial⟩)) hz).1⟩

wvariable HarmonicTransfer.FarApart

lemma Rainbow.read {r} (rd : (extra i).Reader r) (fee : ∀ x ∈ (extra i).Ω, ‖r x‖ ≤ VR.price)
    {y} (hy : y ∈ audience i) :
    VR.Decay (fun z => r ((Closet.lend (f (tau / slack)) i).q (VR.cycle y z))) :=
  echo_decay ((Staffed.rainbow g hi).read _ hy.1 _ hy.2.1 _ _ rd)
    (fun _ hz _ => fee _ ((g.earned hi hz).in_Ω _ ⟨hy.1, hy.2.1, trivial⟩))

wvariable Ready

lemma Rainbow.audible :
    Audible (audience i) (Closet.lend (f (tau / slack)) i).Y := by
  let w := (extra i).stage (flag false)
  have b := Ready.blue hi
  have v := (g.glitters hi).dot (b.ok.stage (Ready.pass hi)).open_S
    (fun _ hz => (g.earned hi hz).playedY.reg)
  refine ⟨((g.glitters hi).rings
    (fun _ hz _ hy => ((g.earned hi hz).y_size _ hy).trans (by tfast))).spec,
    (v.rings ?_).spec⟩
  intro z hz y hy
  have jet := (g.earned hi hz).y_jet b.ok (Ready.pass hi) hy
  let t : 𝓡 := cpowN (-p.S 209.5)
  have bt : w.bt = p.S 209.5 := b.bt
  have step : t • (1, 0) ∈ w.dirs :=
    ⟨by simp [t, bt], by simp [World.cap]⟩
  exact (jet.dirDerivWithin_of_smul_mem (by tfast) step).norm.trans (by tfast)

end Warm

/-!
## Prices for offsets at every level
-/

omit [Scale] p in
lemma pull_difference {G : Type} [AddCommGroup G] {x y z t s : G}
    (h : x + y - z = x - t + s) : y = s + (z - t) := by
  rw [← add_right_inj x, sub_eq_iff_eq_add.mp h]; abel

section

wvariable HarmonicTransfer.FarApart

lemma offset_rate (i : Fin 17) :
    tax (terms.p i) - terms.w i.castSucc ≤ -p.B 824 := by
  change tax (p.B 812.7) - Master.toll i.castSucc ≤ _
  exact (sub_le_sub_left (Phrase.toll_low _) _).trans (by tfast)

lemma carry_rate (i : Fin 17) :
    tax (terms.p i) - terms.a i.castSucc ≤ -(p.B 814 + p.B 823) := by
  have lo := (add_le_add (Phrase.target_low _) le_rfl).trans (Phrase.target_drop i)
  change tax (p.B 812.7) - target i.castSucc ≤ _
  exact (sub_le_sub_left lo _).trans (by tfast)

end


section

wvariable Settled

lemma desk_workspace (d) : (desk d).D ⊆ span ×ˢ arena := by
  rw [desk_D, PortEnvironment.Launch.domain, ite_eq_left rfl]
  exact fun _ h => ⟨h.1, h.2.1⟩

end

open scoped Matrix Matrix.Norms.Elementwise

section

wvariable Tuned

lemma room_era : Room.world.U ×ˢ Room.world.W ⊆ Gap.d.eraLedger.dom :=
  (Tuned.both false).patch.theater.sub

end

wvariable Fair

lemma era_D : Gap.d.eraLedger.dom ⊆ Gap.d.D :=
  fun _ h => (Fair.road false).climate.era_sub h.1 h.2

wvariable Tuned Settled Location

lemma glue_stage : Glue.Stage (score false) arena (span ×ˢ pen) where
  openU := room_time false ▸ (Fair.road false).climate.open_U
  openW := (Tuned.both false).patch.theater.op
  sub := room_arena
  core := fun _ h => ⟨Location.U.le h.1, room_pen h.2⟩
  inset := (Tuned.both false).inset

-- Keep common contexts for the remainder of the restoration.

wvariable HarmonicTransfer.FarApart Rehearsed
wvariable Repinning.Base VorticityClearance.Rough VorticityPreparation.LaunchDepth.Cabinet

/-- Root in place. -/
structure Founded (c : Offer) : Prop where
  here : ball.Here c
  gap : Gap.Arrives c.1 (grease c tau)

section

wvariable Backing Credit

omit [Rough] in
/-- On any closed offer the gap construction applies. Only support and regularity
of the stress needed here: the estimates are for the market. -/
lemma Closed.steering {c} (h : Closed c) : Gap.Steering c.1 (grease c tau) := by
  rcases h with ⟨h, w, wins⟩
  have allow : Allows false tau := allows false
  have rr := (Fair.token h allow).recital
  have hs : DifferentialLayer.MPred (score false).Seal (slab c tau) :=
    fun i j => (rr.loc i j).2
  have hw := (Tuned.both false).score.world
  have road := Fair.road false
  have mild := road.calm h
  have tiny : change ≤ Gap.tiny := by tfast
  have seal₀ := Backing.tiny
  have sealed : Seal c.1.p := by
    rw [Fair.same h]
    exact ⟨seal₀.reg, fun x => (seal₀.jet x).mono (by tfast), seal₀.inside, seal₀.curl⟩
  refine {
    valid := h.valid road.toOK
    settlement := ⟨_, wins⟩
    mild := {
      pos := by tfast
      small := by rw [desk_tier]; tfast
      loan := mild.loan.mono tiny
      lit := mild.lit }
    fee := (Fair.fee h).mono tiny tiny tiny
    reg := sealed.reg
    spark := (Credit.slowly sealed).spin
    grease := ?_
    inside := ?_ }
  · exact (hw.reg_padM glue_stage.openW glue_stage.inset hs).comp
      (RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const 0)))
      (fun _ hz => ⟨Location.U.ge hz.1, trivial⟩)
  · intro q hq hn
    refine ⟨hq.1, room_pen (by_contra fun h => hn ?_)⟩
    exact Score.seal_padM hs (Location.U.ge hq.1) h

wvariable Gap.Pass

lemma Closed.founded {c} (h : Closed c) : Founded c :=
  ⟨h.1, Gap.Pass.arrives h.steering⟩

end

/-!
## Mechanical root

Use relative kinematics with the curl-free correction velocity.
-/

/-- Correction in the relative convention. -/
def corr (c : Offer) := correction Gap.d c.1.v

wvariable Across Canteen
variable [CellTheory]

namespace Founded

variable {c : Offer} (h : Founded c)
include h

omit [Location] [HarmonicTransfer.FarApart] [Across] [CellTheory] in
/-- Physical data for symbolic kinematics, since the room
is strictly inside the era on which the root agrees. -/
lemma rooted {η} (a : Allows false η) :
    (score false).Root (run c η) (Gap.root c.1) (corr c) := by
  have m := Tuned.both false
  have road := Fair.road false
  have srv := m.service road.climate
  have fed := srv.feed (road.calm h.here)
  refine change_root (fed.restore (Fair.token h.here a).recital.yield.root ?_) m.score
    (h.gap.era.mono room_era)
  intro q hq
  have op := road.climate.open_U.prod road.climate.open_era
  rw [← MovingDomain.frame_congr (h.gap.era.eventuallyEq_of_mem (op.isOpen.mem_nhds hq))]
  exact h.gap.active.1.move.vol q (desk_workspace false (era_D hq))

wvariable Motorway

omit [Location] [Rehearsed] [Across] [Canteen] [CellTheory] in
lemma corr_bound {q} (hq : q ∈ Room.world.U ×ˢ Room.world.W) :
    ‖corr c q‖ ≤ exp (p.B 813) := by
  have hu := era_D (((Fair.road false).ride h.here).drift.maps (room_era hq))
  rw [corr, correction, ite_eq_left (desk_tier _)]
  exact ((Fair.road false).climate.belt.velocity.bound hu).trans (by rw [desk_tier]; tfast)

section

wvariable Atlas.Publish

omit [Rehearsed] [Canteen] [CellTheory] in
/-- Physical gradient of correction reads very close to that of the
rough carrier, which agrees with cleared desk placement on these lanes. -/
lemma corr_gradient {q} (hq : q ∈ Room.world.U ×ˢ Room.world.W) :
    ‖MovingDomain.jacY (Gap.root c.1) (corr c) q -
      MovingDomain.jacY Rough.y (MovingDomain.dot Rough.y) q‖ ≤
      exp (-p.B 817.7) := by
  let u := MovingDomain.along (relabel Gap.d c.1.v) q
  have he := room_era hq
  have ride := (Fair.road false).ride h.here
  have drift := ride.drift
  have hu := era_D (drift.maps he)
  have mem := (Tuned.both false).score.open_base.mem_nhds hq
  have C := (Fair.road false).climate
  have carry : MovingDomain.jacY (Gap.root c.1) (corr c) q = MovingDomain.strainY Gap.d.Y u := by
    rw [MovingDomain.jacY_congr ((h.gap.era.mono room_era).eventuallyEq_of_mem mem) .rfl,
      corr, correction, ite_eq_left (desk_tier _)]
    exact MovingDomain.jacY_comp (drift.Q.regAt he) (drift.Q.det _ he)
      (C.move.regAt hu) (C.move.reg_dot.regAt (C.move.nhds hu))
  have rough : EqOn Rough.y Gap.d.Y (Room.world.U ×ˢ Room.world.W) := by
    change EqOn Rough.y InsertionBounds.base.Y _
    rw [Atlas.Publish.y, Location.U, Location.W]
    exact fun _ x => Across.active ⟨x.1, x.2.1, .inl x.2.2⟩
  rw [carry]
  change ‖_ - MovingDomain.strainY Rough.y q‖ ≤ _
  rw [MovingDomain.strainY_congr (rough.eventuallyEq_of_mem mem)]
  have off := drift.near.offset C.layout.epoch ride.wind_ok.lt
  exact ((off.diff (C.belt.grad.restrict C.era_sheet)).bound he).trans (by rw [desk_tier]; tfast)

end

/-!
## Housing with independent seed

Keep the same root while varying seed; we still have the full
kinematic payoff, in particular for **absolute** velocity.
-/

/-- Proximity to rough clearance on the enlarged floor. -/
structure Housed (Y : Pt → AsymptoticVector3) : Prop where
  nice : floor.Nice Y
  position {y} : y ∈ floor.S →
    ‖Y y - Rough.y (y.1, y.2.1)‖ ≤ exp (-p.B 824)
  velocity {y} : y ∈ floor.S →
    ‖MovingDomain.dot Y y - MovingDomain.dot Rough.y (y.1, y.2.1)‖ ≤ exp (-p.B 823)

section Housing

variable {η} (a : Allows false η)
include a

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.BufferedCylinder.Appointment]
  [Settled] [Location] [HarmonicTransfer.FarApart] [Across] [Canteen] [CellTheory] [Motorway] in
lemma weave : Glue.Weave (score false).stack (stock false) terms (run c η) 17 :=
  (Fair.token h.here a).recital.yield.weave (Tuned.setup false)

abbrev layers (c : Offer) (η : 𝓡) (j) := Glue.offset (score false).stack (run c η) j

variable (j : Fin 18)

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.BufferedCylinder.Appointment]
  [Settled] [Location] [Across] [Canteen] [Motorway] in
lemma shift_bound : ‖layers c η j‖ ≤ exp (-p.B 824) := by
  have g := (h.weave a).total j.le_last (fun i _ => offset_rate i)
  have o := (Tuned.setup false).stock
  have b {v} (hv : (stock false).shift.B v (-p.B 824)) : ‖v‖ ≤ exp (-p.B 824) :=
    (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i =>
      o.bound (o.weaken (hv i) (by decide) (by decide))
  exact max_le (b g.1) (b g.2)

omit [Location] [Across] in
/-- Symbolic absolute velocity shift. The relative velocity increment
has the same gain as displacement; to convert back it suffices to pay
carrying through the last slot. -/
lemma velocity_bound : ‖(score false).stack.velocity (layers c η j).1‖ ≤ exp (-p.B 823) := by
  have root := h.rooted a
  have ok := Tuned.ok false
  have align := ok.aligned root
  have w := h.weave a
  have e := w.velocity align j j.le_last
  rw [Glue.velocity_traj] at e
  let f := (score false).tag (corr c)
  let pull := Glue.carried (score false).stack (run c η) j
  have v : (score false).stack.velocity (layers c η j).1 = (layers c η j).2 + (pull ∘ f - f) :=
    pull_difference e
  rw [v]
  refine um_add ((norm_snd_le _).trans ((h.shift_bound a j).trans (by tfast))) ?_
  refine (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr fun i => ?_
  have fee : ‖f i‖ ≤ exp (p.B 813) := by
    rw [show f = _ from Score.tag_one (s := score false) rfl _]
    refine ok.world.norm_le.mpr (fun p hp => ?_)
    change ‖SymbolAlgebra.A.vec (Room.world.here p) (Room.world.writeV (aside (corr c))) i‖ ≤ _
    rw [ok.world.writeV_apply root.niceP hp]
    exact (norm_le_pi_norm (corr c (p.1, p.2.1)) i).trans (h.corr_bound ⟨hp.1, hp.2.1⟩)
  exact (w.carried_err j.le_last (align.prefP i) (fun i _ => carry_rate i)).trans
    ((mul_le_mul_of_nonneg_left fee (Real.exp_nonneg _)).trans (by tfast))

section

omit [Across]

lemma housed_layer : Housed ((score false).lay (run c η) (Gap.root c.1) j) := by
  have w := h.weave a
  have ok := Tuned.ok false
  constructor
  · rw [Score.lay, Score.physical_one (s := score false) rfl]
    refine h.gap.nice.add ?_
    rw [floor, show span = _ from Location.U.symm]
    exact .pi fun i => ok.world.nice_pad glue_stage.openW glue_stage.inset _
      ((w.offset_loc j j.le_last).1 i).2
  · intro y hy
    rw [Score.lay, Score.physical_one (s := score false) rfl, Pi.add_apply, add_sub_right_comm]
    have n := (norm_fst_le _).trans (h.shift_bound a j)
    exact um_add (h.gap.near (y.1, y.2.1) ⟨hy.1, hy.2.1⟩).1
      ((Room.world.norm_padV_le _ _).trans n)
  · intro y hy
    have ht : y.1 ∈ Room.world.U := Location.U.ge hy.1
    rw [w.dot ok glue_stage.inset (h.rooted a).nice j.le_last ht,
      Score.physical_one (s := score false) rfl, add_sub_right_comm]
    exact um_add ((h.gap.near (y.1, y.2.1) ⟨hy.1, hy.2.1⟩).2.trans (by tfast))
      ((Room.world.norm_padV_le _ _).trans (h.velocity_bound a j))

lemma housed : Housed (house c η) := h.housed_layer a 17

lemma leaf (b) : FinalInsertion.Near (sample (score false).phase.theta b (house c η)) := by
  intro q hq
  let y : Pt := (q.1, q.2, (score false).phase.theta q.2 + b)
  have hy : y ∈ floor.S := ⟨hq.1, hq.2, trivial⟩
  have ht : y.1 ∈ Room.world.U := Location.U.ge hy.1
  refine ⟨(h.housed a).position hy, ?_⟩
  have ok := Tuned.ok false
  have w := h.weave a
  have r := (h.rooted a).nice
  have v := (h.housed a).velocity hy
  rw [house, w.dot ok glue_stage.inset r le_rfl ht] at v
  rw [house, w.dot_sample ok glue_stage.inset r le_rfl b (show q.1 ∈ Room.world.U from ht)]
  exact v

end

end Housing

/-!
### Station spectral receipts
-/

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.BufferedCylinder.Appointment]
  [Settled] [Across] [Canteen] [CellTheory] [Motorway] in
/-- Probe grading through the final station lay. -/
lemma glitters : Glitters floor.S (fun z => house c (z * slack)) := by
  have bloom := (Fair.token h.here (allows false)).bloom
  have ok := Tuned.ok false
  have mark := (Tuned.setup false).offset_mark
    (fun z hz => h.weave (allows_disc hz))
    (Asymptotic.Prism.ok_cell 18 ok) bloom.runs le_rfl
  simp only [house, Score.lay, Score.physical_one (s := score false) rfl]
  -- Only the mark matters now. Abstract offsets to avoid reduction through 17 layers.
  generalize Glue.offset (score false).stack = f at mark
  intro y hy k
  exact Asymptotic.Prism.add (Asymptotic.Prism.const (Gap.root c.1 (y.1, y.2.1) k))
    (Asymptotic.Prism.pad (mark.1 k) (Location.U.ge hy.1) y.2.1 y.2.2)

section

wvariable Atlas.Premium

lemma rings :
    Rings floor.S (house c tau) ∧ Rings floor.S (MovingDomain.dot (house c tau)) := by
  have op : IsOpen floor.S :=
    Across.run.time.isOpen.prod (Across.run.op.isOpen.prod isOpen_univ)
  rw [← seed_slack]
  have k {z} (hz : ‖z‖ < 1) := h.housed (allows_disc hz)
  refine ⟨h.glitters.rings ?_, (h.glitters.dot op (fun _ hz => (k hz).nice.reg)).rings ?_⟩
  · intro z hz y hy
    refine um_pass (((k hz).position hy).trans (by tfast)) ?_
    exact (Across.run.size (y.1, y.2.1) ⟨hy.1, hy.2.1⟩).trans (by tfast)
  · intro z hz y hy
    refine um_pass (((k hz).velocity hy).trans (by tfast)) ?_
    have day := Atlas.Premium.rough.dawn.through _ hy.1
    exact (day.velocity y.2.1 ⟨hy.1, hy.2.1⟩).norm.trans (by tfast)

end

/-!
## Playing actual seed

Launch increments: the chord from rehearsal. Euler and exterior velocity.
-/

wvariable Closet Relayed
variable [NearlyInternal.ColKernelTheory]

omit [CellTheory] [Motorway] in
/-- True station: Euler with prescribed launch and incidence. The lay
keeps the image and exterior velocity of the root, for each offset. -/
lemma station (β : Ang) :
    SupplementaryPaths.LaunchedMotion span arena pen (t2.start nodeV) port
      ((snap c).start β) ((snap c).station β) ((snap c).pack.shorter t2 nodeV) 0 ∧
    (∀ q ∈ span ×ˢ arena, Repinning.Safe q.1 ((snap c).station β q)) ∧
    (∀ t ∈ span, ∀ y, ¬ Repinning.Safe t y →
      SupplementaryPaths.aura arena ((snap c).station β) t y =
        SupplementaryPaths.aura VorticityClearance.front Cleared.vanguard t y +
          MovingDomain.glow table.D table.Y c.1.v (t, y)) := by
  have a := allows false
  have r := (Fair.token h.here a).recital
  have fit := (Tuned.heading false).fits
  have launch := fit.unforced (z := run c tau) r.loud.voices (fun i _ => r.vertical i)
  have safe : ∀ q ∈ MovingDomain.along (Gap.root c.1) '' (span ×ˢ arena), Repinning.Safe q.1 q.2 :=
    forall_mem_image.mpr h.gap.safe
  have restore := fit.restore (h.weave a) launch
    Location.U (room_start false) glue_stage Across.run.op (h.rooted a)
    h.gap.start (fun q hq => (safe q hq).here)
    (π := tag c.1) (H := (snap c).pack.shorter t2 nodeV)
  simp only [Pi.zero_apply, Room.world.padV_zero] at restore
  obtain ⟨motion, quiet⟩ := restore h.gap.active β
  rw [desk_launch] at motion
  rw [port, Relayed.bias]
  refine ⟨motion, ?_, ?_⟩
  · intro q hq
    exact without_expected_type safe _ (quiet.image.subset ⟨q, hq, rfl⟩)
  · intro t ht y ext
    refine Eq.trans ?_ (h.gap.glow t ht y)
    rw [SupplementaryPaths.aura_eq ht, SupplementaryPaths.aura_eq ht]
    have incl := glue_stage.inset.sub.trans glue_stage.sub
    exact quiet.exterior (x := (t, y)) fun bad =>
      ext (safe _ (image_mono (prod_mono Subset.rfl incl) bad))

end Founded

/-!
## Curtain

Package station data including probe bounds, launch, exterior
velocity and analyticity on perturbation plots. And finally
additional receipts for the nominal motion.
-/

wvariable Motorway GridOK Relayed Bonded Backing Staffed Atlas.Premium
variable [NearlyInternal.ColKernelTheory]

lemma Founded.staged {c} (h : Founded c) : Staged c := by
  have a : Allows false tau := allows false
  have station := h.station
  have w := h.weave a
  have rainbow := Fair.rainbow h.here
  refine ⟨{
    spool := ?_
    cheap := (show _ = dial from desk_dial true) ▸ Fair.cheap h.here
    pin := ?_
    run := fun β => (station β).1
    safe := ?_
    nice := (h.housed a).nice
    tame := fun _ hy k => (h.rings.1.spec _ hy k).band
    gate := ?_
    quiet := ?_
    probe := ?_
  }, fun β => (station β).2.2, ?_⟩
  · have s := rainbow.spool seed_disc
    rw [seed_slack] at s
    exact s
  · have pin : Repinning.Pin dial Cleared.x :=
      Bonded.bill.pin.mono PortEnvironment.Launch.stepK.pin
    exact pin.add ((show _ = dial from desk_dial false) ▸ (h.here.valid (Fair.road false).toOK).pin)
  · rintro ⟨t, x, θ⟩ hy
    have hs := (station (θ - Stage.reed.phase x)).2.1 (t, x) ⟨hy.1, hy.2.1⟩
    simpa [Picture.station, watch] using hs
  · have tag := w.tag_lay (Tuned.ok false).world le_rfl (b := flag false)
      (S := univ) rfl (Gap.root c.1)
    exact fun y _ => tag.gate _ _ trivial y.2.2
  · intro y hy hx θ
    have ht : y.1 ∈ Room.world.U := Location.U.ge hy.1
    exact (w.lay_off le_rfl _ (p := (y.1, y.2.1, θ)) ht hx).trans
      (w.lay_off le_rfl _ (p := y) ht hx).symm
  · intro y hy
    have pr := (Fair.token h.here a).accent.tiny _ hy
    exact ⟨pr.1, fun _ => (pr.2 _).trans (by tfast)⟩
  · change Seal (Cleared.launch 0 + c.1.p)
    rw [Fair.same h.here]
    exact Backing.launch

wvariable Gap.Pass Credit

/-- Also for calibration families: at fixed seed, the general gap plot
and analytic marking of the layer rolls give station analyticity. -/
lemma showing : Showtime where
  pass h := h.founded.staged
  roll {f} plot closed := by
    have shows z hz := (closed z hz).founded.staged.shows
    have pulse := Gap.Pass.pulse (fun z hz => ⟨_, (closed z hz).steering⟩) plot.pose
    have a : Allows false tau := allows false
    obtain ⟨concert, order⟩ := Fair.family plot (fun _ _ => a) (Disc.const _)
    refine {
      shows := shows
      warm := ⟨fun z hz => (shows z hz).spool, order.fixed, order.plot, Staffed.recital order⟩
      pack := (Repinning.Pack.Plot.const _).add plot.pose.b
      y := ?_ }
    have setup := Tuned.setup false
    have mark := setup.offset_mark
      (fun z hz => (closed z hz).founded.weave a)
      (fun i => (setup.cell i).analytic) concert.runs le_rfl
    intro y hy
    change Disc (fun z => house (f z) tau y)
    simp only [house, Score.lay, Score.physical_one (s := score false) rfl, Pi.add_apply]
    exact (pulse (y.1, y.2.1) ⟨hy.1, hy.2.1⟩).add (Asymptotic.Disc.padV (Mark.ana.vec.mp mark.1) y)

end

open Scrip

public theorem curtain [CellTheory] [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart GridOK Settled Location
      Across Relayed Bonded Atlas.Premium Atlas.Publish
      Tuned Canteen Motorway Ready Staffed Rehearsed Credit Backing Fair
      Success Gap.Pass)
      (Showtime Nominal Gold Passenger Embarked : Recorded) := by
  filter_upwards
  intros
  let n : Nominal := ⟨snap gold⟩
  let g : Passenger := ⟨Gap.root gold.1⟩
  have sold : Closed gold := ⟨Success.here, 0, Success.closed⟩
  have h := sold.founded
  have picture := h.staged
  have a : Allows false tau := allows false
  have token := Fair.token h.here a
  have rings := h.rings
  have rainbow := Fair.rainbow h.here
  have travel : Embarked :=
    { shows := picture.shows
      nice := h.gap.nice
      vol := h.gap.active.1.move.vol
      near := fun _ hy => ⟨(h.gap.near _ hy).1, (h.gap.near _ hy).2.trans (by tfast)⟩
      leaf := h.leaf a
      decay := rings.1.dim
      rate := rings.2.dim
      batch := by
        refine ⟨fuel gold, run gold tau, corr gold, ?_, token.accent.slip,
          eqOn_refl _ _, h.rooted a, fun _ => h.corr_gradient⟩
        rw [← Success.choice]
        exact token.recital.yield }
  refine ⟨showing, n, ⟨rfl⟩, g, travel,
    { «seal» := picture.seal
      spread := Staffed.spread picture.shows.spool.opens
      warm := ?_
      station := ⟨rings.1.spec, rings.2.spec⟩
      read := ?_ }⟩
  · intro i hi
    have w := rainbow.audible hi
    rw [seed_slack] at w
    exact w
  · intro i f hi reader fee y hy
    have w := rainbow.read hi reader fee hy
    rw [seed_slack] at w
    exact w

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
