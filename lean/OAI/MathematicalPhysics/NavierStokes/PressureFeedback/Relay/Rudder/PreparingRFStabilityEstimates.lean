module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Rudder.Carry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FirstVariation.WeightsForForwardStability
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeSplittingAtPivot
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight.Single
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Silence
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Relay.Rudder

open Analysis.AsymptoticField Set Filter PressureFeedback SymbolAlgebra NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]
variable {w : World Index}

@[expose] public section

/-! ## Arena for both postures -/

/-- All data for both postures; `g` means already skimmed in the short case. -/
structure Itinerary (w : World Index) where
  e : Ship
  g : Deck
  b : ℝ
  s : Score w 16
  f : Flight w 16
  r : Ride w
  call : Call
  rise : FirstVariation.Rise
  wall : ℝ
  price : ℝ
  seed : Stack.Seed w.Sym
  pulse : DifferentialLayer.Vec w.Sym
  ring : AsymptoticVector3 → (𝓡 → AsymptoticMatrix3) → 𝓡 → AsymptoticMatrix3

abbrev Itinerary.play (P : Itinerary w) : SeedResponse.Play w 16 where
  probe := probe
  lanes := P.g.lanes
  k := FirstVariation.k last
  rise := P.rise
  price := P.price
  stop := P.g.stop
  seed := P.seed
  pulse := P.pulse
  ring := P.ring

structure Itinerary.Standard (P : Itinerary w) : Prop where
  wall : P.wall = FirstVariation.seam
  rise : P.rise = P.e.boost w
  delta (t x) :
    P.g.delta (t, x) = exp (P.e.rise t x - Expo.gain / 2)
  tint : Tint P.r P.seed.state.1

structure Itinerary.Skim (P : Itinerary w) : Prop where
  wall : P.wall = 0
  rise : P.rise = fun _ _ => FirstVariation.flat
  delta : P.g.delta = fun _ => 1
  low : ∀ t ∈ P.g.span, ∀ x, P.e.rise t x = 0

/-- One watch with rig, nominal ride, keys and matching Echo play. -/
structure Cruise (w : World Index) extends Itinerary w where
  rig : Rig e g b s f
  carriage : Carriage e g s f r
  keys : Keys e g g.stop s f
  posture : toItinerary.Standard ∨ toItinerary.Skim
  plays : SeedResponse.Plays toItinerary.play s f
  nonneg : 0 ≤ call.price
  playsPrice : price ≤ call.price
  playsPulse (x) : x.1 ∈ g.W → ∀ t ∈ g.span,
    call.pulse (t, x) = s.ell last.castSucc • w.pathV x pulse t
  playsStress (M S) : NearlyInternalOn M g.zone →
    (∀ x ∈ g.W, ∃ h, EqOn h (fun t => M (t, x)) g.span ∧
      EqOn (ring x h) (fun t => S (t, x)) g.span) → call.law M S

namespace Cruise

variable (P : Cruise w)

lemma ok : (free P.s).OK := free_ok P.rig.ok

/-- Ungated stack, directly reusing all slot operations of the score.
Written to promote sharing of projections. -/
def stack := { P.s.stack with pref := P.s.Early }

lemma stack_free : P.stack = (free P.s).stack := by
  unfold stack
  rw [← show (free P.s).stack.pref = P.s.Early from funext free_pref]
  rfl

lemma structure' : P.stack.Structure :=
  P.stack_free.symm ▸ P.ok.stackLaws

variable [Separated p]

lemma grade {u} (hu : Flight.entry ≤ u) : (free P.s).Grade u FirstVariation.solverGap where
  cost i := { (P.rig.solo.cost i).raise hu with }
  coarse j := by
    change ‖P.s.ell j‖ ≤ _
    rw [P.rig.ell, FinalInsertion.Master.ell, norm_cpowN, Real.exp_le_exp, neg_le_neg_iff]
    exact le_add_of_le_of_nonneg (by separate) (mul_nonneg (Nat.cast_nonneg _)
      (by unfold FinalInsertion.Master.gap; separate))
  gapLen i := by
    change ‖(P.s.ell _)⁻¹ * P.s.ell _‖ ≤ _
    rw [P.rig.ell]
    simp only [FinalInsertion.Master.ell, norm_mul, norm_inv, norm_cpowN, ← Real.exp_neg,
      ← Real.exp_add, Real.exp_le_exp, FinalInsertion.Master.toll,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, FinalInsertion.Master.gap]
    lintrop []

lemma good_probe {u} (hu : Flight.entry ≤ u) {r} (hr : r ≤ 0) :
    P.stack.Good (A.probe probe r) u FirstVariation.solverGap :=
  P.stack_free.symm ▸ P.ok.good_probe (P.grade hu) probe hr

lemma module_ok {u} (hu : Flight.entry ≤ u)
    {W : A.Window} {r} (h : W.Good w.box r) (i) :
    (P.stack.cell i).ModuleGood (A.probe probe r) (W.gauge probe) u FirstVariation.solverGap :=
  P.stack_free.symm ▸ P.ok.moduleGood ((P.grade hu).cost i) h probe

def arena : FirstVariation.Arena w.box where
  stack := P.stack
  rise := P.rise
  wall := P.wall
  regime := P.posture.imp (·.wall) (fun h => ⟨h.wall, h.rise⟩)
  good := by
    rcases P.posture with h | h <;> rw [h.rise]
    · exact P.rig.boost
    · exact A.goodWeight_const ..
  range := by
    rcases P.posture with h | h <;> rw [h.rise]
    · exact fun _ _ _ _ => P.e.rise_range ..
    · exact fun _ _ _ _ => ⟨FirstVariation.flat_bounds.1,
        FirstVariation.flat_bounds.2.trans (by separate)⟩
  wave i := congrArg A.const (congrFun P.rig.ell i.castSucc)
  freq i := congrArg A.const (congrArg Inv.inv (congrFun P.rig.ell i.castSucc))
  solid := P.good_probe (by separate)
  moduleGood h i := P.module_ok (by separate) h i
  avg_quiet x := Score.indep_avg P.rig.solo.last x
  final_avg x :=
    (Score.indep_avg P.rig.solo.last x).symm.trans
      (Score.commute_avg (fun k _ => A.avg_comm probe k) x)
  quiet := P.rig.ok.indep_inv _ _

end Cruise

/-! ## Amp weights on the watch

The slot pivots will need through-prefix bounds, with time in
the actual span (not including the collar). Use extrapolation
to price back on the collar.
-/

abbrev onWatch (w : World Index) (r : FirstVariation.Rise) : FirstVariation.Rise :=
  fun t x => r (t - w.start) (w.dx * x)

namespace Table

variable {e : Ship} {g : Deck} {b : ℝ} (h : Table e g b w)
include h
variable {r : FirstVariation.Rise}

lemma monotone (hr : A.GoodWeight w.box r)
    {x} (hx : x ∈ w.W) {t t'} (ht' : t' ∈ g.span) (ht : t ∈ Icc w.start t') :
    onWatch w r t x ≤ onWatch w r t' x := by
  have q := (h.world.here_mem (p := (t', x, 0))).mpr ⟨h.span ht', hx, trivial⟩
  exact hr.causal _ q.1 _ q.2.1 _
    (mem_uIcc.mpr (.inl ⟨sub_nonneg.mpr ht.1, sub_le_sub ht.2 le_rfl⟩))

lemma point {a : w.Sym} {X} (ha : (A.amp r).B a X) {t x}
    (ht : t ∈ g.span) (hx : x ∈ w.W) (θ) :
    ‖a (w.here (t, x, θ))‖ ≤ exp (X + onWatch w r t x) :=
  ha _ (h.world.here_mem.mpr ⟨h.span ht, hx, trivial⟩)

lemma pointV {a : DifferentialLayer.Vec w.Sym} {X} (ha : (A.amp r).vec.B a X) {t x}
    (ht : t ∈ g.span) (hx : x ∈ w.W) (θ) :
    ‖w.pathV (x, θ) a t‖ ≤ exp (X + onWatch w r t x) :=
  (pi_norm_le_iff_of_nonempty _).mpr (fun i => h.point (ha i) ht hx θ)

lemma ampV (hr : A.GoodWeight w.box r) {a : DifferentialLayer.Vec w.Sym} {X} :
    (A.amp r).vec.B a X ↔ ∀ t ∈ g.span, ∀ x ∈ w.W, ∀ θ,
      ‖w.pathV (x, θ) a t‖ ≤ exp (X + onWatch w r t x) := by
  refine ⟨fun k _ ht _ hx => h.pointV k ht hx, fun k i q hq => ?_⟩
  rw [← h.world.here_there q] at hq ⊢
  rcases h0 : w.there q with ⟨t, x, θ⟩
  rw [h0] at hq
  have m := h.world.here_mem.mp hq
  change ‖w.pathV (x, θ) a t i‖ ≤ _
  apply (norm_le_pi_norm _ _).trans
  apply h.extrapolate
    (Beat.of_nice (h.world.nice_vec a) m.2.1 subset_rfl subset_rfl) m.1
  intro s hs close
  have eq := hr.stable _ hq.1 _ hq.2.1 (s - w.start)
    (by simpa [Metric.mem_ball, dist_eq_norm, World.here, h.world.box_bt, h.bt]) _
    (Metric.mem_ball_self (Real.exp_pos _))
  rw [← eq]
  exact k _ hs _ m.2.1 _

end Table

/-- Through the span (not necessarily agreeing elsewhere). -/
def Displays (g : Deck) (a : DifferentialLayer.Vec w.Sym) (f : Relay.Pt → AsymptoticVector3) : Prop :=
  ∀ t ∈ g.span, ∀ x ∈ w.W, ∀ θ, f (t, x, θ) = w.pathV (x, θ) a t

abbrev avg (a : DifferentialLayer.Vec w.Sym) := A.avg probe ∘ a
abbrev osc (a : DifferentialLayer.Vec w.Sym) := A.osc probe ∘ a

omit [Params] in
lemma windowV {W : A.Window} {a : DifferentialLayer.Vec w.Sym} {X} :
    (W.gauge probe).vec.B a X ↔
    (A.amp W.mean).vec.B (avg a) X ∧ (A.amp W.osc).vec.B (osc a) X :=
  (forall_congr' (fun _ => A.window_iff)).trans forall_and

lemma Table.costs {e : Ship} {g : Deck} {b : ℝ} (h : Table e g b w)
    {a : DifferentialLayer.Vec w.Sym} {f} (hf : Displays g a f) {C} :
    g.Costs f C ↔ ∀ t ∈ g.span, ∀ x ∈ w.W, ∀ θ,
      ‖w.pathV (x, θ) (avg a) t‖ ≤ C ∧ ‖w.pathV (x, θ) (osc a) t‖ ≤ g.delta (t, x) * C := by
  rw [Deck.Costs, ← h.W]
  refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun x =>
    forall_congr' fun hx => forall_congr' fun θ => ?_
  have m : (t, x, θ) ∈ w.S := ⟨h.span ht, hx, trivial⟩

  have eq : intervalIntegral 0 1 (Deck.cycle f (t, x, θ)) = w.pathV (x, θ) (avg a) t := by
    rw [World.pathV, avg, h.world.avg_vec _ _ m]
    refine intervalIntegral_congr fun u _ => ?_
    simpa [Deck.cycle, World.pathV, ea, ← Pi.single_smul] using
      hf t ht x hx (θ + Pi.single probe u)
  dsimp only
  rw [eq, hf t ht x hx θ]
  rfl

/-! ## The deck and meter weights -/

namespace Cruise

variable [Separated p] (P : Cruise w)

/-- Cost of switching between deck and final meter prices. -/
abbrev exchange := p.B 845.1

lemma mean_edges (i t x) :
    0 ≤ P.arena.mean i t x ∧ P.arena.mean i t x ≤ exchange := by
  unfold FirstVariation.Arena.mean
  split <;> constructor <;> lintrop [FirstVariation.spacing i]

/-- Price of probe oscillations, on either watch. -/
abbrev growing := (P.arena.window last).osc

lemma offset :
    ∃ C, ∀ t ∈ P.g.span, ∀ x,
      onWatch w P.growing t x = C + P.e.rise t x := by
  unfold onWatch growing FirstVariation.Arena.window
  rw [ite_eq_left rfl]
  dsimp only [arena]
  rcases P.posture with h | h <;> rw [h.rise]
  · refine ⟨FirstVariation.pad, fun _ _ _ => ?_⟩
    rw [Ship.boost, P.rig.world.inv_dx, sub_add_cancel, add_comm]
  · refine ⟨FirstVariation.flat + FirstVariation.pad, fun _ ht _ => ?_⟩
    rw [h.low _ ht, add_zero]

/-- Oscillation weight is at least deck price and not much larger. -/
lemma delta_edges (t x) :
    0 < P.g.delta (t, x) ∧
    P.g.delta (t, x) ≤ exp (onWatch w P.growing t x) ∧
    exp (onWatch w P.growing t x) ≤ P.g.delta (t, x) * exp exchange := by
  have pad : onWatch w P.growing t x = onWatch w P.rise t x + FirstVariation.pad := by
    unfold growing FirstVariation.Arena.window
    rw [ite_eq_left rfl]
    rfl
  rw [pad]
  rcases P.posture with h | h
  · rw [h.delta, h.rise, onWatch, Ship.boost, sub_add_cancel,
      P.rig.world.inv_dx, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    exact ⟨Real.exp_pos
      _, by lintrop [FirstVariation.spacing last], by lintrop [FirstVariation.spacing last]⟩
  · rw [h.delta, h.rise, onWatch]
    dsimp only
    rw [one_mul, Real.one_le_exp_iff, Real.exp_le_exp]
    exact ⟨zero_lt_one,
      by lintrop [FirstVariation.spacing last], by lintrop [FirstVariation.spacing last]⟩

abbrev final := P.arena.meter last

lemma incoming {a : DifferentialLayer.Vec w.Sym} {f} (hf : Displays P.g a f) {X C}
    (c : P.g.Costs f C) (le : C ≤ exp X) : P.final.vec.B a X := by
  have low := (P.rig.costs hf).mp c
  have k := P.arena.window_good last
  rw [windowV, P.rig.ampV k.mean, P.rig.ampV k.osc]
  constructor <;> intro t ht x hx θ
  · exact (low _ ht _ hx θ).1.trans (le.trans (Real.exp_le_exp.mpr
      (le_add_of_nonneg_right (P.mean_edges _ _ _).1)))
  · rw [add_comm, Real.exp_add]
    have d := P.delta_edges t x
    exact (low _ ht _ hx θ).2.trans ((mul_le_mul_of_nonneg_left le d.1.le).trans
      (mul_le_mul_of_nonneg_right d.2.1 (Real.exp_pos _).le))

lemma outgoing {a : DifferentialLayer.Vec w.Sym} {f} (hf : Displays P.g a f) {X C}
    (ha : P.final.vec.B a X) (le : exp (X + exchange) ≤ C) : P.g.Costs f C := by
  obtain ⟨mean, wave⟩ := windowV.mp ha
  refine (P.rig.costs hf).mpr fun t ht x hx θ => ⟨?_, ?_⟩
  · exact (P.rig.pointV mean ht hx θ).trans ((Real.exp_le_exp.mpr
      (add_le_add le_rfl (P.mean_edges _ _ _).2)).trans le)
  · refine (P.rig.pointV wave ht hx θ).trans ?_
    rw [add_comm, Real.exp_add]
    have d := P.delta_edges t x
    refine (mul_le_mul_of_nonneg_right d.2.2 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, add_comm]
    exact mul_le_mul_of_nonneg_left le d.1.le

/-- On quiet fields only the mean weight matters. -/
lemma weaker (i X) :
    FirstVariation.CarryOn (A.Indep probe) (plain w) X (P.arena.meter i) X := by
  intro a h q
  exact FirstVariation.enter_quiet (FirstVariation.enter (fun _ _ _ _ =>
    le_add_of_nonneg_right (P.mean_edges i _ _).1) h) q

lemma stronger (i X) :
    FirstVariation.CarryOn (A.Indep probe) (P.arena.meter i) X (plain w) (X + exchange) := by
  intro a h q
  exact FirstVariation.leave (fun _ _ _ _ => add_le_add le_rfl (P.mean_edges i _ _).2)
    (FirstVariation.leave_quiet h q)

end Cruise

/-! ## Nominal prices

Deformation of the actual ride and stress returned through it.
We assume only the child and stress equations. They will follow
during replay from the actual lifts and definition of stress.

We only need proximity of deformation to the leading frame at the
*entrance* of each slot, without probe pricing: being quiet it
automatically satisfies this price in the tight ring as well. To price
velocity there we use the seed match. Thus we can price stress and final
deformation in that ring too.
-/

namespace Cruise

variable (P : Cruise w)

lemma deform : P.stack.deform = P.s.stack.deform := rfl

abbrev F (j) := P.stack.deform (P.r.y j)

/-- Nominal deformation and stress equations; stress here at node
`j` is in its layer units (zero at tip). Sufficient for pricing the
nominal motion. -/
structure Wake (S : Node 16 → DifferentialLayer.Mat3 w.Sym) : Prop where
  child (i : Slot 16) :
    P.F i.succ = (P.s.cell i).child (P.F i.castSucc) (P.r.v i)
  stress (i : Slot 16) :
    S i.castSucc = (P.s.cell i).stress (P.F i.castSucc)
      (P.stack.ratio i ^ 2 • S i.succ) (P.r.v i)
  tip : S (Fin.last _) = 0

lemma quiet {i : Slot 16} {a} (ha : P.stack.pref i.castSucc a) : A.Indep probe a := by
  change P.s.Early _ _ at ha
  exact ha probe (by rw [P.rig.solo.last]; exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))

variable [Separated p]

lemma tighten (X) : FirstVariation.CarryOn (A.Indep probe) (plain w) X P.arena.tight X :=
  fun _ c q => q.probe_iff.mpr c

lemma loosen (X) : FirstVariation.Carry P.arena.tight X (plain w) X :=
  fun _ c => Gauge.B.probe_norm c P.arena.wall_edges.2

lemma solid : P.stack.Good P.arena.tight Flight.centerFee FirstVariation.solverGap :=
  P.good_probe (by separate) P.arena.wall_edges.2

lemma tightEst (i) :
    (P.s.cell i).HasEstimates P.arena.tight Flight.centerFee FirstVariation.solverGap :=
  (P.solid.cell i).estimates (by separate)

lemma centerF (j) : P.arena.tight.defo.B (P.f.F j) Flight.centerFee :=
  (P.tighten _).defo (P.rig.ready.center.F_le j) (P.rig.ready.center.F_quiet j)

lemma centerX (i) : P.arena.tight.state.B (P.f.X i) Flight.centerFee :=
  (P.tighten _).state (P.rig.ready.center.X_le i) (P.rig.ready.center.X_quiet i)

abbrev accuracy := -FirstVariation.target - 5 * FirstVariation.margin

/-- Layer velocity vs seeded center, in tight gauge. -/
lemma velocity (i) :
    P.arena.tight.vec.B
      (P.r.v i - (P.f.v i + (FirstVariation.seedAt P.seed i).2.2.2.1)) accuracy := by
  have cheap : (plain w).vec.B
    (P.r.v i - (P.f.v i + (FirstVariation.seedAt P.seed i).2.2.2.1)) accuracy := by
    rw [← sub_sub]
    have e := (P.plays.seedOK.plain i).size
    exact ((plainV.mpr (P.carriage.near i)).mono (by separate)).sub
      (e.2.2.2.1.mono (by lintrop [FirstVariation.spacing last]))
  -- Cheap in plain. Upgrade by tint on full watch's last layer,
  -- by quietness earlier. No upgrade needed on skim.
  rcases P.posture with h | h
  · by_cases hi : i = last
    · subst i
      intro j
      refine A.probe_iff.mpr ⟨(A.norm_avg ..).trans (cheap j), ?_⟩
      have osc : A.osc probe (P.f.v last j) = 0 :=
        sub_eq_zero.mpr ((P.rig.ready.center.X_quiet last).1 j).symm
      have size : FirstVariation.tau - p.B 817.7 ≤ accuracy + P.arena.wall := by
        change _ ≤ _ + P.wall
        rw [h.wall]
        lintrop []
      rw [FirstVariation.seedAt_last, add_comm (P.f.v _), ← sub_sub,
        Pi.sub_apply, map_sub, osc, sub_zero]
      exact le_trans (h.tint j) (Real.exp_le_exp.mpr size)
    simp only [FirstVariation.seedAt_zero hi, Prod.snd_zero, Prod.fst_zero, add_zero] at cheap ⊢
    refine (P.tighten _).vec cheap (fun j => ?_)
    rw [Pi.sub_apply]
    refine (P.rig.ok.indep_inv i _).sub ?_ ((P.rig.ready.center.X_quiet i).1 j)
    apply P.carriage.voice i j probe
    rw [P.rig.solo.last]
    exact lt_of_le_of_ne (Fin.le_last i) hi
  · unfold FirstVariation.Arena.tight
    rw [show P.arena.wall = 0 from h.wall, A.probe_zero]
    exact cheap

lemma tightVoice (i) : P.arena.tight.vec.B (P.r.v i) Flight.centerFee := by
  have seed := (P.plays.seedOK.tight P.arena i).size.2.2.2.1
  exact ((P.velocity i).mono (by separate)).of_sub ((P.centerX i).1.add (seed.mono (by separate)))

namespace Wake
variable {P} {S} (h : P.Wake S)
include h

/-- Frame accuracy at each entrance by forward propagation. -/
lemma proximity (j : Slot 16) :
    (plain w).defo.B (P.F j.castSucc - P.f.F j.castSucc) accuracy := by
  refine Gauge.B.mono (r := -p.B 817.7 + FirstVariation.buffer j) ?_
    (by lintrop [FirstVariation.spacing j])
  induction j using Fin.induction with
  | zero =>
    rw [Fin.castSucc_zero, F, P.deform, P.carriage.root, P.rig.first]
    exact P.rig.tiny.mono (by lintrop [FirstVariation.spacing 0])
  | succ i ih =>
    rw [← Fin.succ_castSucc, h.child, ← P.rig.ready.center.child]
    have cost := FirstVariation.spacing i.castSucc
    have center := P.rig.ready.center.F_le i.castSucc.castSucc
    have voice := plainV.mpr (P.carriage.near i.castSucc)
    exact ((P.rig.est _).child_frozen
      ((ih.mono (by lintrop [cost])).of_sub center) (P.rig.cheapVoice voice)
      center (P.rig.ready.center.X_le _).1 ih (voice.mono (by lintrop [cost]))
      (by lintrop [cost])).mono (by lintrop [FirstVariation.next i])

lemma frame (i : Slot 16) :
    P.arena.tight.defo.B (P.F i.castSucc - P.f.F i.castSucc) accuracy :=
  have a := Stack.Structure.pref_deform P.structure' (j := i.castSucc) (P.carriage.node _)
  (P.tighten _).defo (h.proximity _)
    ((P.rig.ok.indep_inv i _).subD
      ⟨fun _ _ => P.quiet (a.1 _ _), fun _ _ => P.quiet (a.2 _ _)⟩ (P.rig.ready.center.F_quiet _))

lemma parent (i : Slot 16) :
    P.arena.tight.defo.B (P.F i.castSucc) Flight.centerFee :=
  ((h.frame i).mono (by separate)).of_sub (P.centerF _)

lemma bound (j) : P.arena.tight.defo.B (P.F j) (p.B 812.84) := by
  cases j using Fin.lastCases with
  | last =>
    change P.arena.tight.defo.B (P.F last.succ) _
    rw [h.child]
    exact ((P.tightEst last).child_bound (h.parent last) (P.tightVoice last)).mono (by separate)
  | cast i => exact (h.parent i).mono (by separate)

omit h in
private lemma waveCost {a : w.Sym} (ha : P.arena.tight.B a (-FirstVariation.solverGap)) {M}
    (hM : P.arena.tight.mat3.B M (p.B 812.84)) :
    P.arena.tight.mat3.B (a ^ 2 • M) (-FirstVariation.solverGap) := by
  have k := (P.solid.cell 0).toRingGauge.product
  rw [sq]
  exact (k.smul_mat3 (k.mul ha ha) hM).mono (by separate)

lemma returning (j) : P.arena.tight.mat3.B (S j) (p.B 812.84) := by
  induction j using Fin.reverseInduction with
  | last => rw [h.tip]; exact Gauge.zero _
  | cast i ih =>
    rw [h.stress]
    exact ((P.tightEst i).stress_bound (h.parent i)
      ((waveCost (P.solid.gapLen i) ih).mono (by separate))
      (P.tightVoice i)).mono (by separate)

lemma supplied (i : Slot 16) :
    P.arena.tight.mat3.B (P.stack.ratio i ^ 2 • S i.succ) accuracy :=
  (waveCost (P.solid.gapLen i) (h.returning i.succ)).mono (by separate)

lemma root :
    (plain w).mat3.B (P.stack.ell 0 ^ 2 • S 0) (-FirstVariation.solverGap) :=
  (P.loosen _).mat (waveCost (P.solid.coarse 0) (h.returning _))

end Wake
end Cruise

end

/-!
## Pivot charges

We are not solving any pivot problem here. Instead we need the
frozen a priori estimate, within the velocity restrictions: dormant
off lanes and standard probe band. We assemble the keys, applying
even for empty apertures within the lanes. In the last slot we
split off the probe average and use lag variables on all probe
oscillations, for which the meter pays one offset plus the rise.
The standard probe band is only used in that part.

In every slot the potential price follows from the velocity price by
the ordinary angular homotopy.
-/

namespace Cruise

variable (P : Cruise w)

/-! ### Velocity restrictions -/

/-- A second seal alongside the one from the core. -/
public abbrev Muted := SeedResponse.Muted P.play

def narrow : Score w 16 := { P.s with core := P.g.lanes }

lemma laneOK : P.narrow.OK :=
  { P.rig.ok with core := P.rig.world.open_W.inter P.rig.yard.lanes.compl.isOpen }

public lemma ideal (i) : (P.s.cell i).Ideal P.Muted :=
  P.laneOK.ideal i

lemma avg_muted {a} (ha : DifferentialLayer.VPred P.Muted a) :
    DifferentialLayer.VPred P.Muted (avg a) :=
  fun j => Score.Seal.avg P.laneOK (ha j) probe

lemma zero_of_muted {a} (ha : DifferentialLayer.VPred P.Muted a)
    {t x} (ht : t ∈ P.g.span) (hx : x ∈ w.W) (hl : x ∉ P.g.lanes) (θ) :
    w.pathV (x, θ) a t = 0 :=
  funext fun j => ha j _ ⟨P.rig.span ht, hx, trivial⟩ hl

/-- Velocity in the linearized frozen problem, obeying the gates. -/
public lemma lin_muted (i : Slot 16) {X : DifferentialLayer.State w.Sym} {F v dF S m}
    (hx : DifferentialLayer.VPred (P.s.stack.pref i.succ) X.1)
    (eqn : (P.s.cell i).lin F v dF S m X = 0) :
    DifferentialLayer.VPred P.Muted X.1 := by
  have slow : (P.s.cell i).frozen.Slow ((P.s.cell i).avg ∘ X.1) :=
    fun _ => P.s.slow_avg i _
  have z := (((P.rig.ok.laws i).frozen.pack_zero_iff slow _ _ _).mp eqn).1
  intro j
  have a : (P.s.cell i).avg (X.1 j) = 0 := congrFun z j
  have e : (P.s.cell i).osc (X.1 j) = X.1 j := by rw [Cell.osc, a, sub_zero]
  rw [← e]
  exact (hx j).2.osc_of_inactive (O := P.g.lanesᶜ) P.rig.world
    (fun _ h active hn => hn (P.rig.active _ _ h active))

/-! ### Ordinary contribution -/

abbrev pivot (i : Slot 16) :=
  (P.s.cell i).pivot (P.f.F i.castSucc) (P.f.v i)

/-- Acceptance test: on the last slot, require the argument to be quiet. -/
def Accept (i : Slot 16) (Y : DifferentialLayer.State w.Sym) :=
  i = last → DifferentialLayer.SPred (A.Indep probe) Y

lemma ordinary [Separated p] (i : Slot 16) {x} (hl : x ∈ P.g.lanes) :
    Ordinary w x (P.s.cell i) (P.f.F i.castSucc) (P.f.v i) P.g.stop keyFee (Accept i) := by
  by_cases h : i = 1
  · subst i
    exact fun Z R _ => P.keys.weak x hl Z R trivial
  let k := FinalInsertion.Master.lead i
  have s : Flight.Single P.s probe i k (Accept i) := by
    constructor
    · exact FinalInsertion.Master.lead_ne i
    · rw [P.rig.slot]; exact FinalInsertion.Master.slot_lead i
    · rw [P.rig.slot]; exact fun _ => FinalInsertion.Master.sparse h
    · rw [P.rig.solo.last]
      exact fun e _ hz => hz e.symm
  have z := P.keys.solo x hl k s.ne
  rw [s.slot] at z
  exact P.rig.ready.ordinary s (P.rig.lane hl) P.rig.stop_mem (z h)

lemma span : P.g.span = Icc w.start P.g.stop := by rw [P.rig.start]; rfl

lemma pays {wgt : FirstVariation.Rise} {R : DifferentialLayer.State w.Sym} {r}
    (hR : (A.amp wgt).state.B R r) {t x C}
    (ht : t ∈ P.g.span) (hx : x ∈ w.W) (le : exp (r + onWatch w wgt t x) ≤ C) :
    Pays w t x R C :=
  fun θ => ⟨(P.rig.pointV hR.1 ht hx θ).trans le, (P.rig.point hR.2 ht hx θ).trans le⟩

variable [Separated p]

/-- Ordinary estimate lifted from lines: by causality we can pay the mean
weight at each time over its whole past. -/
lemma calm (i : Slot 16) {Y r} (accepted : Accept i Y)
    (mute : DifferentialLayer.VPred P.Muted Y.1)
    (res : (P.arena.low i).state.B (P.pivot i Y) r) :
    (P.arena.low i).vec.B Y.1 (r + p.B 812.9) := by
  have k := P.arena.mean_good i
  rw [P.rig.ampV k]
  intro t ht x hx θ
  by_cases hl : x ∈ P.g.lanes
  · rw [add_comm r, add_assoc, Real.exp_add]
    have t' := P.span ▸ ht
    refine P.ordinary i hl Y _ accepted rfl t t' _ (Real.exp_pos _) ?_ θ
    intro s hs
    have s' : s ∈ P.g.span := P.span.symm ▸ show _ ∈ Icc _ _ from ⟨hs.1, hs.2.trans t'.2⟩
    exact P.pays res s' hx (Real.exp_le_exp.mpr
      (add_le_add le_rfl (P.rig.monotone k hx ht hs)))
  · rw [P.zero_of_muted mute ht hx hl, norm_zero]
    exact (Real.exp_pos _).le

/-! ### Resonant contribution -/

lemma bell :
    P.s.Bell last probe (P.f.F last.castSucc) (P.f.v last) :=
  show P.s.Bell last probe _ (P.f.X last).1 from
  ⟨P.rig.ok, P.rig.solo.last, P.rig.ready.center.F_quiet _, (P.rig.ready.center.X_quiet last).1,
    det_frozen (P.rig.ok.laws last) (P.rig.ready.center.zero last)⟩

local notation "c" => P.s.cell last
local notation "F₀" => P.f.F last.castSucc
local notation "v₀" => P.f.v last

lemma lagFee :
    (Cell.LagFee (c)) F₀ v₀ (plain w) (A.amp P.growing) Flight.centerFee :=
  P.rig.ready.bill FirstVariation.amp_product fun hx => Gauge.B.amp_prim hx
    (P.arena.window_good last).osc

/-- Resonant estimate lifted from lines: the weight matches actual rise
up to an additive constant. -/
lemma echoLag {Z r}
    (zero : Score.avgState probe Z = 0)
    (mute : DifferentialLayer.VPred P.Muted Z.1)
    (safe : DifferentialLayer.VPred (w.Sane probe) Z.1)
    (res : (A.amp P.growing).state.B (Cell.lagOp (c) F₀ v₀ Z) r) :
    (A.amp P.growing).vec.B Z.1 (r + p.B 812.9) := by
  rw [P.rig.ampV (P.arena.window_good last).osc]
  intro t ht x hx θ
  by_cases hl : x ∈ P.g.lanes
  · obtain ⟨d, e⟩ := P.offset
    rw [e _ ht, add_comm r, add_assoc, ← add_assoc r, ← add_assoc, Real.exp_add, Real.exp_add]
    have k := P.keys.echo x hl
    rw [← P.rig.ready.center.child last] at k
    refine k Z _ (Score.avgState_zero.mp zero) safe rfl _ (Real.exp_pos _) ?_ t (P.span ▸ ht) θ
    intro s hs
    have h := P.span.symm ▸ hs
    exact P.pays res h hx (by rw [e _ h, ← Real.exp_add, add_assoc])
  · rw [P.zero_of_muted mute ht hx hl, norm_zero]
    exact (Real.exp_pos _).le

abbrev velocityFee := p.B 812.95

/-- Convert resonant estimate back to pre-Lag pivot, still on
probe oscillations. Velocity restrictions survive to-Lag because all
coefficients are quiet on the probe, and lane support is an ideal. -/
lemma echo {Y r}
    (zero : Score.avgState probe Y = 0)
    (mute : DifferentialLayer.VPred P.Muted Y.1)
    (safe : DifferentialLayer.VPred (w.Sane probe) Y.1)
    (res : (A.amp P.growing).state.B (P.pivot last Y) r) :
    (A.amp P.growing).vec.B Y.1 (r + velocityFee) := by
  let Z := Cell.toLag (c) F₀ v₀ Y
  have low : (A.amp P.growing).vec.B Z.1 (r + p.B 812.9) := by
    refine P.echoLag (by unfold Z; rw [P.bell.avg_toLag, zero, P.bell.toLag_zero]) ?_ ?_ ?_
    · have k := P.ideal last
      exact k.mulVec_left _ (k.subV mute (k.mulVec_left _ (k.mulVec_left _ (k.h mute))))
    · have k := Asymptotic.Prism.saneInv probe P.rig.ok last
      have hv : DifferentialLayer.VPred (w.Sane probe) v₀ := fun i =>
        Asymptotic.Prism.sane_indep P.rig.world probe (P.bell.velocity i)
      have q := k.adjugate (k.frozen.km hv)
      exact k.mulVec q (k.subV safe (k.mulVec (k.frozen.jacobian hv) (k.mulVec q (k.h safe))))
    · rwa [show _ = P.pivot last Y from (P.bell.to_osc zero).symm]
  rw [← P.bell.id.from_to Y]
  exact (P.lagFee.velocity low).mono (by lintrop [])

/-! ### Splitting for the final slot -/

lemma velocityCharge (i) {Y : DifferentialLayer.State w.Sym}
    (mute : DifferentialLayer.VPred P.Muted Y.1)
    (safe : DifferentialLayer.VPred (w.Sane probe) Y.1) :
    FirstVariation.Velocity (P.s.cell i) (P.f.F i.castSucc)
      (P.f.v i) (P.arena.meter i) velocityFee Y := by
  intro r res
  have extra : r + p.B 812.9 ≤ r + velocityFee := by lintrop []
  by_cases hi : i = last
  · subst i
    rw [windowV]
    let Y₀ := Score.avgState probe Y
    have quiet : DifferentialLayer.SPred (A.Indep probe) Y₀ :=
      Score.avgState_eq.mp (Score.avgState_proj probe Y)
    have blank : DifferentialLayer.VPred P.Muted Y₀.1 := P.avg_muted mute
    have pivotA : P.pivot last Y₀ = Score.avgState probe (P.pivot last Y) :=
      (P.bell.avg_pivot Y).symm
    constructor
    · refine (P.calm last (fun _ => quiet) blank ?_).mono extra
      rw [pivotA]
      exact ⟨(windowV.mp res.1).1, (A.window_iff.mp res.2).1⟩
    · have z : Score.avgState probe (Y - Y₀) = 0 := by
        rw [map_sub, Score.avgState_eq.mpr quiet, sub_self]
      refine P.echo z ((P.ideal last).subV mute blank)
        ((Asymptotic.Prism.saneInv probe P.rig.ok last).subV safe
          (fun i => Asymptotic.Prism.sane_indep P.rig.world probe (quiet.1 i))) ?_
      rw [show P.pivot last (Y - Y₀) = P.pivot last Y -
        P.pivot last Y₀ from Cell.pivot_sub ..,
        pivotA]
      exact ⟨(windowV.mp res.1).2, (A.window_iff.mp res.2).2⟩
  rw [P.arena.meter_eq hi] at res ⊢
  exact (P.calm i (fun h => (hi h).elim) mute res).mono extra

/-! ### Paying for the potential -/

/-- Price in every slot, in its own meter. -/
public theorem coercive (i : Slot 16) {Y : DifferentialLayer.State w.Sym}
    (mute : DifferentialLayer.VPred P.Muted Y.1)
    (safe : DifferentialLayer.VPred (w.Sane probe) Y.1) :
    FirstVariation.Coercive (P.s.cell i) (P.f.F i.castSucc)
      (P.f.v i) (P.arena.meter i) FirstVariation.fee Y := by
  have g : FirstVariation.Admissible (P.s.cell i) P.arena.tight (P.arena.meter i)
      Flight.centerFee FirstVariation.solverGap :=
    ⟨P.solid.cell i, P.module_ok (by separate) (P.arena.window_good i) i, by separate⟩
  have f := P.rig.ok.fastHom_window (P.rig.solo.dual i) (P.arena.window i) probe
  exact g.coercive (v := P.f.v i) f (by separate) (P.centerF _) (P.centerX i).1
    (P.velocityCharge i mute safe) (by separate) (by separate)

end Cruise

end PressureFeedback.Relay.Rudder

end

end OAI.MathematicalPhysics.NavierStokes
