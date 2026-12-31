module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Persistent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.MomentumColumns
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Tangent
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Climate


open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc PlanarIsometry
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.VorticityClearance.Splice

open Analysis.AsymptoticField MovingDomain Set Cadence Repinning StressInverse PressureFeedback
open BufferedCylinder (Day Hall Signal)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

abbrev finalCost [Params] := rate 813

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address] [Cleared]

/-- Total velocity from n (in room r). -/
abbrev velocity (r : Room) (x : Pack) (n : Vec) :=
  light r.S here n + greedy here x

abbrev force (S : Stress) := -MovingDomain.sdivY here S

structure Acts (r : Room) (S : Stress) (x : Pack) (n : Vec) : Prop where
  src : Source r.S r.K n
  evolves : EqOn (MovingDomain.haul here n)
    (force S + MovingDomain.swirlDrive here (velocity r x n)) r.S

variable [BufferedCylinder.Signal] [Return.Baseline]
  [ReferenceMotion.Plate] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [FinalInsertion.InsertionBounds]

structure Stars (p : AsymptoticVector3 → 𝓡) (η : Vec) (k : Bill) (C : ℝ) : Prop where
  src : Source foyer.S foyer.K (rub here η (vertical p))
  evolves : EqOn (MovingDomain.haul here (rub here η (vertical p)))
    (MovingDomain.swirlDrive here (light foyer.S here (rub here η (vertical p)))) foyer.S
  loaded (x) : x ∈ front →
    MovingDomain.oneForm here (rub here η (vertical p)) (t2.start nodeV, x) = vertical p x
  charge : k = frontCharge (rub here η (vertical p))
  price : MovingDomain.Timely (foyer.book ceiling)
    (light foyer.S here (rub here η (vertical p))) (finalCost * C)

def deltaY (P : 𝓡 → Pass) (z : ST) :=
  deriv (fun s => (P s).fast nodeV z) 0

variable [Base]

structure Duet (S : Stress) (b : Bill) (C : ℝ)
    (p : AsymptoticVector3 → 𝓡) (x : Pack) (n m : Vec) : Prop where
  ship : table.Ship (force S)
  seed : Seal p (finalCost * C)
  core : Function.support p ⊆ sparkCore
  fee : Fee RP.D x (finalCost * C) (finalCost * C) (finalCost * C)
  pin : Pin RP.D x
  pinned : (Cleared.x + x).Pinned
  early : Acts foyer S x n
  late : Acts annex S x m
  seam (y) : y ∈ front → n (t1.launch, y) = m (t1.launch, y)
  loaded (y) : y ∈ front → MovingDomain.oneForm here n (t2.start nodeV, y) = vertical p y
  timely : MovingDomain.Timely (foyer.book ceiling) (velocity foyer x n) (finalCost * C)
  price : MovingDomain.LineExtensionBound (print tower) (velocity annex x m) (finalCost * C)
  redeem : ∃ u : Pass, u.Valid ∧ u.π = Cleared.launch 0 + p ∧
    ∃ e : Bill, Cash RP.D e (rate 814 * C ^ 2) ∧
      request x = (b + (u.prev - (Cleared.pass 0).prev) + e) + frontCharge n + rearCharge m

end

/-!
## The foyer play

Given a pass plot through clearance, take its fast trajectories and
form a rub with their launch and position variations. Here, through
the foyer, the weather is prescribed and fixed. Lighting the rub
therefore gives just the velocity variation of the plot. And the glow
from this same rub gives the charge variation (from next, on the
comparison launch).

We need timely prices on the rub/light, but not spatial prices;
in particular none on this launch from a K spatial solve.
-/

namespace Audition

open Motor
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths (LaunchedMotion)
open ChamberPackets.Cast
open Filter Topology

wvariable Annex Itinerary Express GridOK HarmonicTransfer.FarApart

/-- Timeliness of the fast-position derivative: use regularity on the
joint (parameter × time) slice, via Disc. Uniform CJet in time with
parameter grants CJet in parameter too. So we have radius to spare on
any width/slit to price as Fare. -/
lemma fare {P} (plot : Pass.Plot P) {t x w} (ht : t ∈ foyer.time) (hx : x ∈ front)
    (hw : w ∈ RP.D.width t) :
    Fare (fun s => deltaY P (t + s * w, x)) 1 := by
  have d := GridOK.v.lt.le
  let f z s := (P z).fast nodeV (s, x)
  let lines := ({z : 𝓡 | ‖z‖ ≤ 1} ×ˢ Metric.closedBall (0 : 𝓡) (rate 300)⁻¹)
  let D := ({z : 𝓡 | ‖z‖ < 1} ×ˢ foyer.time)
  have disc : ∀ s ∈ foyer.time, Disc (fun z => f z s) :=
    fun _ h => (Express.trail plot d).y _ ⟨h, hx⟩
  have reg : RegularOn (Function.uncurry f) D := by
    apply Disc.joint Annex.fore.open_time _ disc
    intro z hz
    exact (Express.run (plot.valid hz) Itinerary.zero d).euler.move.reg.comp
      (f := fun s => (s, x)) (by fun_prop) (fun _ h => ⟨h, hx⟩)
  have jet (q) (hq : q ∈ D) : JetBound lines (MovingDomain.dot (Function.uncurry f)) q 1 := by
    apply (Disc.joint_cjet Annex.fore.open_time.isOpen reg disc hq.2
      (fun z hz => (Express.coldY (plot.valid hz) d).jet ⟨hq.2, hx⟩) hq.1).cd
    exact ⟨(norm_one ..).le, Metric.mem_closedBall_self (inv_nonneg.mpr (Real.exp_pos _).le)⟩
  have room : ∃ c : 𝓡, 1 < ‖c‖ ∧ c • ((0, w) : 𝓡 × 𝓡) ∈ lines := by
    obtain ⟨c, hc⟩ := NormSurj.exists_eq (K := 𝓡) (show 0 < rate 300 from Real.exp_pos _)
    refine ⟨c, hc.symm ▸ (by tfast), ?_⟩
    have sw := (Annex.fore.spot 0).width t ht
    have bound : ‖w‖ ≤ 1 / rate 352 ^ 2 :=
      (Annex.fore.dial.norm_le hw).trans ((le_div_iff₀ (pow_pos (Real.exp_pos _) _)).mpr sw)
    constructor
    · simp
    · rw [mem_closedBall_zero_iff, Prod.smul_snd, norm_smul, hc]
      exact (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans (by tfast)
  have o : IsOpen D := (isOpen_lt continuous_norm continuous_const).prod Annex.fore.open_time.isOpen
  have ok := Annex.fore.record.ledger.clock
  have hm : ∀ s ∈ MovingDomain.slit, ((0 : 𝓡), t) + s • (0, w) ∈ D := by
    intro s hs
    exact ⟨by simp, ok.mem ht (ok.same_slit ht hw hs)⟩
  obtain ⟨c, lo, wide⟩ := room
  apply (MovingDomain.fare_of_cjet (reg.cds_univ o [(1, 0)]) o hm
    (fun _ hs => jet _ (hm _ hs)) lo wide).congr
  intro s hs
  have d := (reg.regAt (o.mem_nhds (hm _ hs))).hasDerivAt_dot
  have e : ((0 : 𝓡), t) + s • (0, w) = (0, t + s * w) := Prod.ext (by simp) rfl
  dsimp only
  rw [e] at d ⊢
  exact d.deriv

wvariable Clearances Sales
variable [HarmFrame] [NearlyInternal.ColKernelTheory]

lemma stars {p a P k C} (pos : 0 < C) (fee : ‖a‖ = rate 812.5 * C)
    (stamp : Seal p (codaCost * C)) (core : Function.support p ⊆ sparkCore)
    (plot : Pass.Plot P) (start : P 0 = Cleared.pass 0)
    (line : ∀ z, ‖z‖ < 1 → (P z).π = Cleared.launch 0 + (z / a) • p)
    (tan : HasSlope (fun z => (P z).next) k) :
    Stars p (a • deltaY P) (a • k) C := by
  have coeff : a ≠ 0 := norm_pos_iff.mp (fee ▸ mul_pos (Real.exp_pos _) pos)
  have nh : {z : 𝓡 | ‖z‖ < 1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)

  -- Edit the motion off foyer to have literal base motion.
  let Y (z : 𝓡) (q : ST) := (P z).fast nodeV q + (here q - (P 0).fast nodeV q)
  have root : Y 0 = here := funext fun _ => add_sub_cancel ..
  have variation : change Y = deltaY P := funext fun _ => deriv_add_const _
  have d := GridOK.v.lt.le
  have eq (z) : EqOn ((P z).fast nodeV) (Y z) foyer.S := by
    intro q h
    dsimp only [Y]
    rw [start, ← Clearances.early 0 d h, show Cleared.Y 0 nodeV = here from rfl,
      sub_self, add_zero]

  let wind := (0 : Pack).shorter t2 nodeV
  have run (z : 𝓡) (h : ‖z‖ < 1) :
      SupplementaryPaths.LaunchedMotion foyer.time front inner (t2.start nodeV) (WindingPlacement.gate₂ nodeV)
        (P z).π (Y z) wind 0 :=
    ((Express.run (plot.valid h) Itinerary.zero d).grow spark_inner Annex.fore.inset).congr
      (eq z).symm (eqOn_refl _ _) (eqOn_refl _ _)
  have pulse : Pulse foyer.S Y :=
    fun q h => ((Express.trail plot d).y q h).congr fun z _ => eq z h
  have launch_eq (x z) (hz : ‖z‖ < 1) :
      (P z).π x = Cleared.launch 0 x + z * (a⁻¹ * p x) := by
    rw [line z hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  have path : Pulse front (fun z => (P z).π) :=
    fun x _ => ((Disc.const _).add (Disc.id.mul (.const _))).congr
      (fun z h => (launch_eq x z h).symm)
  have letter : a • change (fun z => (P z).π) = p := by
    funext x
    have e := eventually_of_mem nh (launch_eq x)
    rw [Pi.smul_apply, change, EventuallyEq.deriv_eq e, deriv_const_add,
      deriv_mul_const_field (u := fun z => z), deriv_id'', smul_eq_mul, one_mul,
      mul_inv_cancel_left₀ coeff]

  -- Extract the compact impulse.
  have l : Linearized foyer.S foyer.K Y (fun _ => Function.uncurry wind) (fun _ => 0) :=
    linearized (fun z h => (run z h).euler) pulse (fun _ _ => Disc.const _)
      (eqOn_refl _ _) Annex.fore.outside
  have e := RunPlot.extract run l Annex.fore.ord path a
  have w : change (fun _ => Function.uncurry wind) = 0 := by funext q; simp [change]
  rw [letter, root, variation, w, smul_zero] at e
  let M := rub here (a • deltaY P) (vertical p)
  have src : Source foyer.S foyer.K M :=
    rub_source (Annex.fore.move 0) (Annex.fore.vortex 0) e.reg stamp.reg
      (core.trans spark_inner)
  have g : Generates foyer.S foyer.K here (a • tangent Y) 0 0 M :=
    e.played Annex.fore.inlage Annex.fore.outside src.inside
  refine ⟨src, ?_, fun _ h => e.loaded h, ?_, ?_⟩
  · intro q h
    have e' := g.light
    rw [add_zero] at e'
    refine (e.evolves h).trans ?_
    rw [MovingDomain.swirlDrive, e' h]
    rfl
  · -- Charge it exactly.
    let χ := ramp nodeV
    have b := l.charge_deriv χ Annex.fore.shutter.active
    have eqn : (fun z => (P z).next) =ᶠ[𝓝 0] (fun z => SupplementaryPaths.charge front (Y z) χ) := by
      filter_upwards [nh] with z hz
      exact SupplementaryPaths.charge_congr fun t ht h =>
        (run z hz).aura_eqOn Subset.rfl Annex.fore.open_time.isOpen (eq z)
          (Annex.fore.shutter.active t ht h)
    have e' : (fun t y => χ t • MovingDomain.glow foyer.S (Y 0) (tangent Y) (t, y)) =
        a⁻¹ • expose .leray foyer.S here M χ := by
      funext t y
      have eqn : Repinning.beam .leray foyer.S here M t y =
          a • MovingDomain.glow foyer.S (Y 0) (tangent Y) (t, y) := by
        change MovingDomain.emitOp NearlyInternal.cLeray foyer.S here M (t, y) = _
        have h : MovingDomain.glow foyer.S (Y 0) (a • tangent Y) (t, y) = _ :=
          l.delta.glow_smul (fun _ => a) (t, y)
        rw [← g.glow, ← h, root]
      change _ = a⁻¹ • (χ t • Repinning.beam .leray foyer.S here M t y)
      rw [eqn, smul_comm a⁻¹, inv_smul_smul₀ coeff]
    rw [tan.unique (b.congr eqn), e',
      emit_smul (src.visible (Annex.fore.move 0) Annex.fore.inlage χ), smul_inv_smul₀ coeff]
  · -- Price from the regular disc.
    intro q h w hw
    apply Annex.keeps 0 src.reg src.inside q.1 h.1 w hw _
      (mul_nonneg (Real.exp_pos _).le pos.le) _ q.2 h.2
    intro x hx
    apply LineExtensionBound.add_same
    · apply (((LineExtensionBound.const _ a).smul (fare plot h.1 hx hw)).cross
        ((Annex.rough 0).curl (q.1, x) ⟨h.1, hx⟩ w hw)).mono
      rw [mul_one, fee, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by tfast) pos.le
    · have hp : Fare (fun _ => vertical p x) (codaCost * C) := by
        apply (LineExtensionBound.const _ _).mono
        rw [vertical, norm_smul, norm_asymptoticUnitVec, mul_one]
        exact (stamp.jet x).norm
      apply (((Annex.rough 0).inv (q.1, x) ⟨h.1, hx⟩ w hw).transpose.mulVec hp).mono
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by tfast) pos.le

end Audition

/-!
## Pairing the responses

Each period has its own momentum generating a velocity with the
right forcing. In front this is the sum of a tangent of unforced
solutions and an independently propagated solution with force. In
back the two components don't work separately; the missing vorticity
feedback of the second one figures in the equation for the first one.

Both components of momentum agree at the seam. We add up charges
using linearity in momentum.
-/

section
variable [Scale]
variable {Y f g h : Vec} {q : ST}

lemma drive_add (e : f q = g q + h q) :
    MovingDomain.swirlDrive Y f q = MovingDomain.swirlDrive Y g q +
      MovingDomain.swirlDrive Y h q := by
  simp only [MovingDomain.swirlDrive_eq, e, Matrix.mulVec_add]
  abel

end

section

wvariable Walkway
variable {x : Pack}

lemma pin_table (p : Pin RP.D x) : Pin table.dial x :=
  fun _ h => p (Walkway.dial.pin h)

variable [VJet.ColFunctions]

lemma silent (p : Pin RP.D x) (q : ST) (ht : q.1 ∈ table.U) (e : q.1 ≤ table.pier) :
    greedy here x q = 0 := by
  have y := Walkway.climate.timing
  have k : q.1 ∈ table.dial.pin := ⟨le_trans (by norm_num) (y.lateStart _ ht), e⟩
  have lt : q.1 < 1 := lt_of_le_of_lt (e.trans (y.pier_act.le.trans y.endAct)) (by norm_num)
  rw [greedy, (pin_table p).incident_eq_zero k lt]
  rfl

lemma silent_front (p : Pin RP.D x) : EqOn (greedy here x) 0 foyer.S :=
  fun q h => silent p q (Walkway.cover.symm ▸ Or.inl h.1) (Walkway.by_pier h.1)

end

namespace Console

wvariable Annex Walkway Itinerary Express GridOK
  HarmonicTransfer.FarApart Clearances Sales Bonded Persistent Coda
variable [NearlyInternal.ColKernelTheory] [HarmFrame] [VJet.ColFunctions]

lemma duet {C : ℝ} {S b} (c : 0 < C) (low : C ≤ (rate 815)⁻¹)
    (h : Report S C) (cash : Cash RP.D b C) :
    ∃ p x n m, Duet (S 0) b C p x n m := by
  -- Particular momentum and suffix response.
  obtain ⟨n, m, u, s⟩ := Persistent.persists c h
  have lt := le_mul_of_one_le_left c.le (show (1 : ℝ) ≤ residueCost by tfast)
  have total := (cash.add s.cash Annex.fore.dial).mono (max_le lt le_rfl)
  obtain ⟨x, p, η, e⟩ := Coda.solve c low total s.fresh s.cost

  obtain ⟨z, P, k, err, hz, plot, start, pi, seam, tan, cash, q⟩ := e.replay
  have a := Audition.stars c hz e.launch e.core plot start pi tan
  let ξ := z • deltaY P

  let N := rub here ξ (vertical p)
  let M := rub here η (vertical p)
  have cost : codaCost * C ≤ finalCost * C := mul_le_mul_of_nonneg_right (by tfast) c.le
  have tariff : residueCost * C ≤ finalCost * C := mul_le_mul_of_nonneg_right (by tfast) c.le

  -- Through the suffix.
  have src : Source annex.S annex.K M :=
    rub_source (Annex.rear.move 0) (Annex.rear.vortex 0) e.reg e.launch.reg
      (e.core.trans spark_inner)
  have rearEq : EqOn (velocity annex x (m + M)) (stir here η) annex.S := by
    intro q hq
    rw [velocity, e.eqn hq, s.rear.light_add src (Annex.rear.move 0) Annex.rear.inlage]
    simp only [M, Pi.add_apply, s.light hq]
    abel
  have late : Acts annex (S 0) x (m + M) := by
    refine ⟨s.rear.add src, ?_⟩
    have g := (Bonded.tail 0).congr (Clearances.late 0 nodeV) (eqOn_refl _ _) (eqOn_refl _ _)
    intro q hq
    have o := (Annex.rear.move 0).nhds hq
    have h : MovingDomain.haul here M q = MovingDomain.swirlDrive here (stir here η) q :=
      Dynamics.haul_rub g e.reg (vertical_regular e.launch.reg) hq
    rw [MovingDomain.haul_add _ (s.rear.reg.regAt o) (src.reg.regAt o),
      s.stopped hq, h, Pi.add_apply, MovingDomain.swirlDrive, ← rearEq hq]
    rfl

  -- Through the foyer.
  let L := light foyer.S here
  have foreEq : EqOn (velocity foyer x (n + N)) (L n + L N) foyer.S := by
    intro q hq
    rw [velocity, Pi.add_apply, silent_front e.pin hq, Pi.zero_apply, add_zero]
    exact congrFun (s.fore.light_add a.src (Annex.fore.move 0) Annex.fore.inlage) _
  have early : Acts foyer (S 0) x (n + N) := by
    refine ⟨s.fore.add a.src, ?_⟩
    intro q hq
    have o := (Annex.fore.move 0).nhds hq
    rw [MovingDomain.haul_add _ (s.fore.reg.regAt o) (a.src.reg.regAt o),
      s.law hq, a.evolves hq, Pi.add_apply, add_assoc, Pi.add_apply,
      drive_add (g := L n) (h := L N) (foreEq hq)]

  refine ⟨p, x, n + N, m + M, {
    ship := s.ship
    seed := e.launch.mono cost
    core := e.core
    fee := e.fee.mono cost cost cost
    pin := e.pin
    pinned := e.pinned
    early := early
    late := late
    seam := ?_
    loaded := ?_
    timely := ?_
    price := (e.price.mono cost).congr rearEq
    redeem := ?_
  }⟩
  · -- Join.
    intro y hy
    have h : η (t1.launch, y) = ξ (t1.launch, y) := seam y hy
    dsimp only [N, M]
    rw [Pi.add_apply, Pi.add_apply, s.same y hy, rub, rub, MovingDomain.swirlDrive, ← h]
    rfl
  · intro y hy
    rw [MovingDomain.oneForm, Pi.add_apply, s.zero y hy, zero_add]
    exact a.loaded y hy
  · intro q hq w hw
    have ok := Annex.fore.record.ledger
    apply (((s.timely q hq w hw).mono tariff).add_same (a.price q hq w hw)).congr
    intro z hz
    exact foreEq (ok.time_mem hq (ok.clock.same_slit (ok.time hq) hw hz))
  · -- Trace the bill.
    have small : ‖z‖ < 1 := by
      rw [hz]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left low (Real.exp_pos _).le) (by tfast)
    have nz : z ≠ 0 := norm_pos_iff.mp (hz ▸ mul_pos (Real.exp_pos _) c)
    have launch := pi z small
    rw [div_self nz, one_smul] at launch
    refine ⟨P z, plot.valid small, launch, err, cash, ?_⟩
    have nf : frontCharge (n + N) = frontCharge n + frontCharge N :=
      s.fore.charge_add a.src (Annex.fore.move 0) Annex.fore.inlage _
    have nr : rearCharge (m + M) = rearCharge m + rearCharge M :=
      s.rear.charge_add src (Annex.rear.move 0) Annex.rear.inlage _
    have nk : frontCharge N = z • k := a.charge.symm
    rw [nf, nr, nk, q, start]
    abel

end Console

/-!
## Splicing the duet

The momentum joins by uniqueness, yielding a pose on the K table.
Its receipt realizes the stress, including nonstation corrections to
bills. To get the lighting and horizontal price, use renewal (velocity
version) while through the pier. On the suffix, K never uses a taller
clearance than print.
-/

namespace Union

wvariable Walkway

variable {t : 𝓡}

lemma left (h : t ∈ foyer.time) : MovingDomain.fibre table.D t ⊆ MovingDomain.fibre foyer.S t :=
  fun _ hx => ⟨h, (Walkway.foyer_eq h).le hx⟩

lemma right (h : t ∈ annex.time) : MovingDomain.fibre table.D t ⊆ MovingDomain.fibre annex.S t :=
  fun _ hx => ⟨h, Walkway.in_yard hx⟩

lemma cover : table.D ⊆ foyer.S ∪ annex.S :=
  fun _ h => (Walkway.cover.le (Walkway.climate.time h)).imp
    (fun t => left t h) (fun t => right t h)

def lamp := beam Lens.leray

def pose (p : AsymptoticVector3 → 𝓡) (x : Pack) (N : Vec) : Pose :=
  (light table.D here N + greedy here x, p, 0, x)

def Match (r : Room) (g N : Vec) : Prop :=
  ∀ {t}, t ∈ r.time → lamp table.D here N t = lamp r.S here g t

omit [Material.Farm] [LaunchLabels.Address] [Walkway] in
lemma Match.at_point {r g N} (m : Match r g N) {p x} {q : ST} (h : q.1 ∈ r.time) :
    (pose p x N).v q = velocity r x g q := by
  change lamp table.D here N q.1 (here q) + _ = _
  rw [m h]
  rfl

lemma incident {x} : table.incident x = greedy here x :=
  Walkway.y ▸ (show table.incident x = greedy table.Y x from rfl)

wvariable Annex Persistent ReferenceMotion.Plate Base VorticityPreparation.LaunchDepth.Cabinet
variable [NearlyInternal.ColKernelTheory]

variable {S : Stress} {b : Bill} {C : ℝ} {p : AsymptoticVector3 → 𝓡} {x : Pack} {n m : Vec}

variable (a : Duet S b C p x n m)

include a

omit [Walkway] in
lemma agree : EqOn n m elbow := by
  let I := foyer.time ∩ annex.time
  have rectangle : elbow = I ×ˢ front := ext fun _ =>
    ⟨fun e => ⟨⟨e.1.1, e.2.1⟩, e.1.2⟩, fun e => ⟨⟨e.1.1, e.2⟩, e.1.2, e.2.1⟩⟩
  have joint : MovingDomain.Inlage I elbow (I ×ˢ inner) :=
    rectangle.symm ▸ Inlage.prod (Annex.fore.open_time.inter Annex.rear.open_time)
      Annex.fore.open_W Annex.fore.inset

  have glide : MovingDomain.Move elbow here :=
    (Annex.fore.move 0).mono joint.op inter_subset_left

  have on_elbow {n} {r : Room} {q : ST}
      (step : Acts r S x n) (moved : MovingDomain.Move r.S here)
      (sub : elbow ⊆ r.S) (core : r.core = inner) (hq : q ∈ elbow) :
      velocity r x n q = light elbow here n q + greedy here x q := by
    rw [light_trim moved glide hq (fun _ h => sub h) ?_ (eqOn_refl _ _) (eqOn_refl _ _)]
    · rfl
    · exact fun _ h hn => joint.sub ⟨⟨hq.1.1, hq.2.1⟩, core ▸ (step.src.inside h hn).2⟩
  have N : Source elbow (I ×ˢ inner) n :=
    ⟨a.early.src.reg.mono inter_subset_left,
      fun _ h hn => ⟨joint.time h, (a.early.src.inside h.1 hn).2⟩⟩
  have M : Source elbow (I ×ˢ inner) m :=
    ⟨a.late.src.reg.mono inter_subset_right,
      fun _ h hn => ⟨joint.time h, (a.late.src.inside h.2 hn).2⟩⟩
  suffices h : EqOn (n - m) 0 elbow from fun _ hq => sub_eq_zero.mp (h hq)
  apply Persistent.quits
  · exact ⟨(N.sub M).reg, fun _ h hn => ⟨h.1.1, ((N.sub M).inside h hn).2⟩⟩
  · intro q hq
    rw [MovingDomain.haul_sub _ (N.reg.regAt (glide.nhds hq)) (M.reg.regAt (glide.nhds hq)),
      a.early.evolves hq.1, a.late.evolves hq.2, Pi.add_apply, Pi.add_apply,
      add_sub_add_left_eq_sub, sub_eq_iff_eq_add]
    apply drive_add
    rw [N.light_sub M glide joint, Pi.sub_apply,
      on_elbow a.early (Annex.fore.move 0) inter_subset_left rfl hq,
      on_elbow a.late (Annex.rear.move 0) inter_subset_right rfl hq]
    abel
  · exact fun y hy => sub_eq_zero.mpr (a.seam y hy)

/-! ### Glue sources -/

wvariable HarmonicTransfer.FarApart

structure Glued (p : AsymptoticVector3 → 𝓡) (S : Stress) (x : Pack) (n m N : Vec) : Prop where
  fore : Match foyer n N
  aft : Match annex m N
  gen : Generates table.D table.K table.Y (pose p x N).v (table.incident x) (force S) N
  valid : table.Valid (pose p x N)

lemma glue [HarmCol] : ∃ N, Glued p S x n m N := by
  classical
  let N := foyer.S.piecewise n m
  have eq_left : EqOn N n foyer.S := fun _ h => ite_eq_left h
  have eq_right : EqOn N m annex.S := by
    intro q h
    by_cases l : q ∈ foyer.S
    · exact (eq_left l).trans (agree a ⟨l, h⟩)
    · exact ite_eq_right l

  have source : Source table.D table.K N := {
    reg := ((a.early.src.reg.congr eq_left).union (a.late.src.reg.congr eq_right)
      Annex.fore.inlage.op Annex.rear.inlage.op).mono cover
    inside := by
      intro q h hn
      apply Walkway.on_stage_core (Walkway.climate.time h)
      rcases cover h with l | r
      · exact (a.early.src.inside l (eq_left l ▸ hn)).2
      · exact (a.late.src.inside r (eq_right r ▸ hn)).2
  }
  let X := pose p x N
  have move : MovingDomain.Move table.D here := Walkway.y ▸ Walkway.climate.ribbon.move
  have local_law {r : Room} {g} (step : Acts r S x g) (moved : MovingDomain.Move r.S here)
      (eq : EqOn N g r.S) (core : r.core = inner) (time : r.time ⊆ table.U)
      (into : ∀ {t}, t ∈ r.time → MovingDomain.fibre table.D t ⊆ MovingDomain.fibre r.S t) :
      Match r g N ∧ EqOn (MovingDomain.haul here N)
        (force S + MovingDomain.swirlDrive here X.v) r.S := by
    have s : Match r g N :=
      fun h => leray_trim moved move (into h)
        (fun _ hq hn => Walkway.on_stage (time h)
          (Annex.fore.inset.sub (core.le (step.src.inside hq hn).2)))
        (eqOn_refl _ _) (fun _ hq => eq (into h hq))
    refine ⟨s, ?_⟩
    intro q hq
    rw [MovingDomain.haul, MovingDomain.dot_congr
      (eq.eventuallyEq_of_mem (moved.nhds hq)), eq hq, ← MovingDomain.haul,
      step.evolves hq, Pi.add_apply, MovingDomain.swirlDrive, ← s.at_point (p := p) hq.1]
    rfl

  obtain ⟨fore, f⟩ := local_law a.early (Annex.fore.move 0) eq_left rfl
    (fun _ h => Walkway.cover.ge (.inl h)) left
  obtain ⟨aft, g⟩ := local_law a.late (Annex.rear.move 0) eq_right rfl
    (fun _ h => Walkway.cover.ge (.inr h)) right
  have gen : Generates table.D table.K table.Y X.v (table.incident x) (force S) N := by
    rw [incident, Walkway.y]
    refine Dynamics.generate move Walkway.climate.layout.inlage Walkway.climate.layout.complement
      source.reg source.inside ((f.union g).mono cover)
      (fun _ _ => rfl) ?_
    exact (a.fee.fair Annex.fore.dial).allowed move.toTravel region_open
      (fun q h =>
        have safe : Safe q.1 (here q) :=
          (cover h).elim (Annex.fore.safe 0 q) (Annex.rear.safe 0 q)
        safe.in_region (Walkway.climate.timing.hours (Walkway.climate.time h)))
  exact ⟨N, fore, aft, gen, {
    current := gen.delta.toCurrent
    pin := pin_table a.pin
    start := by
      rw [Walkway.launch]
      apply (gen.start _).congr (eqOn_refl _ _) (eqOn_refl _ _)
      intro y hy
      have l := left Walkway.start hy
      rw [Walkway.y, MovingDomain.freeze, MovingDomain.oneForm, eq_left l]
      exact (a.loaded y l.2).symm
  }⟩

variable [HarmFrame]

omit [Persistent] [HarmonicTransfer.FarApart] in
lemma receipt {N} (g : Glued p S x n m N)
    {k} (h : request x = k + frontCharge n + rearCharge m) :
    table.ρ (pose p x N) = table.read 0 0 (x.r, k) + table.stress S := by
  let X := pose p x N
  have charges : emit (table.selfField X) = frontCharge n + rearCharge m := by
    rw [frontCharge, rearCharge,
      ← emit_add (a.early.src.visible (Annex.fore.move 0) Annex.fore.inlage _)
        (a.late.src.visible (Annex.rear.move 0) Annex.rear.inlage _)]
    apply emit_congr
    intro t ht y _
    have e : table.fade t = ramp nodeV t + Signal.shutter t :=
      by rw [Walkway.fade]; exact (sub_add_cancel _ _).symm
    rw [ProbeBudget.selfField, show X.α = 0 from rfl, zero_smul, sub_zero, g.gen.glow,
      Walkway.y, e, add_smul, Pi.add_apply, Pi.add_apply]
    change ramp nodeV t • lamp table.D here N t y +
        Signal.shutter t • lamp table.D here N t y =
      ramp nodeV t • lamp foyer.S here n t y +
        Signal.shutter t • lamp annex.S here m t y
    congr 1
    · by_cases h : ramp nodeV t = 0
      · rw [h, zero_smul, zero_smul]
      · have l := Annex.fore.shutter.active t ht h
        rw [g.fore l]
    · by_cases h : Signal.shutter t = 0
      · rw [h, zero_smul, zero_smul]
      · have r := Annex.rear.shutter.active t ht h
        rw [g.aft r]
  refine Prod.ext ?_ (Prod.ext (zero_add _).symm ?_)
  · change table.D.indicator _ =
      table.D.indicator (MovingDomain.curlY table.Y 0) + table.D.indicator
        (MovingDomain.curlY table.Y (-MovingDomain.sdivY table.Y S))
    rw [show MovingDomain.curlY table.Y 0 = 0 from funext fun _ => MovingDomain.curlY_const 0,
      show table.D.indicator (0 : Vec) = 0 from indicator_zero _ _, zero_add]
    apply indicator_congr
    rw [show -MovingDomain.sdivY table.Y S = force S by rw [Walkway.y]]
    exact fun q h => g.gen.delta.eqn q h
  · change ((x.r, request x - emit (table.selfField X)) : Pack) = (x.r, k) + 0
    rw [add_zero, charges, h, add_assoc, add_sub_cancel_right]

/-! ### Price and color -/

wvariable Driver
variable [VJet.ColFunctions]

lemma carried [HarmCol] : ∃ X, Carried S b C X := by
  obtain ⟨N, g⟩ := glue a
  let X := pose p x N
  have paper : (print tower).OK := Annex.rear.record.lines
  let ℓ := table.tier.H
  have line : waxX ≤ ℓ := by
    dsimp only [ℓ]
    rw [Walkway.tier]
    change waxX ≤ carat 0.979
    tfast
  have hz {t} (ht : t ∈ table.U) : ℓ ≤ table.z t :=
    table.tier.H_payZ.trans (Walkway.climate.layout.z_lb _ ht)
  have slit_page {t} (h : t ∈ annex.time) : (table.L.slice t).Sub ((print tower).slice t) := by
    refine ⟨right h, ?_⟩
    intro _ _ v hv
    change ‖cap ℓ (table.z t) v‖ < 1 at hv
    have high := hz (Walkway.cover.ge (.inr h))
    rw [Walkway.rate h] at hv high
    exact lt_of_le_of_lt
      (cap_mono_both (Real.exp_pos _) (line.trans high) high line le_rfl v) hv
  have ticket : {v | ‖cap ℓ (table.z table.pier) v‖ ≤ 1} ⊆ waxDirs := by
    have u := Walkway.climate.timing.pier_mem
    have vert : waxZ ≤ table.tier.payZ := by
      rw [Walkway.tier]
      change waxZ ≤ rate 802
      tfast
    intro v hv
    obtain ⟨h, g⟩ := (cap_le table.tier.H_pos (hz u)).mp hv
    exact ⟨(norm_hor_le _).trans (h.trans (inv_anti₀ (Real.exp_pos _) line)),
      g.trans (inv_anti₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))
        (vert.trans (Walkway.climate.layout.z_lb _ u)))⟩
  have seed : table.Seed (vertical p) := {
    filed := ((lineExtensionBound_space a.seed.reg (fun y => (a.seed.jet y).mono_set ticket)).smul
      (LineExtensionBound.const _ _)).filed
    support := by
      intro y hy
      refine Walkway.on_stage_core Walkway.climate.timing.start (spark_inner (a.core ?_))
      exact fun e => hy (by rw [vertical, e, zero_smul])
  }
  have tracks {t} (h : t ≤ table.pier) :
      table.Tracks X.v (table.incident x) (force S) (vertical p) (table.through t) := {
    current := g.valid.current
    start := g.valid.start
    zero := by
      rw [incident]
      exact fun _ hq => silent a.pin _ (Walkway.climate.time hq.1)
        (le_trans hq.2.1.2 (max_le Walkway.climate.timing.pier h))
    evolution _ hq := g.gen.delta.eqn _ hq.1
  }
  have renew : table.Renewable := Walkway.climate.renewable Walkway.tier

  have spatial {t} (h : t ∈ table.U) : MovingDomain.HasLineExtensionBound
    (table.L.slice t) (MovingDomain.freeze X.v t) := by
    rcases Walkway.cover.le h with l | r
    · obtain ⟨u, w⟩ := renew.renew seed a.ship
      exact (w.projected.slice Walkway.climate.ok h).congr fun _ hy =>
        renew.velocity seed a.ship w h (Walkway.taper l) (tracks (Walkway.by_pier l))
          ⟨hy, right_mem_uIcc, mem_univ _⟩
    · exact ((a.price.slice paper r).restrict (slit_page r)).filed.congr fun _ _ =>
        Match.at_point g.aft r

  have timely : MovingDomain.Timely table.L X.v (finalCost * C) := by
    intro q h w hw
    have j := Walkway.dial.width Annex.fore.dial _ hw
    rcases cover h with l | r
    · apply (a.timely q l w j).congr
      intro z hz
      have ok := Annex.fore.record.ledger.clock
      exact Match.at_point g.fore (ok.mem l.1 (ok.same_slit l.1 j hz))
    · apply (a.price.timely paper q r w j).congr
      intro z hz
      exact Match.at_point g.aft (paper.clock.mem r.1 (paper.clock.same_slit r.1 j hz))

  exact ⟨X, {
    valid := g.valid
    alpha := rfl
    price := LineExtensionBound.of_slice
      Walkway.climate.ok a.price.nonneg g.valid.current.reg.ni
      (fun _ => spatial) timely
    starry := renew.light_up seed a.ship (tracks le_rfl)
    launch := a.seed
    core := a.core
    fee := a.fee
    pinned := a.pinned
    replay := by
      obtain ⟨u, v, l, e, c, k⟩ := a.redeem
      exact ⟨u, v, l, e, c, receipt a g k⟩
  }⟩

end Union

public theorem carrier [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmCol] :
    WStep (Walkway Annex Persistent HarmonicTransfer.FarApart Driver Coda Itinerary Express GridOK
      Clearances Sales Bonded) (: Carrier) := by
  filter_upwards
  intros
  constructor
  intro _ _ _ p s r c
  obtain ⟨_, _, _, _, a⟩ := Console.duet p s r c
  exact Union.carried a

end PressureFeedback.VorticityClearance.Splice

end

end OAI.MathematicalPhysics.NavierStokes
