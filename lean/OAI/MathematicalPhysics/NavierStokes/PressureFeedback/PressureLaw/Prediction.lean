module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Stage.Sensor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Beams

/-! # Unmarked synchrony

Exact implementation identity for predicted deliveries, and
algebraic preparation for removing the marks. The synchrony goes
through because the unmarked kernel determines the total unmarked
delivery from linear readouts.

* `plug`: an external signal kernel determines the emitted signal
  contribution.
* `sync`: an actor-sensor kernel determines the emitted readout.
  Proof by dualizing the emitted stress; now coefficients can be
  moved to the sensor side since all readout operations act linearly
  on each sensor history. Ducts handle family sums.
* `Campaign.sync_unmarked`: the unmarked sum is determined (recall
  exact cancellation of low readouts after summing).
* `Campaign.sync_delivery`: also after actor reduction. This matches
  Panel deliveries.
* `Campaign.replay`: The reduced state responded to actual marked stress
  (through reduction).
  Anticipating that actual stress is close to unmarked + ripple
  on predicted velocity (`nominal`), we correct by the ripple-driven
  contribution (the potentially large oscillation). This makes a Panel
  candidate. Subtracting the candidate and actual updates now
  shows exactly what must be priced to get a small candidate
  residue.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Stage

open Analysis.AsymptoticField Set Relay Filter Topology
open scoped Interval FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open Matrix

section
variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ]

lemma superpose {a b : ι → 𝓡} {A : ι → AsymptoticMatrix3}
    (h : Varies a) (g : Varies b) (ha : Varies A) :
    total (fun i => (a i + b i) • A i) =
      total (fun i => a i • A i) + total (fun i => b i • A i) := by
  simp only [add_smul]
  exact total_add (h.smul ha) (g.smul ha)

lemma plug {A : ι → AsymptoticMatrix3} {p : ι → σ → 𝓡} {q : σ → 𝓡}
    (ha : Varies A) (hp : Varies (Function.uncurry p)) (hq : Varies q) :
    total (fun i => (total fun k => p i k * q k) • A i) =
      total fun k => q k • total fun i => p i k • A i := by
  have h := (hp.mul (hq.pull Change.id.snd)).smul (ha.pull Change.id.fst)
  calc
    _ = total (fun i => total fun k => (p i k * q k) • A i) :=
        congrArg _ (funext fun i => (total_smul_const
          ((hp.pull ((Change.const i).prod Change.id)).mul hq) _).symm)
    _ = _ := (total_comm h).trans <| congrArg _ <| funext fun k => by
      have h' : Varies (fun i => p i k • A i) :=
        (hp.pull (Change.id.prod (Change.const k))).smul ha
      rw [← total_smul h']
      exact congrArg _ <| funext fun i => by
        rw [smul_smul, mul_comm]
        rfl

variable {b : Board} {g : Vie} {s t : 𝓡} {x : AsymptoticVector3} {z : VF}

/-- Read a raw sensor by z after reduction. -/
def scan (g : Vie) (s t : 𝓡) (z : VF) (W : Sq) :=
  g.listen s t (g.L.red t W) z

/-- Keep the whole primitive to use Duct linearity on the endpoint `scan`. -/
def dial (g : Vie) (s t : 𝓡) (z : VF) (W : Sq) :=
  integrate s (g.watch (g.L.red t W) z)

variable (hb : b.OK) (hg : g.OK b) (hs : s ∈ b.U) (ht : t ∈ b.U)
  (hz : RegularOn z b.dom)
include hb hg hs ht hz

lemma dial_duct : Duct b (dial g s t z) :=
  (natural_integrate hb hs).duct.comp
    ((hg.duct_watch_left hb hz).comp (Performs.red.natural hb ht hg.regL).duct)

variable {W : ι → Sq} {A : ι → AsymptoticMatrix3}

lemma scan_store (hw : Store b.dom W) :
    Store b.Ω (fun i => scan g s t z (W i)) :=
  ((dial_duct hb hg hs ht hz).store hw).atTime (.const t) (fun _ => ht)

lemma scan_dual (hx : x ∈ b.Ω) (ha : Varies A)
    (hw : Store b.dom W) (Z : AsymptoticMatrix3) :
    contract (total fun i => scan g s t z (W i) x • A i) Z =
      scan g s t z (fun p => total fun i => contract (A i) Z • W i p) x := by
  have hm := ha.comp (contraction_ni Z) (fun _ => trivial)
  have d := dial_duct hb hg hs ht hz
  have hp : (t, x) ∈ b.dom := ⟨ht, hx⟩
  rw [dual_sum (((scan_store hb hg hs ht hz hw).varies hx).smul ha)]
  refine Eq.trans ?_ (d.total (hm.store.smul hw) hp).symm
  refine congrArg _ (funext fun i => ?_)
  rw [smul_contract, mul_comm]
  exact (d.smul (hw.slice i) (contract (A i) Z) hp).symm

omit hz in
lemma scan_eq {P Q : Sq} (hx : x ∈ b.Ω)
    (he : ∀ u ∈ [[s, t]], P (u, x) = Q (u, x)) :
    scan g s t z P x = scan g s t z Q x := by
  unfold scan Vie.listen interval
  refine intervalIntegral_congr fun u hu => ?_
  have hm := hb.interval.uIcc_subset hs ht hu
  have e : g.L.red t P (u, x) = g.L.red t Q (u, x) :=
    (Performs.red.natural hb ht hg.regL).eq hm hx (fun _ hv =>
      he _ (ordConnected_uIcc.uIcc_subset right_mem_uIcc hu hv))
  unfold Vie.watch Shot.watch slice
  rw [e]

lemma sync {P : κ → Sq} {B : κ → AsymptoticMatrix3} (hx : x ∈ b.Ω)
    (ha : Varies A) (hw : Store b.dom W) (hb' : Varies B) (hp : Store b.dom P)
    (he : ∀ u ∈ [[s, t]], ∀ Z, (total fun i => contract (A i) Z • W i (u, x)) =
      total fun j => contract (B j) Z • P j (u, x)) :
    total (fun i => scan g s t z (W i) x • A i) =
      total (fun j => scan g s t z (P j) x • B j) := by
  refine contract_ext fun Z => ?_
  rw [scan_dual hb hg hs ht hz hx ha hw, scan_dual hb hg hs ht hz hx hb' hp]
  exact scan_eq hb hg hs ht hx (fun _ hu => he _ hu Z)

end

variable [Params]

namespace Campaign
variable [Campaign]

/-! ## Trial predictions and the unmarked kernel -/

/-- Extended, unreduced, without the station mask. `speaker` adds the station mask. -/
def panelActor (j : κ) := r.v.g.L.extend start (P.dir r j) (P.actor j)

variable {z v : VF}

lemma red : Natural d.v.b start (r.v.g.L.red start) :=
  Performs.red.natural bd opens g.regL

lemma bay : Natural d.v.b start (r.v.g.L.bay start) :=
  Performs.bay.natural bd opens g.regL

lemma st_sensor : Store d.v.b.dom F.sensor :=
  host.film.sensor.store.mono whole.stage

lemma st_actor : Store d.v.b.dom F.actor :=
  host.film.actor.store.mono whole.stage

lemma st_low [Projection] : Store d.Ω lowRead :=
  scan_store ok.board ok.vie (ok.span lowL) (ok.span lowR)
    lowZ_reg host.film.sensor.store

lemma st_dayRead (hz : RegularOn z d.v.b.dom) : Store d.Ω (dayRead z) :=
  scan_store bd g opens closes hz st_sensor

lemma st_proposed [Projection] (hv : RegularOn v d.v.b.dom) : Store d.Ω (proposed v) :=
  ((st_dayRead (bay.reg hv)).add st_low).add store_input

lemma st_mask : Store d.Ω (fun j => r.mask (P.station j)) :=
  host.panel.station_var.store (f := fun i _ => r.mask i)
    (fun i => .const (whole.clear.mask i).bill.reg)

lemma st_external : Store d.Ω (P.external c) :=
  (host.panel.bill_pin.store.mul (contest.ok.varies.store.pull Change.id.snd)).total
    bd.openΩ.isOpen

variable [HarmonicTransfer.FarApart]

lemma st_scene :
    Store d.v.b.dom (fun j => planeScene (r.v.g.L, P.dir r j)) :=
  host.panel.station_var.store (f := fun i _ => planeScene (r.v.g.L, r.v.dir i))
    (fun i => .const (whole.clear.scene i).reg)

lemma st_panelActor : Store d.v.b.dom panelActor :=
  Performs.extend.store
    (z := fun j => (r.v.g.L, P.dir r j)) bd opens st_scene host.panel.actor.bill.store

lemma st_mic : Store d.v.b.dom (P.microphone r) :=
  Performs.extend.store
    (z := fun j => (r.v.g.L, P.dir r j)) bd closes st_scene host.panel.sensor.bill.store

lemma st_spkr : Store d.v.b.dom (P.speaker r) := st_mask.static.smul st_panelActor

lemma st_panel (hz : RegularOn z d.v.b.dom) :
    Store d.Ω (fun j => r.v.g.listen start finish (P.hear r j) z) :=
  scan_store bd g opens closes hz st_mic

lemma st_value (hz : RegularOn z d.v.b.dom) :
    Store d.Ω (P.value r c z) :=
  (st_panel hz).add st_external

def panelStress (z : VF) (p : Event) :=
  total fun j => P.value r c z j p.2 • P.speaker r j p

lemma panelStress_red (hz : RegularOn z d.v.b.dom) :
    EqOn (P.delivery r c z) (r.v.g.L.red start (panelStress z)) d.v.b.dom := by
  intro p hp
  have hs := (st_value hz).static.smul st_spkr
  refine Eq.trans ?_ (red.total hs hp).symm
  unfold Panel.delivery
  refine congrArg _ <| funext fun j => ?_
  rw [red.scale (st_spkr.slice j) (P.value r c z j) hp]
  dsimp only
  rw [show (P.speaker r j) = (fun q => r.mask (P.station j) q.2 • panelActor j q) from rfl,
    red.scale (st_panelActor.slice j) (r.mask (P.station j)) hp]
  dsimp only
  rw [smul_smul, mul_comm]
  rfl

lemma delivery_reg (hz : RegularOn z d.v.b.dom) : RegularOn (P.delivery r c z) d.v.b.dom :=
  (red.reg (((st_value hz).static.smul st_spkr).reg_total bd.isOpen)).congr
    (panelStress_red hz)

variable {p : Event}

lemma sync_signal (hp : p ∈ daySlab d) :
    total (fun i => F.input c.signal i p.2 • F.actor i p) =
    total (fun j => P.external c j p.2 • P.speaker r j p) := by
  have q := contest.ok.varies
  refine Eq.trans (plug (p := fun i a => F.pin i a p.2)
    (st_actor.varies (day hp)) (host.film.pin.store.varies hp.2) q)
    (Eq.trans ?_ (plug (p := fun j a => P.pin j a p.2)
      (st_spkr.varies (day hp)) (host.panel.bill_pin.store.varies hp.2) q).symm)
  exact congrArg _ <| funext fun a => congrArg _ (host.sync.signal _ hp.2 _ hp.1 a)

lemma sync_kernel (hz : RegularOn z d.v.b.dom) (hp : p ∈ daySlab d) :
    total (fun i => dayRead z i p.2 • F.actor i p) =
    total (fun j => r.v.g.listen start finish (P.hear r j) z p.2 • P.speaker r j p) :=
  sync bd g opens closes hz hp.2 (st_actor.varies (day hp)) st_sensor
    (st_spkr.varies (day hp)) st_mic
    (fun u hu => host.sync.kernel _ hp.2 _ hp.1 u
      (ordConnected_Icc.uIcc_subset start_span finish_span hu))

/-- Single unmarked, unreduced branch for trial velocity v. -/
def branch (v : VF) (i : ι) (p : Event) :=
  proposed v i p.2 • F.actor i p

def unmarked (v : VF) (p : Event) :=
  total fun i => branch v i p

variable [Projection] [NearlyInternal.ColKernelTheory]

lemma sync_unmarked (hv : RegularOn v d.v.b.dom) :
    EqOn (unmarked v) (panelStress (r.v.g.L.bay start v)) (daySlab d) := by
  intro p hp
  have ha := st_actor.varies (day hp)
  have hz := bay.reg hv
  have h := (st_dayRead hz).varies hp.2
  have g := st_low.varies hp.2
  unfold unmarked branch proposed panelStress Panel.value
  simp only [Pi.add_apply]
  rw [superpose (h.add g) (store_input.varies hp.2) ha, superpose h g ha,
    superpose ((st_panel hz).varies hp.2) (st_external.varies hp.2)
      (st_spkr.varies (day hp)),
    kill hp.2 hp.1, add_zero, sync_signal hp, sync_kernel hz hp]

/-- Unmarked synchrony. Sync does not have to match the *marked* kernels.
Sensor timeline on the day, offset on low. -/
lemma sync_delivery (hv : RegularOn v d.v.b.dom) :
    EqOn (P.delivery r c (r.v.g.L.bay start v))
      (r.v.g.L.red start (unmarked v)) (daySlab d) :=
  fun _ hp => (panelStress_red (bay.reg hv) (day hp)).trans
    (red.eq (day hp).1 hp.2 (fun _ hu => (sync_unmarked hv).symm
      ⟨ordConnected_Icc.uIcc_subset start_span hp.1 hu, hp.2⟩))

end Campaign

/-! ## Two runs of the reduced momentum update -/

/-- Kick **through** (vacuum) reduction. Takes ordinary stress as input. -/
def through (g : Vie) (S : Sq) :=
  g.kick (g.L.red start S)

namespace Campaign
variable [Campaign]

/-- Single-branch momentum contribution (before the minus sign). -/
def branchKick (v : VF) (i : ι) := through r.v.g (branch v i)

def modulator (i : ι) := F.mark i - 1

/-- The oscillatory part of a marked delivery. -/
def ripple (v : VF) (p : Event) :=
  total fun i => modulator i p.2 • branch v i p

/-- Oscillatory part of the update (before the minus sign). -/
def osc (v : VF) := through r.v.g (ripple v)

/-- Candidate after taking out the oscillation. -/
def candidate := reduced + osc nominal

/-- Alternative (post-switch) velocity: computed from the candidate state. -/
def alt := r.v.g.vo d.Ω team.Q candidate

/-- Defect from replacing the delivery and subtracting out
oscillation. Note two different trial velocities. -/
def defect := S - ripple nominal - unmarked alt

def delivery := P.delivery r c (r.v.g.L.bay start alt)

def residue := r.v.g.residue d.Ω start team.Q candidate delivery

lemma pass : Natural d.v.b start (r.v.g.L.passive start) :=
  Performs.passive.natural bd opens g.regL

lemma through_flow : Duct d.v.b (through r.v.g) :=
  pass.duct.comp ((g.duct_divT bd).comp red.duct)

lemma swirl_flow : Duct d.v.b r.v.g.swirl :=
  pass.duct.comp (natural_matrix bd opens g.regB).duct

lemma st_modulator : Store d.Ω modulator :=
  host.film.mark.store.sub (.const (.const 1))

lemma support_branch (v i) : d.v.b.Holds (d.v.W ∩ d.v.active) (branch v i) :=
  Board.Holds.smul (b := d.v.b)
    (f := F.actor i) (fun t ht => host.film.holds i t (whole.collar ht))
    (fun p => proposed v i p.2)

lemma support_branchKick (v i) : d.v.b.Holds (d.v.W ∩ d.v.active) (branchKick v i) :=
  through_flow.holds (closed.inter whole.closed) (support_branch v i)

lemma support_osc (v) : d.v.b.Holds d.v.W (osc v) :=
  through_flow.holds closed <| Board.Holds.total fun i =>
    ((support_branch v i).mono inter_subset_left).smul (fun p => modulator i p.2)

lemma support_candidate : d.v.b.Holds d.v.W candidate :=
  support_reduced.add (support_osc _)

lemma payload {m : VF} (h : RegularOn m d.v.b.dom) (hs : d.v.b.Holds d.v.W m) :
    d.v.b.Payload m :=
  ⟨h, _, ok.venue.outer, ok.venue.workspace, hs⟩

lemma reduced_payload : d.v.b.Payload reduced :=
  payload mixed_reduced.reg support_reduced

variable {p : Event}

/-- The exact update. -/
lemma update (hp : p ∈ daySlab d) :
    reduced p = C p + (r.v.g.swirl sight p - through r.v.g S p) :=
  (runs hp).trans <| congrArg (_ + ·) <|
    g.force_split bd opens mixed_sight.reg (red.reg reg_S) (day hp)

variable [Projection] {v : VF}

lemma st_branch (hv : RegularOn v d.v.b.dom) :
    Store d.v.b.dom (branch v) := (st_proposed hv).static.smul st_actor

lemma st_branchKick (hv : RegularOn v d.v.b.dom) :
    Store d.v.b.dom (branchKick v) := through_flow.store (st_branch hv)

lemma unmarked_reg (hv : RegularOn v d.v.b.dom) :
    RegularOn (unmarked v) d.v.b.dom := (st_branch hv).reg_total bd.isOpen

lemma ripple_reg (hv : RegularOn v d.v.b.dom) :
    RegularOn (ripple v) d.v.b.dom :=
  (st_modulator.static.smul (st_branch hv)).reg_total bd.isOpen

lemma osc_payload (hv : RegularOn v d.v.b.dom) :
    d.v.b.Payload (osc v) :=
  payload (through_flow.reg (ripple_reg hv)) (support_osc v)

lemma nominal_reg : RegularOn nominal d.v.b.dom :=
  contest.incident.reg.add ((g.tr_vie bd).reg reduced_payload)

lemma candidate_payload : d.v.b.Payload candidate :=
  payload (mixed_reduced.reg.add (osc_payload nominal_reg).reg) support_candidate

lemma alt_reg : RegularOn alt d.v.b.dom :=
  contest.incident.reg.add ((g.tr_vie bd).reg candidate_payload)

/-- The velocity switch: change in reduced `vo` induced by candidate correction. -/
lemma switch :
    EqOn (alt - nominal) (r.v.g.tr d.Ω (osc nominal)) d.v.b.dom := by
  intro p hp
  change r.v.g.vo d.Ω team.Q candidate p - r.v.g.vo d.Ω team.Q reduced p = _
  rw [Vie.vo, Vie.vo, candidate, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub,
    (g.tr_vie bd).add reduced_payload (osc_payload nominal_reg) hp, Pi.add_apply, add_sub_cancel_left]

variable [HarmonicTransfer.FarApart]

lemma del_reg : RegularOn delivery d.v.b.dom :=
  delivery_reg (bay.reg alt_reg)

lemma force_reg : RegularOn (r.v.g.force alt delivery) d.v.b.dom :=
  (Vie.OK.reg_eddy g alt_reg).sub ((g.duct_divT bd).reg del_reg)

lemma residue_reg : RegularOn residue d.v.b.dom :=
  candidate_payload.reg.sub (pass.reg force_reg)

variable [NearlyInternal.ColKernelTheory]

lemma run_alt (hp : p ∈ daySlab d) :
    r.v.g.L.passive start (r.v.g.force alt delivery) p =
      r.v.g.swirl alt p - through r.v.g (unmarked alt) p := by
  refine Eq.trans (pass.eq (day hp).1 hp.2 (fun s hs => ?_)) <|
    g.force_split bd opens alt_reg (red.reg (unmarked_reg alt_reg)) (day hp)
  have ht := ordConnected_Icc.uIcc_subset start_span hp.1 hs
  have he : EqOn (slice delivery s)
      (slice (r.v.g.L.red start (unmarked alt)) s) d.Ω :=
    fun _ hx => sync_delivery alt_reg ⟨ht, hx⟩
  exact congrArg (_ - ·)
    (((g.shot (ok.venue.span ht)).hose_divT bd.openΩ).congr he hp.2)

/-- The **candidate residual**. Subtracting the candidate update
from the actual one, the direct ripple contribution cancels; it remains
to arrange near-invisibility in the velocity switch producing the
new candidate delivery in place of the old one. -/
lemma replay (hp : p ∈ daySlab d) :
    residue p = C p + r.v.g.swirl (sight - alt) p - through r.v.g defect p := by
  have hd := day hp
  change reduced p + through r.v.g (ripple nominal) p
    - r.v.g.L.passive start (r.v.g.force alt delivery) p = _
  rw [update hp, run_alt hp, defect,
    swirl_flow.sub mixed_sight.reg alt_reg hd,
    through_flow.sub (f := S - ripple nominal)
      (reg_S.sub (ripple_reg nominal_reg)) (unmarked_reg alt_reg) hd,
    Pi.sub_apply, Pi.sub_apply, through_flow.sub reg_S (ripple_reg nominal_reg) hd,
    Pi.sub_apply]
  abel

end Campaign

end PressureFeedback.PressureLaw.Stage

end

end OAI.MathematicalPhysics.NavierStokes
