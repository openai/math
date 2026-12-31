module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.EvalPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReader
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReadAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality

/-!
# The reading patch

Basic toolkit for the ports. See `EvalPack`.

* `Base`: the lab `patch` (actual sensor/actuator supports) sits
  safely in the exterior via the base chart. Channels read only
  what's on this patch and vanish off it.
* Smooth linear operations: constraint, `carry` stack of fields
  under pullback. Feedback/packing formulas reduce to these.
* `Sample`: reading at a single setting, with target already weighted.
  Symmetries (angle rotation, time translation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open StableAttractors.Extensions

open scoped Accelerate FastAdditive

open Aug

open ER Veil
open Source (Config Slots)

open Set _root_.Filter Topology

variable {c : Config}

namespace Booth
open scoped ER.PolyRel.Tactic

variable {j : Job c} {v : j.Venue}

/-- The standing background hypotheses. -/
abbrev Base (j : Job c) := Ground j

variable {x : Pt}

namespace Base
variable [c.Ready] (hj : Base j)
include hj

private lemma host : j.base.Host := hj.deck.host

lemma valid : j.base.Valid := hj.host.stage
lemma settings : j.base.Settings := hj.host.settings
lemma solves : j.base.Solves := hj.host.solves

lemma slots : COn ⊤ j.base.slots univ := hj.deck.slots

lemma charts : j.base.Charts ⊤ := hj.deck.play_charts

omit [c.Ready] in
lemma small : j.base.D ⊆ Cyl.tube 0.4 :=
  fun _ hx => hj.deck.sound.bounded hx.1

omit [c.Ready] in
lemma dense : j.arena ⊆ closure (interior j.arena) := j.arena_dense hj.deck

lemma lab : COn ⊤ j.base.g (j.base.phi '' j.arena) :=
  fun _ hx => interior_subset (hj.deck.lab hx)

lemma lab_temporal (hx : x ∈ j.base.domain) : Temporal (j.base.tensor x) :=
  hj.solves.sol.ok.temporal x (Play.Charts.lab _ |>.mpr ⟨hx, trivial⟩)

lemma pull : COn ⊤ j.base.pull j.arena := hj.deck.pull_smooth

lemma temporal (hx : x ∈ j.base.D) : Temporal (j.G x) := hj.deck.temporal hx

lemma ice_periodic : Cyl.Periodic j.base.ice.data j.base.L := hj.deck.ice_periodic

omit [c.Ready] in
lemma tube (hx : x ∈ j.base.D) : x ∈ Cyl.tube 0.8 :=
  le_trans (hj.small hx) (show (0.4 : ℝ) ≤ 0.8 by norm_num)

omit [c.Ready] in
lemma big (hx : x ∈ j.base.D) : x ∈ Cyl.tube 1 :=
  le_trans (hj.small hx) (show (0.4 : ℝ) ≤ 1 by norm_num)

lemma domain_small (hx : x ∈ j.base.domain) : x ∈ Cyl.tube 1 :=
  hj.charts.domain_subset hj.valid hx

lemma ice (hx : x ∈ j.arena) : j.base.ice.F j.base.pull x = 0 :=
  hj.deck.wave hx.1

end Base

/-! ### The lab patch -/

/-- Sensor and actuator patch in one period (no scale channels). -/
def pad (j : Job c) := j.base.par.patch

/-- Sensor and actuator patch, i.e. `repeatSet j.base.L (pad j)`. -/
def patch (j : Job c) : Set Pt :=
  {y | ∃ n, ∃ x ∈ pad j, y = j.echo n x}

lemma echo_patch (n : ℤ) (hx : x ∈ patch j) : j.echo n x ∈ patch j := by
  obtain ⟨m, y, hy, rfl⟩ := hx
  exact ⟨n + m, y, hy, (j.echo_add ..).symm⟩

namespace Base
variable [c.Ready] (hj : Base j)
include hj

lemma pad_compact : IsCompact (pad j) := hj.settings.patch_compact

lemma inside : pad j ⊆ j.base.inside := hj.settings.patch_subset

lemma window (hx : x ∈ pad j) : x 0 ∈ Ioo 0 (0 + j.base.L) := Play.inside_time (hj.inside hx)

lemma seamed : ∃ d > 0, j.base.par.Seamed ⊤ (pad j) d 0 j.base.L :=
  hj.settings.seamed_patch hj.valid

omit [c.Ready] in
lemma inArena_iff :
    x ∈ interior j.arena ↔ x ∈ interior j.base.D ∧ X.tail x ≠ Cyl.focus := by
  rw [Job.arena, interior_inter, j.D.isOpen_punct.interior_eq, ← hj.deck.sound.center]
  rfl

private lemma psi_inside (hx : x ∈ j.base.inside) : j.base.psi x ∈ interior j.arena :=
  hj.inArena_iff.mpr (hj.charts.inside_iff.mp hx).2

lemma pad_arena (hx : x ∈ pad j) : j.base.psi x ∈ interior j.arena :=
  hj.psi_inside (hj.inside hx)

private lemma psi_transfer {U : Set Pt} (hper : ∀ n y, j.echo n y ∈ U ↔ y ∈ U)
    {S : Set Pt} (h : ∀ y ∈ S, j.base.psi y ∈ interior U) (hx : x ∈ repeatSet j.base.L S) :
    j.base.psi x ∈ interior U := by
  obtain ⟨n, y, hy, rfl⟩ := hx
  rw [hj.charts.psi_shift]
  have ho : IsOpenMap (j.echo n) := isOpenMap_add_right _
  exact ho.mapsTo_interior (fun _ => (hper n _).mpr) (h y hy)

lemma psi_all (hx : x ∈ repeatSet j.base.L j.base.inside) : j.base.psi x ∈ interior j.arena :=
  hj.psi_transfer (fun n _ => j.echo_arena hj.deck n) (fun _ => hj.psi_inside) hx

lemma psi_arena (hx : x ∈ patch j) : j.base.psi x ∈ interior j.arena :=
  hj.psi_transfer (fun n _ => j.echo_arena hj.deck n) (fun _ => hj.pad_arena) hx

lemma psi_exterior (hv : v.Sound) (hx : x ∈ patch j) : j.base.psi x ∈ interior v.exterior := by
  refine hj.psi_transfer (fun n _ => v.echo_exterior hj.deck n) (fun y hy => ?_) hx
  change j.base.psi _ ∈ interior (_ ∩ _ᶜ)
  rw [interior_inter, interior_compl]
  refine ⟨hj.pad_arena hy, fun hc => ?_⟩
  have hv' : j.base.psi y ∈ v.cores := interior_subset
    (hv.boxes_cores hj.deck (by linarith only [hv.half_pos]) hc)
  obtain ⟨_, _, h⟩ := hv.channels
  exact h.patch_subset hy ⟨_, hv', hj.charts.phi_psi y⟩

lemma patch_lab (hx : x ∈ patch j) : x ∈ j.base.phi '' j.arena :=
  ⟨_, interior_subset (hj.psi_arena hx), hj.charts.phi_psi x⟩

lemma patch_domain (hx : x ∈ patch j) : x ∈ j.base.domain :=
  ⟨_, (interior_subset (hj.psi_arena hx)).1, hj.charts.phi_psi x⟩

lemma patch_small (hx : x ∈ patch j) : x ∈ Cyl.tube 0.4 :=
  (hj.charts.psi_tube (by norm_num)).mp (hj.small (interior_subset (hj.psi_arena hx)).1)

end Base

/-! ### Readings -/

section
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Properties of an individual reading operator (possibly many channels). -/
structure Reads (j : Job c) (L : (Pt → ι → ℝ) → Pt → F) : Prop extends
    ExactFIR j.base.L (patch j) L, ReadParam j.base.L (patch j) L where
  reader (K : Scale) : Reader K j.base.L (patch j) L
  off (u) {x} : x ∉ patch j → L u x = 0

private lemma rep_reads {d : ℝ} {cs : List (Channel ι F)}
    (h : RepeatOn ⊤ (pad j) d 0 j.base.L cs)
    (hd : 0 < d) (hc : ∀ c ∈ cs, tsupport c.act ⊆ pad j)
    (hp : IsCompact (pad j)) :
    Reads j (responseRep 0 j.base.L cs) where
  toExactFIR := h.exactFIR hd.le (fun _ h => h)
  toReadParam := h.readParam hd.le (fun _ h => h)
  reader K := h.reader K hd (fun _ h => h) (fun c he =>
    hp.of_isClosed_subset (isClosed_tsupport _) (hc c he))
  off u x hx := by
    refine (response_zero_near _ fun c he he' => hx ?_).eq_of_nhds
    let n : ℤ := ⌊(x 0 - 0) / j.base.L⌋
    refine ⟨n, _, hc c he he', ?_⟩
    change x = _ + _ + _
    rw [tick_neg]
    exact (neg_add_cancel_right ..).symm

end

namespace Base
variable [c.Ready] (hj : Base j)
include hj

lemma ia : Reads j j.base.law.ia := by
  obtain ⟨_, hd, h⟩ := hj.seamed
  refine rep_reads h.aux hd ?_ hj.pad_compact
  rw [Settings.auxCh_def, hj.settings.noScale, List.map_nil, List.append_nil]
  intro c hmem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  exact (Settings.gaugeAct_ts _).trans (h.channels.gauge c hc).actSupp

lemma ic : Reads j j.base.law.ic := by
  obtain ⟨_, hd, h⟩ := hj.seamed
  exact rep_reads h.constraint hd (fun c hc => (h.channels.constraint c hc).actSupp)
    hj.pad_compact

lemma cap : Reads j j.base.law.cap := by
  obtain ⟨_, hd, h⟩ := hj.seamed
  exact rep_reads h.cap hd (fun c hc => (h.channels.cap c hc).actSupp) hj.pad_compact

end Base

/-! ### Smooth linear operations

For both the constraint and pullback formulas, we need smooth
families of linear maps (for estimates and formal calculations).
To get this it suffices to see separate linearity in the slot
and regularity in the parameter. This is easy using the Einstein
automation for polynomial functions: view a matrix (metric or
Jacobian) and its inverse as independent polynomial inputs. -/

private structure Family (B E F : Type)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  val : B → E → F
  linear b : IsLinearMap ℝ (val b)
  regular v b : CAt ⊤ (fun a => val a v) b

section
variable {B E F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

private def Family.clm (f : Family B E F) (b : B) :=
  ((f.linear b).mk' _).toContinuousLinearMap

private lemma Family.cat (f : Family B E F) (b : B) : CAt ⊤ f.clm b :=
  (contDiff_clm_apply_iff (f := f.clm) |>.mpr fun v =>
    contDiff_iff_contDiffAt.mpr (f.regular v)).contDiffAt

end

/-! #### Constraint -/

abbrev T2 := Ten ℝ
abbrev CP := Four T2 × Aux ℝ

private def conBoth : Family (T2 × T2) CP Pt where
  val b v := Raw.C b.1 b.2 v.1 v.2
  linear _ := by polylinear
  regular _ _ := by polysmooth

/-- Pointwise constraint at a metric, linear in derivative and auxiliary inputs. -/
@[no_expose] def conL (g : T2) : CP →L[ℝ] Pt := conBoth.clm (g, invTen g)

lemma conL_cat {g : T2} (hg : Mat.det (unpack g) ≠ 0) : CAt ⊤ conL g :=
  (conBoth.cat _).comp _ (contDiffAt_id.prodMk (invTen_cAt hg))

lemma con_cat {g : T2} (hg : Mat.det (unpack g) ≠ 0) (v : CP) :
    CAt ⊤ (fun z => conL z.1 z.2) (g, v) :=
  ((conL_cat hg).comp (g, v) contDiffAt_fst).clm_apply contDiffAt_snd

/-! #### Pullback -/

abbrev Hess := Four (Four Pt)
abbrev Lab := Aux ℝ × ℝ × T2
abbrev Stack := T2 × Lab

@[no_expose] def carryTensor (A : Mat 4) : T2 →L[ℝ] T2 :=
  (pullSym A).toContinuousLinearMap

lemma carryTensor_eq (φ : VecF) (f : TenF) (x : Pt) :
    pullTen φ f x = carryTensor (jac φ x) (f (φ x)) := pullTen_eq ..

lemma carryTensor_cat (A : Mat 4) : CAt ⊤ carryTensor A :=
  smooth_pullSym.contDiffAt

lemma carryTensor_inv {A : Mat 4} (hA : A.det ≠ 0) (v : T2) :
    carryTensor A.inv (carryTensor A v) = v := pullSym_inv hA v

private def mix (A I : Mat 4) (H : Hess) (u : Aux ℝ) (l : Fin 4) : T2 :=
  ∑ i, I l i • (carryTensor A (Raw.conn u i) + pack (fun a b => H a b i))

private def carryAux (A I : Mat 4) (H : Hess) (u : Aux ℝ) : Aux ℝ :=
  Raw.aux (A.tp.mv (Raw.z u)) (mix A I H u) (I.mv (Raw.T u)) (A.tp.mv (Raw.b u))

private lemma carryAux_linear (B : Mat 4 × Mat 4) :
    IsLinearMap ℝ (fun v : Hess × Stack => carryAux B.1 B.2 v.1 v.2.2.1) := by
  unfold carryAux mix Mat.mv
  polylinear
  exact ⟨fun x y => map_add _ (Raw.conn x.2.2.1 _) (Raw.conn y.2.2.1 _),
    fun r x => map_smul _ r (Raw.conn x.2.2.1 _)⟩

private def carrier : Family (Mat 4 × Mat 4) (Hess × Stack) Stack where
  val B v := (carryTensor B.1 v.2.1, carryAux B.1 B.2 v.1 v.2.2.1, v.2.2.2.1,
              carryTensor B.1 v.2.2.2.2)
  linear B := ⟨
    fun x y => Prod.ext (map_add _ _ _) (Prod.ext ((carryAux_linear B).map_add x y)
      (Prod.ext rfl (map_add _ _ _))),
    fun r x => Prod.ext (map_smul _ _ _) (Prod.ext ((carryAux_linear B).map_smul r x)
      (Prod.ext rfl (map_smul _ _ _)))⟩
  regular v b := by
    have ht := (carryTensor_cat b.1).comp b contDiffAt_fst
    refine (ht.clm_apply contDiffAt_const).prodMk
      (ContDiffAt.prodMk ?_ (contDiffAt_const.prodMk (ht.clm_apply contDiffAt_const)))
    change CAt ⊤ (fun B => carryAux B.1 B.2 v.1 v.2.2.1) b
    unfold carryAux mix Mat.mv Mat.tp
    polysmooth
    exact ht.clm_apply contDiffAt_const

/-- Pointwise map on the bulk fields under chart pullback, including the
inhomogeneous connection term. Input includes the chart Hessian. -/
@[no_expose] def carry (A : Mat 4) : Hess × Stack →L[ℝ] Stack :=
  carrier.clm (A, A.inv)

lemma carry_cat {A : Mat 4} (ha : A.det ≠ 0) : CAt ⊤ carry A :=
  (carrier.cat _).comp _ (contDiffAt_id.prodMk (CAt.matInv contDiffAt_id ha))

/-! ### Packing the ports using carry -/

def lab (f : Frozen) (x : Pt) : Lab := (f.a x, f.lam x, f.f x)

def mixTarget (u : Lab) (r : Stack) : Stack := (r.1, u - r.2)

def aligned (φ : VecF) (w : Pt → Stack) (x : Pt) : Stack :=
  carry (jac φ x) (hes4 φ x, w (φ x))

lemma aligned_eq (φ : VecF) (g : TenF) (f : Frozen) (x : Pt) :
    aligned φ (fun y => (g y, lab f y)) x = (pullTen φ g x, lab (pullFrozen φ f) x) := by
  unfold aligned lab pullFrozen
  dsimp only
  rw [carryTensor_eq, carryTensor_eq]
  unfold pullAux
  rw [show pullConn φ _ x = _ from funext (pullConn_eq φ _ x)]
  rfl

def encode : Stack × Four (Aux ℝ) →L[ℝ] Ports ℝ := by
  refine LinearMap.toContinuousLinearMap {
    toFun := fun ((v, u, c, f), ρ) => Ports.mk (Data.mk u ρ c f) v
    map_add' := ?_
    map_smul' := ?_
  }
  all_goals
    intro _ _
    funext i
    cases i with
    | drive => rfl
    | setting i => cases i <;> rfl

def transmit (w : Pt → Stack) (x : Pt) :=
  encode (w x, grad4 (fun y => (w y).2.1) x)

/-- Transform the fields and include the auxiliary gradient slot. -/
def send (φ : VecF) (u : Pt → Lab) (r : Pt → Stack) :=
  transmit (aligned φ (fun y => mixTarget (u y) (r y)))

lemma pack_eq (r : Target) (d : ℝ) (φ : VecF) (f : Frozen) :
    r.pack d φ f = send φ (lab f) (d • r.fields) := by
  change _ = transmit (aligned φ (fun y => ((d • r.acc) y, lab (r.bias d f) y)))
  rw [funext (aligned_eq φ _ _), pullTen_smul]
  rfl

lemma send_zero (φ : VecF) (f : Frozen) :
    send φ (lab f) 0 = fun x => Ports.mk ((pullFrozen φ f).data x) 0 := by
  have h : (fun y => mixTarget (lab f y) 0) = (fun y => ((0 : TenF) y, lab f y)) :=
    funext fun _ => Prod.ext rfl (sub_zero _)
  change transmit (aligned _ (fun y => mixTarget _ 0)) = _
  rw [h, funext (aligned_eq φ _ _), pullTen_zero]
  rfl

lemma send_congr (φ : VecF) {u v : Pt → Lab} {r s : Pt → Stack}
    (hu : u ∘ φ =ᶠ[𝓝 x] v ∘ φ) (hr : r ∘ φ =ᶠ[𝓝 x] s ∘ φ) :
    send φ u r x = send φ v s x := by
  have h : aligned φ (fun y => mixTarget (u y) (r y)) =ᶠ[𝓝 x]
      aligned φ (fun y => mixTarget (v y) (s y)) :=
    hu.mp (hr.mono fun _ hr hu => congrArg (fun w => carry _ (_, w))
      (congrArg₂ mixTarget hu hr))
  unfold send transmit
  refine congrArg _ (Prod.ext h.eq_of_nhds (funext fun i => ?_))
  exact pd_congr _ (h.mono fun _ => congrArg (fun p : Stack => p.2.1))

/-! ### The feedback formula -/

def fixed (j : Job c) := lab j.base.law.base

def gauge (j : Job c) (g : TenF) (x : Pt) :=
  (fixed j x).1 + j.base.law.ia g x

def feedback (j : Job c) (g : TenF) (s : VecF) (x : Pt) : Lab :=
  (gauge j g x, (fixed j x).2.1, (fixed j x).2.2 + j.base.law.cap g x - j.base.law.ic s x)

lemma law_C (j : Job c) (g : TenF) (x : Pt) :
    j.base.law.C g x = conL (g x) (grad4 g x, gauge j g x) := by rfl

lemma lam_pre (j : Job c) (g : TenF) (x : Pt) :
    (j.base.law.pre g).lam x = (fixed j x).2.1 := by
  change (fixed j x).2.1 * Real.exp (2 * 0) = _
  rw [mul_zero, Real.exp_zero, mul_one]

lemma lab_freeze (j : Job c) (g : TenF) :
    lab (j.base.law.freeze g) = feedback j g (j.base.law.C g) :=
  funext fun _ => Prod.ext rfl (Prod.ext (lam_pre ..) rfl)

lemma lab_monitor (j : Job c) (m : Monitor c) (δ : ℝ) :
    lab (m.frozen j δ) = feedback j m.g (m.signal j δ) :=
  funext fun _ => Prod.ext rfl (Prod.ext (lam_pre ..) rfl)

namespace Base
variable [c.Ready] (hj : Base j)
include hj

lemma feedback_off (g : TenF) (s : VecF) (hx : x ∉ patch j) :
    feedback j g s x = fixed j x := by
  rw [feedback, gauge, hj.ia.off g hx, hj.cap.off g hx, hj.ic.off s hx, add_zero,
    add_zero, sub_zero]

private lemma lam_zero : j.base.law.base.lam = 0 := Settings.lam_zero hj.settings.periodic.Lambda

lemma fixed_periodic : Cyl.Periodic (fixed j) j.base.L :=
  fun x => Prod.ext (congrFun hj.settings.periodic.base_a x) (Prod.ext
    (show j.base.law.base.lam _ = j.base.law.base.lam _ by rw [hj.lam_zero]; rfl)
    (congrFun hj.settings.periodic.f x))

lemma fixed_smooth : COn ⊤ (fixed j) (Cyl.tube 1) :=
  let h := hj.settings.base
  fun x hx => (ER.Ports.base_a h hx).prodMk ((ER.Ports.base_lam h hx).prodMk (h.f x hx))

end Base

/-! ### Causal locality of readings -/

section
open _root_.Function (uncurry)

def GermAt {E : Type} (x : Pt) (f g : ℝ → Pt → E) :=
  uncurry f =ᶠ[𝓝 (0, x)] uncurry g

theorem GermAt.localize {E : Type} {x : Pt} {f g : ℝ → Pt → E}
    (h : GermAt x f g) :
    ∀ᶠ z : ℝ × Pt in 𝓝 (0, x), f z.1 =ᶠ[𝓝 z.2] g z.1 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with z he
  exact (continuousAt_const.prodMk continuousAt_id).eventually he

variable [c.Ready] {I : Set ℝ}

/-- If metrics agree in a patch (as germs), the same for the readings
at all points. Can restrict in time. -/
lemma Base.echoes (b : Base j) {f g : ℝ → TenF} (hi : IsLowerSet I)
    (h : ∀ x ∈ patch j, x 0 ∈ I → GermAt x f g) {x : Pt} (hx : x 0 ∈ I) :
    GermAt x (fun y => Booth.lab (j.base.law.freeze (f y)))
             (fun y => Booth.lab (j.base.law.freeze (g y))) := by
  have ia (x : Pt) (hx : x 0 ∈ I) := b.ia.germ (x := x)
    (fun u hu => h u hu.1 (hi hu.2.2 hx))
  have C (x : Pt) (hu : x ∈ patch j) (hx : x 0 ∈ I) :
      GermAt x (fun y => j.base.law.C (f y)) (fun y => j.base.law.C (g y)) := by
    filter_upwards [ia x hx, (h x hu hx).localize] with z he hz
    simp only [uncurry, law_C, hz.eq_of_nhds, grad4_congr hz, Booth.gauge, he]
  filter_upwards [ia x hx, b.cap.germ (fun u hu => h u hu.1 (hi hu.2.2 hx)),
    b.ic.germ (fun u hu => C u hu.1 (hi hu.2.2 hx))] with z he hc hi
  simp only [uncurry, lab_freeze, feedback, Booth.gauge, he, hc, hi]

lemma Base.echo_static (b : Base j) {f g : TenF} (hi : IsLowerSet I)
    (h : ∀ x ∈ patch j, x 0 ∈ I → f =ᶠ[𝓝 x] g) {x : Pt} (hx : x 0 ∈ I) :
    Booth.lab (j.base.law.freeze f) =ᶠ[𝓝 x] Booth.lab (j.base.law.freeze g) :=
  (b.echoes (f := fun _ => f) (g := fun _ => g) hi
    (fun _ h1 h2 => continuousAt_snd.eventually (h _ h1 h2)) hx).localize.self_of_nhds

end

/-! ### Two-way chart -/

abbrev SlotPath (c : Config) := ℝ → Slots c

def spatial (b : Bool) (p : Slots c) := if b then p.pose.fwd else p.pose.back

def move (b : Bool) (p : Slots c) (x : Pt) : Pt :=
  X.cons (x 0) (spatial b p (X.tail x))

/-- Time-dependent chart (true is forward: aligned to lab). -/
def path (b : Bool) (z : SlotPath c) (x : Pt) := move b (z (x 0)) x

lemma path_time (b : Bool) (z : SlotPath c) (x : Pt) : path b z x 0 = x 0 := rfl

lemma spatial_cat (b : Bool) {p : Slots c} (hp : p.pose.Valid) (x : X 3) :
    CAt ⊤ (Function.uncurry (spatial b)) (p, x) := by
  let f (z : Source.Pose c) := if b then z.fwd else z.back
  have hf : CAt ⊤ (Function.uncurry f) (p.pose, x) := by
    cases b
    · exact hp.smooth_back x
    · exact hp.smooth_fwd x
  exact hf.comp (f := fun z => (z.1.1.1, z.2)) (p, x)
    (contDiffAt_fst.fst.fst.prodMk contDiffAt_snd)

lemma time_cat (x : Pt) : CAt ⊤ (fun y : Pt => y 0) x :=
  contDiffAt_pi.mp contDiffAt_id 0

lemma move_cat (b : Bool) {p : Slots c} (hp : p.pose.Valid) (x : Pt) :
    CAt ⊤ (Function.uncurry (move b)) (p, x) :=
  ((time_cat _).comp _ contDiffAt_snd).xcons
    ((spatial_cat b hp _).comp (f := fun z => (z.1, X.tail z.2)) (p, x)
      (contDiffAt_fst.prodMk contDiffAt_snd.xtail))

lemma move_echo (b : Bool) (p : Slots c) (x : Pt) (n : ℤ) :
    move b p (j.echo n x) = j.echo n (move b p x) := by
  rw [move, j.echo_time, j.echo_tail, Job.echo, move, ← X.cons_add, add_zero]

lemma move_move (b : Bool) {p : Slots c} (hp : p.pose.Valid) (x : Pt) :
    move (!b) p (move b p x) = x := by
  cases b
  · exact Source.chart_unchart (z := fun _ => p.pose) hp
  · exact Source.unchart_chart (z := fun _ => p.pose) hp

variable {z : SlotPath c}

lemma path_cat (b : Bool) {k : ℕ∞} (hz : CAt k z (x 0)) (hv : (z (x 0)).pose.Valid) :
    CAt k (path b z) x := by
  cases b
  · exact Source.unchart_reg (z := fun t => (z t).pose) hz.fst.fst hv
  · exact Source.chart_reg (z := fun t => (z t).pose) hz.fst.fst hv

lemma path_det (b : Bool) (hz : CAt 1 z (x 0)) (hv : (z (x 0)).pose.Valid) :
    (jac (path b z) x).det ≠ 0 := by
  cases b
  · exact (Source.unchart_det (z := fun t => (z t).pose) hz.fst.fst hv).ne'
  · exact (Source.chart_det (z := fun t => (z t).pose) hz.fst.fst hv).ne'

lemma valid_near {p : Slots c} (hp : p.pose.Valid) :
    ∀ᶠ q : Slots c in 𝓝 p, q.pose.Valid :=
  continuousAt_fst.fst.eventually hp.eventually

lemma pull_cancel (b : Bool) (hz : CAt 1 z (x 0)) (hv : (z (x 0)).pose.Valid) (g : TenF) :
    pullTen (path b z) (pullTen (path (!b) z) g) x = g x := by
  have h1 : DifferentiableAt ℝ (path b z) x := (path_cat b hz hv).diff le_rfl
  have h2 : DifferentiableAt ℝ (path (!b) z) (path b z x) :=
    (path_cat _ (x := path b z x) hz hv).diff le_rfl
  have e : path (!b) z ∘ path b z =ᶠ[𝓝 x] id :=
    ((time_cat x).continuousAt.eventually (hz.continuousAt.eventually
      (valid_near hv))).mono fun _ h => move_move b h _
  rw [← pullTen_comp h2 h1, pullTen_congr (h := g) e rfl, pullTen_id]

lemma Base.cancel [c.Ready] (hj : Base j) :
    pullTen j.base.psi j.base.pull = j.base.g :=
  funext fun _ => pull_cancel false ((hj.slots _ trivial).lower le_top) (hj.charts.pose_valid _) _

/-! ### Gap near the axis -/

lemma tube_germ {a b : ℝ} (hx : x ∈ Cyl.tube a) (h : a < b) :
    ∀ᶠ y in 𝓝 x, y ∈ Cyl.tube b :=
  (Cyl.continuous_rad.continuousAt.eventually
    (gt_mem_nhds (lt_of_le_of_lt hx h))).mono fun _ hy => le_of_lt hy

lemma echo_tube {a : ℝ} (n : ℤ) :
    j.echo n x ∈ Cyl.tube a ↔ x ∈ Cyl.tube a := by
  rw [Cyl.tube_mem, Cyl.rad, j.echo_tail]
  rfl

namespace Base
variable [c.Ready] (hj : Base j)
include hj

private def gap (j : Job c) (x : Pt) := dist x (j.base.ray (x 0))

private lemma gap_cont : Continuous (gap j) :=
  continuous_id.dist ((continuous_iff_continuousAt.mpr fun _ =>
    (hj.charts.ray_reg _).continuousAt).comp (continuous_apply _))

private lemma gap_echo (n : ℤ) : gap j (j.echo n x) = gap j x := by
  have e : j.base.ray (j.echo n x 0) = j.echo n (j.base.ray (x 0)) :=
    hj.charts.ray_shift n _
  rw [gap, e, j.echo_dist, gap]

lemma block (x : Pt) : ∃ n y, y 0 ∈ j.base.block ∧ x = j.echo n y := by
  obtain ⟨n, y, hy, he⟩ := exists_base 0 hj.valid.pos x
  rw [zero_add] at hy
  exact ⟨n, y, Ico_subset_Icc_self hy, he⟩

private lemma gap_tube (a : ℝ) (ha : 0 < a) :
    ∃ d > 0, ∀ x : Pt, ‖j.D.rel x‖ ≤ d →
      x ∈ Cyl.tube 0.8 ∧ gap j (j.base.phi x) < a := by
  let P x := x ∈ Cyl.tube 0.8 ∧ gap j (j.base.phi x) < a
  have h : ∀ᶠ z in 𝓝 Cyl.focus, ∀ t ∈ j.base.block, P (X.cons t z) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (continuousAt_snd.xcons continuousAt_fst).eventually ?_
    refine (tube_germ (hj.small (hj.valid.ray t)) (by norm_num)).and ?_
    refine (hj.gap_cont.comp hj.charts.homeo.continuous).continuousAt.eventually (gt_mem_nhds ?_)
    change dist (j.base.ray t) (j.base.ray t) < _
    rwa [dist_self]
  obtain ⟨d, hd, hd'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨d, hd, fun x hx => ?_⟩
  obtain ⟨n, y, hy, rfl⟩ := hj.block x
  rw [Wedge.Drum.rel, hj.deck.sound.center, j.echo_tail, ← dist_eq_norm] at hx
  have shift : j.base.phi (j.echo n y) = j.echo n (j.base.phi y) := hj.charts.phi_shift n y
  rw [echo_tube, shift, hj.gap_echo]
  exact X.cons_tail y ▸ hd' hx _ hy

/-- Near the axis, chart maps into a prescribed lab tube clear of the patch. -/
lemma central (r : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ x : Pt, ‖j.D.rel x‖ ≤ d →
      x ∈ Cyl.tube 0.8 ∧
      ∀ᶠ y in 𝓝 (j.base.phi x), y ∉ patch j ∧ dist y (j.base.ray (y 0)) ≤ r := by
  obtain ⟨e, he, buf⟩ := hj.settings.buffer hj.charts
  obtain ⟨d, hd, hd'⟩ := hj.gap_tube _ (lt_min he hr)
  refine ⟨d, hd, fun x hx => ⟨(hd' x hx).1, ?_⟩⟩
  filter_upwards [hj.gap_cont.continuousAt.eventually (gt_mem_nhds (hd' x hx).2)] with y hy
  obtain ⟨hy₁, hy₂⟩ := lt_min_iff.mp hy
  refine ⟨?_, hy₂.le⟩
  rintro ⟨m, w, hw, rfl⟩
  rw [hj.gap_echo] at hy₁
  exact hy₁.not_ge ((buf.away hw _).le.trans_eq (dist_comm ..))

end Base

/-! ### Constraint and weighted target at one parameter value -/

/-- Contribution at first derivative order, large-frequency chain rule. -/
def cross (w : Four ℝ) (u : T2) : Four T2 := fun i => w i • u

end Booth

namespace Monitor
open Booth

variable (q : Monitor c) (j : Job c)

def dtheta (θ : ℝ) (x : Pt) : T2 :=
  pd () (fun r => q.u r x) θ

def angular (θ : ℝ) (x : Pt) : Four T2 :=
  cross (grad4 q.angle x) (q.dtheta θ x)

lemma constraint_eq (δ : ℝ) (x : Pt) (θ : ℝ) :
    q.constraint j δ (x, θ) = conL (q.g x + δ • q.u θ x)
      (grad4 q.g x + q.angular θ x + δ • grad4 (q.u θ) x, gauge j q.g x) := by rfl

lemma settings_zero_amp {q : Monitor c} (he : q.amp = 0) (j : Job c) (δ : ℝ) :
    lab (q.frozen j δ) = lab (j.base.law.freeze q.g) := by
  have hu (θ : ℝ) : q.u θ = 0 := by rw [Monitor.u, he]; exact pullTen_zero _
  have hc : q.constraint j δ = q.constraint j 0 := by
    funext p
    rcases p with ⟨x, θ⟩
    simp only [constraint_eq, hu, grad4_zero, Pi.zero_apply, smul_zero]
  have hm : Cyc.mean (0 : Pt × ℝ → Pt) = 0 := funext (Cyc.mean_base 0)
  rw [lab_monitor, Monitor.signal, hc, sub_self, hm, add_zero, lab_freeze]

lemma u_periodic (hp : Cyc.Per q.amp) (θ : ℝ) :
    q.u (θ + 2 * Real.pi) = q.u θ := by
  funext x
  simp only [Monitor.u, carryTensor_eq, hp _ _]

lemma angular_periodic (hp : Cyc.Per q.amp) (θ : ℝ) (x : Pt) :
    q.angular (θ + 2 * Real.pi) x = q.angular θ x := by
  have hu : Function.Periodic (fun t => q.u t x) (2 * Real.pi) :=
    fun t => congrFun (q.u_periodic hp t) x
  exact congrArg (cross _) (hu.pd () θ)

lemma constraint_periodic (hp : Cyc.Per q.amp) (δ : ℝ) :
    Cyc.Per (q.constraint j δ) := by
  intro x θ
  rw [constraint_eq, constraint_eq, angular_periodic q hp, u_periodic q hp]

end Monitor

namespace Booth

/-- One sample; target fields already weighted. -/
structure Sample (c : Config) extends Monitor c where
  target : Pt → Stack

abbrev Plane := ℝ × ℝ

def sample (s : Scroll c) (r : Target) (e : Plane) : Sample c :=
  ⟨s.eval e, (e.1 ^ 4 * e.2) • r.fields⟩

namespace Sample
open Monitor

variable (q : Sample c) (j : Job c)

def output (δ : ℝ) : Pt → Ports ℝ :=
  send q.phi (lab (q.frozen j δ)) q.target

lemma ports_eq (s : Scroll c) (r : Target) (e : Plane) :
    s.ports j r e = (sample s r e).output j (e.1 ^ 4) :=
  pack_eq ..

/-! ### Rotation -/

def rotate (t : ℝ) : Sample c :=
  { q with amp := fun p => q.amp (p.1, p.2 + t) }

private lemma constraint_rotate (t δ : ℝ) (x : Pt) (θ : ℝ) :
    (q.rotate t).constraint j δ (x, θ) = q.constraint j δ (x, θ + t) := by
  have hang : (q.rotate t).angular θ x = q.angular (θ + t) x := by
    exact congrArg (cross _) (congrFun (pd_comp_add_right () (fun t => q.u t x) t) θ)
  rw [constraint_eq, constraint_eq, hang]
  rfl

private lemma signal_rotate (hp : Cyc.Per q.amp) (t δ : ℝ) :
    (q.rotate t).signal j δ = q.signal j δ := by
  unfold Monitor.signal
  refine congrArg (_ + ·) (funext fun x => ?_)
  have h δ := (q.constraint_periodic j hp δ).at_x x
  refine (Cyc.mean_congr ?_).trans (Cyc.mean_shift ?_ t)
  · intro θ
    simp only [Pi.sub_apply, constraint_rotate, add_comm t θ]
  · exact (h δ).sub (h 0)

lemma output_rotate (hp : Cyc.Per q.amp) (t δ : ℝ) :
    (q.rotate t).output j δ = q.output j δ := by
  rw [output, output, lab_monitor, lab_monitor, signal_rotate q j hp]
  rfl

/-! ### Time translation -/

def translate (n : ℤ) : Sample c where
  slots t := q.slots (t + n * j.root.L)
  metric := q.metric ∘ j.echo n
  phase := q.phase ∘ j.echo n
  amp p := q.amp (j.echo n p.1, p.2)
  target := q.target ∘ j.echo n

variable (n : ℤ)

private lemma phi_translate (x : Pt) :
    j.echo n ((q.translate j n).phi x) = q.phi (j.echo n x) :=
  (move_echo (j := j) true (q.slots _) x n).symm

private lemma psi_translate (x : Pt) :
    j.echo n ((q.translate j n).psi x) = q.psi (j.echo n x) :=
  (move_echo (j := j) false (q.slots _) x n).symm

variable {j n}

private lemma pd_echo {φ ψ : VecF} (h : ∀ x, j.echo n (φ x) = ψ (j.echo n x)) (i : Fin 4) :
    pd i φ = pd i ψ ∘ j.echo n := by
  funext x
  have e : pd i φ x = pd i (ψ ∘ j.echo n) x := by
    rw [← show j.echo n ∘ φ = ψ ∘ j.echo n from funext h]
    simp only [pd, Job.echo, Function.comp_def, fderiv_add_const]
  exact e.trans (congrFun (Job.grad4_echo _ _) i)

lemma jac_echo {φ ψ : VecF} (h : ∀ x, j.echo n (φ x) = ψ (j.echo n x)) (x : Pt) :
    jac φ x = jac ψ (j.echo n x) := by
  funext i l
  exact congrFun (congrFun (pd_echo h l) x) i

lemma hes_echo {φ ψ : VecF} (h : ∀ x, j.echo n (φ x) = ψ (j.echo n x)) (x : Pt) :
    hes4 φ x = hes4 ψ (j.echo n x) := by
  funext i l
  rw [hes4, pd_echo h l]
  exact congrFun (Job.grad4_echo _ _) i

lemma pull_echo {φ ψ : VecF} (h : ∀ x, j.echo n (φ x) = ψ (j.echo n x))
    (g : TenF) :
    pullTen φ (g ∘ j.echo n) = pullTen ψ g ∘ j.echo n := by
  funext x
  rw [Function.comp_apply, carryTensor_eq, carryTensor_eq, jac_echo h,
    Function.comp_apply, h]

private lemma g_translate :
    (q.translate j n).g = q.g ∘ j.echo n :=
  pull_echo (q.psi_translate j n) _

private lemma u_translate (θ : ℝ) :
    (q.translate j n).u θ = q.u θ ∘ j.echo n :=
  pull_echo (q.psi_translate j n) (fun x => q.amp (x, θ))

private lemma angular_translate (θ : ℝ) (x : Pt) :
    (q.translate j n).angular θ x = q.angular θ (j.echo n x) := by
  have he : (q.translate j n).angle = q.angle ∘ j.echo n :=
    funext fun _ => congrArg q.phase (q.psi_translate _ _ _)
  simp only [angular, dtheta, he, Job.grad4_echo, q.u_translate, Function.comp_apply]

lemma read_echo {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : (Pt → E) → Pt → F} (h : ExactFIR j.base.L (patch j) L) (u) (x : Pt) :
    L (u ∘ j.echo n) x = L u (j.echo n x) :=
  congrFun (h.echo n u) x

variable [c.Ready] (hj : Base j)
include hj

private lemma fixed_echo (x : Pt) : fixed j (j.echo n x) = fixed j x :=
  hj.fixed_periodic.int_mul n x

private lemma gauge_echo (g : TenF) (x : Pt) :
    gauge j (g ∘ j.echo n) x = gauge j g (j.echo n x) := by
  rw [gauge, gauge, read_echo hj.ia.toExactFIR, fixed_echo hj]

private lemma constraint_translate (δ : ℝ) (x : Pt) (θ : ℝ) :
    (q.translate j n).constraint j δ (x, θ) = q.constraint j δ (j.echo n x, θ) := by
  simp only [constraint_eq, g_translate, u_translate, angular_translate, Job.grad4_echo,
    Function.comp_apply, gauge_echo hj]

private lemma signal_translate (δ : ℝ) :
    (q.translate j n).signal j δ = q.signal j δ ∘ j.echo n := by
  funext x
  simp only [Function.comp_apply, Monitor.signal, Pi.add_apply, law_C, g_translate,
    Cyc.mean, Pi.sub_apply, constraint_translate q hj, Job.grad4_echo, gauge_echo hj]

private lemma settings_translate (δ : ℝ) :
    lab ((q.translate j n).frozen j δ) = lab (q.frozen j δ) ∘ j.echo n := by
  funext x
  rw [Function.comp_apply, lab_monitor, lab_monitor, feedback, feedback, signal_translate q hj,
    g_translate, gauge_echo hj, read_echo hj.cap.toExactFIR, read_echo hj.ic.toExactFIR, fixed_echo hj]

omit [c.Ready] hj in
private lemma send_echo {φ ψ : VecF} (h : ∀ x, j.echo n (φ x) = ψ (j.echo n x))
    (u : Pt → Lab) (r : Pt → Stack) :
    send φ (u ∘ j.echo n) (r ∘ j.echo n) = send ψ u r ∘ j.echo n := by
  let w := aligned ψ (fun y => mixTarget (u y) (r y))
  have e : aligned φ (fun y => mixTarget ((u ∘ j.echo n) y) ((r ∘ j.echo n) y)) =
      w ∘ j.echo n := by
    funext x
    simp only [w, Function.comp_apply, aligned, jac_echo h, hes_echo h, h]
  rw [send, e]
  exact funext fun x => congrArg encode (Prod.ext rfl (Job.grad4_echo (fun y => (w y).2.1) x))

lemma output_translate (δ : ℝ) (x : Pt) :
    (q.translate j n).output j δ x = q.output j δ (j.echo n x) := by
  rw [output, settings_translate q hj]
  exact congrFun (send_echo (q.phi_translate j n) _ q.target) x

end Sample
end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
