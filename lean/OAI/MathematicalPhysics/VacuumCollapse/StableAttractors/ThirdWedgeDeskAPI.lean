module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSafeQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# The local operator under observation

ESlow.4 building block.

Under the `Ready` conditions, the local frozen operator can be estimated
directly through observed jets in aligned variables. This is useful in
particular when one has picked coordinates adapted to a singularity or
characteristic strip; naive passage back to Eulerian coordinates with
field estimates could be far too expensive.

In more detail:

* `inbox`: Eulerian data, including 2-jet of metric, queried at aligned
  points. `package`: adds the inverse-change jet for aligning wave coefficients.
* Any fixed smooth read of these data is under symbol control
  (`Ready.read`), even when higher spatial derivatives are not.
* Comparing two metrics w.r.t. the same Desk (`Ready.diff_read`, `Ready.quad`):
  the difference also needs an observed 2-jet, not a neighborhood bound.
* Linear operators estimated via the aligned-wave identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate
open Filter Topology

section
namespace Watch

variable {P ι E α F β : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {W : Watch P ι} {n : ℕ} {x : ℋ (P → E)}

theorem Stock.pi [Fintype β] {f : ℋ (P → E → β → F)}
    (h : ∀ i, W.Stock n (fun q y => f q y i) x) : W.Stock n f x := by
  have reg : W.Reg n f x := by
    have hh : Ev (∀ i, ∀ᶠ q in 𝓝 W.p, CAt n (fun y => f q y i) (x q)) :=
      eventually_all.mpr fun i => (h i).reg
    exact hh.mono fun e => (eventually_all.mpr e).mono fun _ a => contDiffAt_pi.mpr a
  exact ⟨reg, fun w hw => Clean.pi fun i =>
    ((h i).clean w hw).congr (Ev.mono (reg.lower hw) fun e =>
      e.mono fun _ r => (pds_apply _ r i).symm)⟩

theorem Stock.apply [Fintype β] {f : ℋ (P → E → β → F)}
    (h : W.Stock n f x) (i : β) : W.Stock n (fun q y => f q y i) x :=
  h.clm (.proj i)

end Watch
end

namespace Wedge

namespace Desk
open ER

variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {c : Source.Config} (W : Watch P ι) (n : ℕ) (D : ℋ (P → Desk c))
  (x : ℋ (P → X 4))

/-! ### The alignment chart and its inverse (slot pose) -/

/-- Checks on chart: stock n on pose at corresponding time; validity
in an ordinary compactum; clean spatial position.
We don't require any bound on observation time itself. -/
structure Posed : Prop where
  space : W.Clean (fun q => X.tail (x q))
  pose : W.Stock n (fun q => (D q).pose) (fun q => x q 0)
  safe : ordinary.Safe {z | Source.Pose.Valid z} ((D W.p).pose (x W.p 0))

/-- Ready to read a metric at a spacetime point: chart checks, settings data,
metric through two derivatives, and ordinary compact Temporal margin.
Everything observed on the same plot. -/
structure Ready (g : ℋ (P → TenF)) : Prop extends Posed W 2 D x where
  settings : W.Clean (fun q => (D q).data (x q))
  metric : W.Stock 2 g x
  temporal : ordinary.Safe {v | Temporal (unpack v)} (g W.p (x W.p))

variable {W n D x}
  {g u : ℋ (P → TenF)} {v : ℋ (P → VecF)} {s t : ℋ ℝ}

open Wave Gauge

variable {m : ℕ}

theorem Posed.lower (h : Posed W n D x) (hm : m ≤ n) : Posed W m D x :=
  ⟨h.space, h.pose.lower hm, h.safe⟩

/-- Validity as a germ at observed time. -/
theorem Posed.valid (h : Posed W n D x) :
    Ev (∀ᶠ q in 𝓝 W.p, Source.Pose.Valid ((D q).pose (x q 0))) := by
  evt [h.pose.val.view.uc.continuous, h.safe.mem] with hc hv
  exact hc.eventually (Source.Pose.isOpen_valid.mem_nhds hv)

theorem Posed.cancel (h : Posed W n D x) :
    Ev (∀ᶠ q in 𝓝 W.p, (D q).psi ((D q).phi (x q)) = x q) :=
  h.valid.mono fun v => v.mono fun _ hv => Source.unchart_chart hv

private theorem time_mobile : W.Mobile n (fun _ y => y 0) x :=
  Watch.Mobile.id.clm (.proj 0 : X 4 →L[ℝ] ℝ)

private theorem Posed.direction (h : Posed W n D x)
    (a : Source.Pose c → X 3 → X 3)
    (ha : ∀ z : Source.Pose c, z.Valid → ∀ v, CAt ⊤ (Function.uncurry a) (z, v)) :
    W.Stock n (fun q y => a ((D q).pose (y 0)) (X.tail y)) x := by
  have i := h.pose.comp (x := x) (f := fun _ y => y 0) time_mobile
  have j := ((Watch.Mobile.id (n := n) (x := x)).clm (X.tailL 3)).stock h.space
  exact (i.prodMk j).smooth (Source.Pose.isOpen_valid.prod isOpen_univ)
    (a := Function.uncurry a) (fun _ z => ha _ z.1 _) (h.safe.prod h.space.safe)

private theorem Posed.fwd (h : Posed W n D x) :
    W.Stock n (fun q y => ((D q).pose (y 0)).fwd (X.tail y)) x :=
  h.direction _ fun _ v => v.smooth_fwd

theorem Posed.phi (h : Posed W n D x) : W.Mobile n (fun q => (D q).phi) x :=
  (time_mobile.prodMk h.fwd.mobile).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

theorem Posed.forward (h : Posed W n D x) :
    Posed W n D (fun q => (D q).phi (x q)) :=
  ⟨h.fwd.val, h.pose, h.safe⟩

theorem Posed.psi (h : Posed W n D x) :
    W.Mobile n (fun q => (D q).psi) (fun q => (D q).phi (x q)) := by
  have v := h.forward.direction Source.Pose.back fun _ z => z.smooth_back
  exact (time_mobile.prodMk v.mobile).clm
    (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : ℋ (P → X 4 → F)}

/-- Get Eulerian derivatives on the corresponding plot for free. -/
theorem Posed.stock_psi (h : Posed W n D x) (ha : W.Stock n a x) :
    W.Stock n (fun q => a q ∘ (D q).psi) (fun q => (D q).phi (x q)) :=
  Watch.Stock.comp (ha.congr_x h.cancel) h.psi

theorem Posed.jet_psi (h : Posed W n D x) (ha : W.Jet n a x 1 s) :
    W.Jet n (fun q => a q ∘ (D q).psi) (fun q => (D q).phi (x q)) 1 s :=
  Watch.Jet.comp (ha.congr_x h.cancel) h.psi.step

theorem mobile_jac {a : ℋ (P → X 4 → X 4)}
    (h : W.Mobile (n+1) a x) : W.Stock n (fun q => jac (a q)) x :=
  Watch.Stock.pi fun i => Watch.Stock.pi fun j => (h.pd j).apply i

end

/-- Alignment chart regularity for wave transport. No assumption here
that a trajectory actually solves any alignment equation. -/
structure Aligned (D : Desk c) (x : X 4) : Prop where
  pose : CAt 2 D.pose (x 0)
  valid : (D.pose (x 0)).Valid

namespace Aligned
variable {D : Desk c} {x : X 4} (h : Aligned D x)
include h

theorem phi : CAt 2 D.phi x := Source.chart_reg h.pose h.valid

theorem psi : CAt 2 D.psi (D.phi x) := Source.unchart_reg h.pose h.valid

theorem det : (jac D.phi x).det ≠ 0 :=
  (Source.chart_det (h.pose.lower (by decide)) h.valid).ne'

theorem time : (changeJet D.phi x).time :=
  changeJet_time (h.phi.diff (by decide)) (Eventually.of_forall fun _ => rfl)

theorem cancel : D.psi (D.phi x) = x := Source.unchart_chart h.valid

private theorem reg_psi {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : X 4 → F} (hu : CAt 2 u x) : CAt 2 (u ∘ D.psi) (D.phi x) := by
  rw [← h.cancel] at hu
  exact hu.chain h.psi

theorem germ : D.psi ∘ D.phi =ᶠ[𝓝 x] id :=
  ((continuous_apply 0).continuousAt.eventually
    (h.pose.continuousAt.eventually h.valid.eventually)).mono fun _ v => Source.unchart_chart v

theorem det_prod : (jac D.phi x).det * (jac D.psi (D.phi x)).det = 1 := by
  rw [mul_comm, ← Mat.det_mm,
    ← jac_comp (h.psi.diff (by decide)) (h.phi.diff (by decide)),
    jac_congr h.germ, jac_id, Mat.det_one]

end Aligned

theorem Posed.aligned (h : Posed W 2 D x) :
    Ev (∀ᶠ q in 𝓝 W.p, Aligned (D q) (x q)) :=
  (Ev.and h.pose.reg h.valid).mono fun a =>
    (a.1.and a.2).mono fun _ b => ⟨b.1, b.2⟩

theorem Posed.change (h : Posed W (n+2) D x) :
    W.Stock n (fun q => changeJet (D q).phi) x := by
  have a := mobile_jac h.phi
  exact (a.lower (by omega)).prodMk (Watch.Stock.pi fun i => a.mobile.pd i)

/-- Keep away from degenerate Jacobians by producing inverse as well. -/
theorem Posed.change_safe (h : Posed W 2 D x) :
    ordinary.Safe {z : Change | z.1.det ≠ 0} (changeJet (D W.p).phi (x W.p)) := by
  refine Safe.project h.change.val.safe (mobile_jac h.psi).val.safe
    (R := {z | z.1.1.det * z.2.det = 1}) ?_ ?_ ?_
  · exact isClosed_eq ((Mat.continuous_det.comp continuous_fst.fst).mul
      (Mat.continuous_det.comp continuous_snd)) continuous_const
  · exact h.aligned.mono fun a => a.self_of_nhds.det_prod
  · exact fun _ _ _ _ r => left_ne_zero_of_mul_eq_one r

theorem Posed.invChange (h : Posed W (n+2) D x) :
    W.Stock n (fun q => invChange (D q).phi) x :=
  h.change.smooth
    (isOpen_ne_fun (Mat.continuous_det.comp continuous_fst) continuous_const)
    (fun _ => cAt_change_invert)
    (h.lower (by omega)).change_safe

/-! ### The aligned geometry -/

def gRead (a : Ten ℝ × Change) := Mat.pull (unpack a.1) a.2.1

theorem smooth_g : COn ⊤ gRead Set.univ :=
  fun _ _ => (CAt.unpack contDiffAt_fst).pull (contDiffAt_fst.comp _ contDiffAt_snd)

theorem temporal_g {a : Ten ℝ} {j : Change} (ht : Temporal (unpack a)) (hw : j.time)
    (hd : j.1.det ≠ 0) : Temporal (gRead (a, j)) := by
  have hh := ht.pull hd
  have row : Mat.one 4 0 = dtCov := by
    funext i; simp [Mat.one, dtCov, Pi.single_apply, eq_comm]
  have e : j.1.tp.mv dtCov = dtCov :=
    (funext (j.1.tp.mv_axis_apply 0)).trans (Eq.trans hw row)
  rwa [e] at hh

theorem geom_eq {c : Source.Config} {D : Desk c} (g : TenF) {x : X 4}
    (h : D.psi (D.phi x) = x) :
    D.geom g x = gRead (g x, changeJet D.phi x) := by
  change gRead (g (D.psi (D.phi x)), changeJet D.phi x) = _
  rw [h]

theorem Posed.geom (h : Posed W (n+2) D x) (hg : W.Stock n g x) :
    W.Stock n (fun q => (D q).geom (g q)) x := by
  apply ((hg.prodMk h.change).fixed smooth_g).congr
  exact (h.lower (m := 2) (by omega)).aligned.mono fun e =>
    e.mono fun _ ha => ha.germ.mono fun _ he => geom_eq _ he

theorem Posed.diff_geom (h : Posed W 2 D x)
    (hd : W.View (fun q => g q (x q) - u q (x q)) s) :
    W.View (fun q => (D q).geom (g q) (x q) - (D q).geom (u q) (x q)) s := by
  have hr := (hd.clm unpackCLM).pull h.change.val.view.fst
  simp only [mul_one, one_mul] at hr
  refine hr.congr (h.cancel.mono fun e => e.mono fun q eq => ?_)
  beta_reduce
  rw [geom_eq _ eq, geom_eq _ eq]
  exact (Mat.sub_pull ..).symm

theorem Posed.safe_g (h : Posed W 2 D x)
    {a : ℋ (Ten ℝ)} (ha : ordinary.Safe {t | Temporal (unpack t)} a) :
    ordinary.Safe {m | Temporal m} (gRead (a, changeJet (D W.p).phi (x W.p))) := by
  have ht : IsClosed {j : Change | j.time} := isClosed_eq (by fun_prop) continuous_const
  have hj := h.change_safe.closed ht (h.aligned.mono fun e => e.self_of_nhds.time)
  exact (ha.prod hj).map (fun _ _ => (smooth_g _ trivial).continuousAt.continuousWithinAt)
    (fun _ b => temporal_g b.1 b.2.2 b.2.1)

/-! ### Local input -/

/-- Gather all data for evaluating local reduced operator. -/
def inbox (D : Desk c) (g : TenF) : X 4 → Inp ℝ :=
  D.f.input (g ∘ D.psi) ∘ D.phi

theorem Ready.input (h : Ready W D x g) :
    W.Clean (fun q => (D q).f.input (g q ∘ (D q).psi) ((D q).phi (x q))) := by
  have b := h.toPosed.stock_psi h.metric
  apply Watch.Clean.pi
  intro j
  cases j with
  | g i => exact b.val.apply i
  | p k i => exact (b.clean [k] (by simp)).apply i
  | q k l i => exact (b.clean [k, l] (by simp)).apply i
  | data i => exact h.settings.apply i

def temporalRegion : Set (Inp ℝ) := {j | Temporal (unpack j.g)}

theorem open_temporal : IsOpen {v : Ten ℝ | Temporal (unpack v)} :=
  isOpen_iff_mem_nhds.mpr fun _ => temporal_eventually

private theorem continuous_g : Continuous (fun j : Inp ℝ => j.g) :=
  continuous_pi fun _ => continuous_apply _

theorem open_region : IsOpen temporalRegion :=
  open_temporal.preimage continuous_g

theorem safe_input {a : ℋ (Inp ℝ)} (ha : ordinary.Safe Set.univ a)
    (hb : ordinary.Safe {t | Temporal (unpack t)} a.g) :
    ordinary.Safe temporalRegion a :=
  Safe.preimage ha continuous_g hb

theorem Ready.clean (h : Ready W D x g) :
    W.Clean (fun q => (D q).inbox (g q) (x q)) :=
  h.input

theorem Ready.safe_inbox (h : Ready W D x g) :
    ordinary.Safe temporalRegion ((D W.p).inbox (g W.p) (x W.p)) :=
  safe_input h.clean.safe (h.temporal.congr
    (h.toPosed.cancel.mono fun a => congrArg (g W.p) a.self_of_nhds.symm))

private theorem smooth_F : COn ⊤ Inp.localF temporalRegion :=
  fun _ z => Inp.localF_cAt (Inp.good_of_temporal z)

theorem Ready.F (h : Ready W D x g) :
    W.Clean (fun q => (D q).F (g q) (x q)) :=
  h.clean.smooth (a := Inp.localF) (fun _ z => (smooth_F _ z).lower le_top) h.safe_inbox

abbrev Package := Inp ℝ × Change

def dock : Set Package := temporalRegion ×ˢ Set.univ

/-- Additionally include inverse-change jet (for coefficients in aligned chart). -/
def package (D : Desk c) (g : TenF) (y : X 4) : Package :=
  (D.inbox g y, invChange D.phi y)

theorem open_dock : IsOpen dock := open_region.prod isOpen_univ

theorem Ready.package_clean (h : Ready W D x g) :
    W.Clean (fun q => (D q).package (g q) (x q)) :=
  h.clean.prodMk h.toPosed.invChange.val

theorem Ready.package_safe (h : Ready W D x g) :
    ordinary.Safe dock ((D W.p).package (g W.p) (x W.p)) :=
  h.safe_inbox.prod h.toPosed.invChange.val.safe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Package → E}

/-- Unit-size symbol and ordinary bound for any fixed smooth package read. -/
theorem Ready.read (h : Ready W D x g) (ha : COn ⊤ a dock) :
    W.Clean (fun q => a ((D q).package (g q) (x q))) :=
  h.package_clean.smooth (fun _ z => (ha _ z).lower le_top) h.package_safe

def eRead (z : Package) := z.1.eCoeff.pull z.2

theorem smooth_e : COn ⊤ eRead dock :=
  fun _ z => Coeff.cAt_pull ((Inp.eCoeff_cAt z.1).chain contDiffAt_fst) contDiffAt_snd

theorem Ready.eWave (h : Ready W D x g) :
    W.Clean (fun q => (D q).eWave (g q) (x q)) :=
  h.read smooth_e

def cRead (z : Package) := z.1.cCoeff.pull z.2

theorem smooth_c : COn ⊤ cRead dock :=
  fun _ z => Coeff.cAt_pull ((Inp.cCoeff_cAt z.1).chain contDiffAt_fst) contDiffAt_snd

theorem Ready.cWave (h : Ready W D x g) :
    W.Clean (fun q => (D q).cWave (g q) (x q)) :=
  h.read smooth_c

/-- Higher stock (including settings); gives n free derivatives on package reads. -/
structure Prepared (W : Watch P ι) (n : ℕ) (D : ℋ (P → Desk c))
    (x : ℋ (P → X 4)) (g : ℋ (P → TenF)) : Prop where
  posed : Posed W (n+2) D x
  data : W.Stock n (fun q => (D q).data) x
  metric : W.Stock (n+2) g x
  temporal : ordinary.Safe {v | Temporal (unpack v)} (g W.p (x W.p))

theorem Prepared.ready (h : Prepared W n D x g) : Ready W D x g :=
  ⟨h.posed.lower (by omega), h.data.val, h.metric.lower (by omega), h.temporal⟩

theorem Prepared.inbox (h : Prepared W n D x g) :
    W.Stock n (fun q => (D q).inbox (g q)) x := by
  have r := h.posed.stock_psi h.metric
  have p := h.posed.phi.lower (show n ≤ n+2 by omega)
  apply Watch.Stock.pi
  intro j
  cases j with
  | g i => exact ((r.lower (by omega)).comp p).apply i
  | p k i => exact (((r.mobile.pd k).lower (by omega)).comp p).apply i
  | q k l i => exact (((r.mobile.pd l).mobile.pd k).comp p).apply i
  | data i => exact h.data.apply i

theorem Prepared.read (h : Prepared W n D x g) (ha : COn ⊤ a dock) :
    W.Stock n (fun q y => a ((D q).package (g q) y)) x :=
  (h.inbox.prodMk h.posed.invChange).smooth open_dock ha h.ready.package_safe

/-! ### Change of background -/

/-- Insert a metric increment, zeroing other parts of inbox. -/
def insert (D : Desk c) (u : TenF) : X 4 → Inp ℝ :=
  (0 : Frozen).input (u ∘ D.psi) ∘ D.phi

theorem Posed.insert (h : Posed W 2 D x) (hu : W.Jet 2 u x 1 s) :
    W.View (fun q => (D q).insert (u q) (x q)) s := by
  have b := h.jet_psi hu
  apply Sym.pi
  intro j
  cases j with
  | g i => exact b.val.apply i
  | p k i => exact (b.view_one [k] (by simp)).apply i
  | q k l i => exact (b.view_one [k, l] (by simp)).apply i
  | data i =>
    apply Sym.zero.congr
    refine Ev.all (Eventually.of_forall fun q => ?_)
    exact congrFun (congrFun Frozen.data_zero ((D q).phi (x q))) i

namespace Ready
variable {g' : ℋ (P → TenF)} (h : Ready W D x g) (h' : Ready W D x g')
include h h'

theorem sub_inbox :
    Ev (∀ᶠ q in 𝓝 W.p, (D q).inbox (g' q) (x q) - (D q).inbox (g q) (x q) =
      (D q).insert (g' q - g q) (x q)) := by
  evt [(h.toPosed.stock_psi h.metric).reg, (h'.toPosed.stock_psi h'.metric).reg] with r r'
  filter_upwards [r, r'] with q rq rq'
  have e := (D q).f.input_add
    (h := g' q ∘ (D q).psi - g q ∘ (D q).psi) rq (rq'.sub rq)
  rw [add_sub_cancel] at e
  exact sub_eq_of_eq_add' e

variable (hs : W.Jet 2 (g' - g) x 1 s)
include hs

theorem diff_inbox :
    W.View (fun q => (D q).inbox (g' q) (x q) - (D q).inbox (g q) (x q)) s :=
  (h.toPosed.insert hs).congr (h.sub_inbox h')

theorem diff_package :
    W.View (fun q => (D q).package (g' q) (x q) - (D q).package (g q) (x q)) s :=
  (h.diff_inbox h' hs).prodMk (Sym.zero.congr
    (Ev.all (Eventually.of_forall fun _ => sub_self _)))

variable [Fintype ι]

theorem diff_read (ha : COn ⊤ a dock) :
    W.View (fun q => a ((D q).package (g' q) (x q)) - a ((D q).package (g q) (x q))) s :=
  (h.diff_package h' hs).diff_post h'.package_clean.view h.package_clean.view
    h'.package_safe.liftFromOrdinary h.package_safe.liftFromOrdinary open_dock ha

theorem diff_eWave :
    W.View (fun q => (D q).eWave (g' q) (x q) - (D q).eWave (g q) (x q)) s :=
  h.diff_read (a := eRead) h' hs smooth_e

theorem diff_cWave :
    W.View (fun q => (D q).cWave (g' q) (x q) - (D q).cWave (g q) (x q)) s :=
  h.diff_read (a := cRead) h' hs smooth_c

/-- Quadratic residual estimate, measured in jet cost. -/
theorem quad :
    W.View (fun q => (D q).F (g' q) (x q) - (D q).F (g q) (x q) -
      (D q).linF (g q) (g' q - g q) (x q)) (s^2) := by
  refine ((h.diff_inbox h' hs).quad_post h'.clean.view h.clean.view
    h'.safe_inbox.liftFromOrdinary h.safe_inbox.liftFromOrdinary open_region smooth_F).congr ?_
  evt [h.clean.view.uc.continuous, h.safe_inbox.mem, h.sub_inbox h'] with hc hm he
  filter_upwards [hc.eventually (open_region.mem_nhds hm), he] with q hq e
  rw [e, Inp.fderiv_localF (Inp.good_of_temporal hq)]
  rfl

end Ready

/-! ### The linear operators -/

variable {α : Type} [Fintype α]

/-- Evaluate wave operator (residual, i.e. `Coeff.lhs`). -/
def op (a : Coeff α) (u : X 4 → α → ℝ) (x : X 4) :=
  pds [0, 0] u x - a.acc u x

theorem Aligned.op [DecidableEq α] {D : Desk c} {x : X 4}
    (h : Aligned D x) (L : LinearEq α) {u : X 4 → α → ℝ} (hu : CAt 2 u x) :
    op (L.align D.phi x) u x = op (L (D.phi x)) (u ∘ D.psi) (D.phi x) := by
  have germ : u =ᶠ[𝓝 x] (u ∘ D.psi) ∘ D.phi := h.germ.symm.fun_comp u
  refine (Coeff.lhs_congr _ germ).trans ?_
  exact L.acc_align (h.reg_psi hu) h.phi h.det h.time

namespace Aligned
variable {D : Desk c} {x : X 4} {g : TenF}
    (h : Aligned D x) (ht : Temporal (unpack (g x)))
include h ht

private theorem temporal_psi : Temporal (unpack ((g ∘ D.psi) (D.phi x))) := by
  rwa [Function.comp_apply, h.cancel]

theorem linF {u : TenF} (hu : CAt 2 u x) :
    D.linF g u x = Desk.op (D.eWave g x) u x :=
  (D.f.linF_eq_acc (h.temporal_psi ht) (h.reg_psi hu)).trans (h.op _ hu).symm

theorem cF {u : VecF} (hu : CAt 2 u x) :
    D.cF g u x = Desk.op (D.cWave g x) u x :=
  (D.f.cF_eq_acc (h.temporal_psi ht) (h.reg_psi hu)).trans (h.op _ hu).symm

theorem linF_sub {u v : TenF} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    D.linF g (u - v) x = D.linF g u x - D.linF g v x := by
  rw [h.linF (u := u-v) ht (hu.sub hv), h.linF ht hu, h.linF ht hv]
  exact Coeff.lhs_sub _ hu hv

theorem cF_sub {u v : VecF} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    D.cF g (u - v) x = D.cF g u x - D.cF g v x := by
  rw [h.cF (u := u-v) ht (hu.sub hv), h.cF ht hu, h.cF ht hv]
  exact Coeff.lhs_sub _ hu hv

end Aligned

theorem Ready.temporal_germ (h : Ready W D x g) :
    Ev (∀ᶠ q in 𝓝 W.p, Temporal (unpack (g q (x q)))) := by
  evt [h.metric.val.view.uc.continuous, h.temporal.mem] with hc ht
  exact hc.eventually (open_temporal.mem_nhds ht)

theorem Ready.linF_op (h : Ready W D x g) (hu : W.Reg 2 u x) :
    Ev (∀ᶠ q in 𝓝 W.p, (D q).linF (g q) (u q) (x q) =
      op ((D q).eWave (g q) (x q)) (u q) (x q)) := by
  evt [h.toPosed.aligned, h.temporal_germ, hu] with a b c
  filter_upwards [a, b, c] with q a b c
  exact a.linF b c

theorem Ready.cF_op (h : Ready W D x g) (hu : W.Reg 2 v x) :
    Ev (∀ᶠ q in 𝓝 W.p, (D q).cF (g q) (v q) (x q) =
      op ((D q).cWave (g q) (x q)) (v q) (x q)) := by
  evt [h.toPosed.aligned, h.temporal_germ, hu] with a b c
  filter_upwards [a, b, c] with q a b c
  exact a.cF b c

section
variable {u : ℋ (P → X 4 → α → ℝ)} {a b : ℋ (P → Coeff α)}

theorem view_acc (ha : W.View a s) (hu : W.Jet 2 u x 1 t) :
    W.View (fun q => (a q).acc (u q) (x q)) (s * t) := by
  simp only [Coeff.acc_slots]
  exact Watch.View.sum fun i => ha.bilinear (hu.view_one _ i.length_part) i.form

theorem view_op (ha : W.View a 1) (hu : W.Jet 2 u x 1 t) :
    W.View (fun q => op (a q) (u q) (x q)) t :=
  (hu.view_one [0, 0] le_rfl).sub (by simpa using view_acc ha hu)

theorem view_diff_op (ha : W.View (fun q => a q - b q) s) (hu : W.Jet 2 u x 1 t) :
    W.View (fun q => op (a q) (u q) (x q) - op (b q) (u q) (x q)) (s * t) :=
  (view_acc ha hu).neg.congr (Ev.all (Eventually.of_forall fun q => by
    simp [op, Coeff.sub_acc]))

end

namespace Ready

theorem linF (h : Ready W D x g) (hu : W.Jet 2 u x 1 s) :
    W.View (fun q => (D q).linF (g q) (u q) (x q)) s :=
  (view_op h.eWave.view hu).congr (h.linF_op hu.reg)

theorem cF (h : Ready W D x g) (hv : W.Jet 2 v x 1 t) :
    W.View (fun q => (D q).cF (g q) (v q) (x q)) t :=
  (view_op h.cWave.view hv).congr (h.cF_op hv.reg)

variable [Fintype ι] {g' : ℋ (P → TenF)}
    (h : Ready W D x g) (h' : Ready W D x g')
    (hs : W.Jet 2 (g' - g) x 1 s)
include h h' hs

theorem diff_linF (hu : W.Jet 2 u x 1 t) :
    W.View (fun q => (D q).linF (g' q) (u q) (x q) -
      (D q).linF (g q) (u q) (x q)) (s * t) := by
  apply (view_diff_op (h.diff_eWave h' hs) hu).congr
  evt [h'.linF_op hu.reg, h.linF_op hu.reg] with e e'
  exact EventuallyEq.sub e e'

theorem diff_cF (hv : W.Jet 2 v x 1 t) :
    W.View (fun q => (D q).cF (g' q) (v q) (x q) -
      (D q).cF (g q) (v q) (x q)) (s * t) := by
  apply (view_diff_op (h.diff_cWave h' hs) hv).congr
  evt [h'.cF_op hv.reg, h.cF_op hv.reg] with e e'
  exact EventuallyEq.sub e e'

end Ready
end Desk
end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
