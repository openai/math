module

-- Also a common toolbox for the estimates (including the
-- Einstein symbolic estimates, etc., used by clients).
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailTrench
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus

/-!
# Aligned chart helpers

Internal tools including:

* Symbol estimates with a plot parameter, masks and unit rates.
* `Petal.Ride`: symbol control of a pose family, giving estimates for
  the chart (also unit rates). Change of components for tensors: we
  use AT (aligned tensor components) and AL (lab components evaluated
  at the image of the aligned point).
* Estimates around the axis and comparison of slot equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal

set_option autoImplicit false

noncomputable section

open Wedge Cyl ER Filter Topology
open scoped Accelerate

@[expose] public section

open scoped Price
variable {c : Source.Config}

open Gauge
variable {ι κ μ P E F Y : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Axes Y μ]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Gauge} {p : ℋ P} {M : Mask ι} {s : ℋ ℝ} {k l : ℕ∞}

/-! ### Calculus -/

section

theorem fiber [Fintype ι] [Fintype μ] {x : ℋ E}
    {f : ℋ (P × Y → F)} {g : ℋ (P × E → Y)}
    (hf : G.Sym k f (p, g (p, x)) 1 s M.left)
    (hg : G.Fits k g (p, x) 1 1 M.left) :
    G.Sym k (fun z => f (z.1, g z)) (p, x) 1 s M.left := by
  simpa only [Sum.elim_one_one] using Sym.fiber (c := 1) (d := 1) (e := 1)
    (by simpa only [Sum.elim_one_one] using hf) (by simpa only [Sum.elim_one_one] using hg)

variable {x : ℋ E} {f : ℋ (P × E → F)}

theorem fiberPD (hf : G.Drift k f (p, x) 1 s M.left) (i : κ) (hl : l + 1 ≤ k) :
    G.Sym l (fun z : P × E => pd i (fun y => f (z.1, y)) z.2) (p, x) 1 s M.left := by
  simpa only [Sum.elim_one_one, Pi.one_apply, mul_one] using Drift.pd_fiber (c := 1) (d := 1)
    (by simpa only [Sum.elim_one_one] using hf) i hl

theorem fiberPDs (hf : G.Sym ⊤ f (p, x) 1 s M.left) (w : List κ) :
    G.Sym ⊤ (fun z : P × E => pds w (fun y => f (z.1, y)) z.2) (p, x) 1 s M.left := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact fiberPD ih.drift i le_top

theorem slice (hf : G.Sym k f (p, x) 1 s M.left) : G.Sym k (fun y => f (p, y)) x 1 s := by
  apply Sym.onFiber (h := f) (c := 1) (m := M)
  simpa only [Sum.elim_one_one]

theorem drift_linear (L : E →L[ℝ] F) {m : Mask κ} :
    G.Drift k (fun y => L y) x 1 1 m :=
  .of_linear L fun _ => by simpa only [Pi.one_apply, mul_one] using (Dom.const _)

theorem lift [Fintype κ] {u : ℋ (E → F)}
    (hu : G.Sym k u x 1 s) (p : ℋ P) (M : Mask ι) :
    G.Sym k (fun z : P × E => u z.2) (p, x) 1 s M.left :=
  hu.comp (f := Prod.snd) (x := (p, x)) (drift_linear (.snd ℝ P E)).fits_one

end

theorem safer {A : Type} [TopologicalSpace A] {s : Set A} {x : ℋ A}
    (hx : ordinary.Safe s x) : G.Safe s x := by
  obtain ⟨n, h, b⟩ := hx
  exact ⟨n, fun f => (h f).of_ordinary, b⟩

theorem safe_all {A : Type} [NormedAddCommGroup A] [ProperSpace A] {x : ℋ A}
    (hx : ordinary.Dom x 1) : G.Safe Set.univ x := by
  obtain ⟨a, h⟩ := hx.exists_cv
  exact h.safe univ_mem

/-! ### Estimates for a chart -/

/-- Bounds to ride between aligned and lab coordinates. For the pose r
(with parameter in P), joint symbol assumption at (p,t); safe pose there.
Gives derivative bounds for the alignment chart and inverse, jointly as
well, at *any* spatial point at time t. Also estimates with no derivatives
for their differences from identity. -/
structure Ride (G : Gauge) (p : ℋ P) (M : Mask ι) (r : ℋ (P → ℝ → Source.Pose c))
    (t : ℋ ℝ) : Prop where
  pose : ordinary.Safe {z | Source.Pose.Valid z} (r p t)
  sym : G.Sym ⊤ (Function.uncurry r) (p, t) 1 1 M.left

namespace Ride

variable {r : ℋ (P → ℝ → Source.Pose c)} {x : ℋ (X 4)} (h : Ride G p M r (x 0))
include h

omit h in
theorem slots {t : ℋ ℝ} {u : ℋ (P × ℝ → Source.Slots c)} (hu : G.Sym ⊤ u (p, t) 1 1 M.left)
    (hv : ordinary.Safe {z | Source.Pose.Valid z} (u (p, t)).pose) :
    Ride G p M (fun q s => (u (q, s)).pose) t :=
  ⟨hv, hu.fst.fst⟩

theorem valid_germ :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), (r z.1 (z.2 0)).Valid) := by
  evt [h.pose.mem, h.sym.uc.continuous] with hv hc
  have a : ContinuousAt (fun z : P × X 4 => (z.1, z.2 0)) (p, x) := by fun_prop
  exact a.eventually (hc.eventually (Source.Pose.Valid.eventually hv))

variable [Fintype ι]

private theorem both (σ : Source.ChartWay) :
    G.Sym ⊤ (fun z => σ.map (r z.1) z.2 - z.2) (p, x) 1 1 M.left := by
  have d : G.Drift ⊤ Prod.snd (p, x) 1 1 M.left := drift_linear (.snd ℝ P (X 4))
  have hr := fiber (g := fun z : P × X 4 => z.2 0) h.sym (d.apply 0).fits_one
  exact σ.single d (fun z => r z.1) hr (safer h.pose)

omit h [Fintype ι] in
theorem jac_drift {f : ℋ (P → X 4 → X 4)} (hf : G.Drift ⊤ (Function.uncurry f) (p, x) 1 1 M.left) :
    G.Sym ⊤ (fun z => jac (f z.1) z.2) (p, x) 1 1 M.left :=
  Sym.pi fun i => Sym.pi fun j => (fiberPD hf j le_top).apply i

theorem phid :
    G.Sym ⊤ (fun z => Source.chart (r z.1) z.2 - z.2) (p, x) 1 1 M.left :=
  h.both .fwd

theorem phi :
    G.Drift ⊤ (fun z => Source.chart (r z.1) z.2) (p, x) 1 1 M.left := by
  simpa using h.phid.drift.add
    (show G.Drift ⊤ Prod.snd (p, x) 1 1 M.left from drift_linear (.snd ℝ P (X 4)))

theorem jac_phi :
    G.Sym ⊤ (fun z => jac (Source.chart (r z.1)) z.2) (p, x) 1 1 M.left :=
  jac_drift (f := fun q => Source.chart (r q)) h.phi

theorem psid :
    G.Sym ⊤ (fun z => Source.unchart (r z.1) z.2 - z.2) (p, x) 1 1 M.left :=
  h.both .back

theorem psi :
    G.Drift ⊤ (fun z => Source.unchart (r z.1) z.2) (p, x) 1 1 M.left := by
  simpa using h.psid.drift.add
    (show G.Drift ⊤ Prod.snd (p, x) 1 1 M.left from drift_linear (.snd ℝ P (X 4)))

theorem jac_psi :
    G.Sym ⊤ (fun z => jac (Source.unchart (r z.1)) z.2) (p, x) 1 1 M.left :=
  jac_drift (f := fun q => Source.unchart (r q)) h.psi

theorem bj :
    G.Sym ⊤ (fun z => jac (Source.unchart (r z.1)) (Source.chart (r z.1) z.2)) (p, x) 1 1 M.left :=
  fiber (f := fun z => jac (Source.unchart (r z.1)) z.2)
    (Ride.jac_psi (by simpa)) h.phi.fits_one

end Ride

/-! ### Conversion between AT and AL components -/

/-- AT → AL. -/
def toAL (r : ℝ → Source.Pose c) (x : X 4) := pullSym (jac (Source.unchart r) (Source.chart r x))

/-- AL → AT. -/
def toAT (r : ℝ → Source.Pose c) (x : X 4) := pullSym (jac (Source.chart r) x)

variable {d : ℋ (ι → ℝ)}

theorem carry {a : ℋ (P → Ten ℝ)} {A : ℋ (P → Mat 4)}
    (ha : G.Sym k a p d s M) (hA : G.Sym k A p d 1 M) :
    G.Sym k (fun z => pullSym (A z) (a z)) p d s M := by
  simpa only [one_mul, mul_one, packCLM_apply, unpackCLM_apply, pullSym_apply] using
    ((ha.clm unpackCLM).pull hA).clm packCLM

section
variable {r : ℝ → Source.Pose c} {x : X 4} (hs : CAt 1 r (x 0)) (hv : (r (x 0)).Valid)
include hs hv

theorem inverseAL (g : Ten ℝ) : toAT r x (toAL r x g) = g := by
  have e : Source.unchart r ∘ Source.chart r =ᶠ[𝓝 x] id := by
    have a : ContinuousAt (fun y : X 4 => r (y 0)) x :=
      hs.continuousAt.comp (f := fun y : X 4 => y 0) (continuous_apply _).continuousAt
    exact (a.eventually hv.eventually).mono fun y => Source.unchart_chart
  have d : CAt 1 (Source.unchart r) (Source.chart r x) := Source.unchart_reg hs hv
  unfold toAT toAL
  rw [← pullSym_mm, ← jac_comp d.diff1 (Source.chart_reg hs hv).diff1, jac_congr e, jac_id, pullSym_one]

theorem inverseAT (g : Ten ℝ) : toAL r x (toAT r x g) = g :=
  pullSym_injective (Source.chart_det hs hv).ne' (inverseAL hs hv _)

end

section

variable {j : Job c} {x : X 4} {b : Chord c}

theorem playG (hv : ((b.play j).pose (x 0)).Valid) :
    (b.play j).G x = toAL (b.play j).pose x (b.metric x) := by
  change pullTen (Source.unchart (b.play j).pose) _ (Source.chart (b.play j).pose x) = _
  rw [pullTen_eq, Source.unchart_chart hv]; rfl

theorem playC (b : Chord c) (j : Job c) (x : X 4) :
    b.cusp j x = toAT (b.play j).pose x ((b.play j).cusp x) := (pullSym_apply ..).symm

end

theorem Ride.metric [Fintype ι] {x : ℋ (X 4)} {j : Job c} {b : ℋ (P → Chord c)}
    (h : Ride G p M (fun q => ((b q).play j).pose) (x 0))
    (hm : G.Sym k (fun z => (b z.1).metric z.2) (p, x) 1 s M.left) :
    G.Sym k (fun z => ((b z.1).play j).G z.2) (p, x) 1 s M.left := by
  refine (carry hm (h.bj.lower le_top)).congr ?_
  evt [h.valid_germ] with hg
  exact hg.mono fun _ => playG

/-! ### Fixed settings -/

theorem near {y : X 3} (hy : ‖y - focus‖ ≤ 0.04) : len y < 1 := by
  linarith only [hy, (abs_le.mp (len_sub_focus y)).2]

theorem chart_tube {x : X 4} {r : ℝ → Source.Pose c} (hx : x ∈ tube 1)
    (hv : (r (x 0)).Valid) : Source.chart r x ∈ tube 1 :=
  (Source.chart_mem_tube hv (by norm_num)).mpr hx

section
variable [c.Ready] {j : Job c} (hg : Ground j)
include hg

theorem host : j.base.Host := hg.deck.host

theorem data_c : COn ⊤ j.base.par.base.data (tube 1) := fun _ =>
  Ports.base_data (host hg).settings.base

theorem data {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    G.Sym ⊤ j.base.par.base.data x 1 1 := by
  have hL := (host hg).stage.pos
  refine Periodic.sym_tube ?_ hL (data_c hg) hx
  exact congrFun ((host hg).settings.periodic.rep_link 0 hL).base.data.shift_eq

theorem Ride.data [Fintype ι] {x : ℋ (X 4)} {r : ℋ (P → ℝ → Source.Pose c)}
    (h : Ride G p M r (x 0)) (hx : Ev (x ∈ tube 1)) :
    G.Sym ⊤ (fun z => j.base.par.base.data (Source.chart (r z.1) z.2)) (p, x) 1 1 M.left :=
  Sym.comp (x := (p, x)) (f := fun z => Source.chart (r z.1) z.2)
    (Petal.data hg (by evt [hx, h.pose.mem] with hx hv; exact chart_tube hx hv))
    h.phi.fits_one

/-! ### Comparing slot equations -/

theorem velocity {t : ℝ} {s : Source.Slots c} (hv : s.pose.Valid) {g g' : TenF}
    (ht : Temporal (tensor g (s.pose.event t))) (e : JEq (s.pose.event t) c.arity g g') :
    Source.velocity j.base.par.base g j.root.v t s = Source.velocity j.base.par.base g' j.root.v t s := by
  have u : Source.Usable c.arity j.base.par.base g j.root.v t s :=
    ⟨(host hg).feed.rates, hv, ht, e.left,
      (data_c hg _ (show rad _ ≤ 1 from (hv.rad_event_lt t).le.trans (by norm_num))).lower le_top⟩
  have u' : Source.Usable c.arity j.base.par.base g' j.root.v t s :=
    ⟨u.good, hv, by simpa only [tensor, ← e.value], e.right, u.data⟩
  rw [Source.velocity_eq u, Source.velocity_eq u', e.tape le_rfl]

end

open Aug (Play)
section
variable {q q' : Play c} {x : X 4}

theorem lab_germ (hc : ContinuousAt q.pose (x 0)) (hv : (q.pose (x 0)).Valid) :
    q.g =ᶠ[𝓝 x] q.G ∘ q.psi := by
  have h : ContinuousAt (fun y : X 4 => q.pose (y 0)) x :=
    hc.comp (f := fun y : X 4 => y 0) (continuous_apply _).continuousAt
  filter_upwards [h.eventually hv.eventually] with y hy
  exact (congrArg q.g (Source.chart_unchart hy)).symm

theorem lab_eq (hc : CAt k q.pose (x 0)) (hv : (q.pose (x 0)).Valid)
    (h : CAt k q.G x) : JEq (q.phi x) k q.g (q.G ∘ q.psi) := by
  have e : q.psi (q.phi x) = x := Source.unchart_chart hv
  apply JEq.symm
  apply JEq.of_eq _ (lab_germ (x := q.phi x) hc.continuousAt hv).symm
  have a : CAt k q.psi (q.phi x) := Source.unchart_reg hc hv
  refine CAt.chain (g := q.G) ?_ a
  rwa [e]

theorem lab_transfer (hc : CAt k q.pose (x 0)) (hv : (q.pose (x 0)).Valid)
    (e : q.pose = q'.pose) (h : JEq x k q.G q'.G) :
    JEq (q.phi x) k q.g q'.g := by
  have e₂ : q.psi (q.phi x) = x := Source.unchart_chart hv
  have a : CAt k q.psi (q.phi x) := Source.unchart_reg hc hv
  refine (lab_eq hc hv h.left).trans ((JEq.pre (g := q'.G) (by rwa [e₂]) a).trans ?_)
  unfold Aug.Play.psi Aug.Play.phi
  rw [e] at hc hv ⊢
  exact (lab_eq hc hv h.right).symm

end

def Timed := {v : Ten ℝ | Temporal (unpack v)}
theorem timed_open : IsOpen Timed := isOpen_iff_mem_nhds.mpr fun _ => temporal_eventually

theorem slice_c {f : P × E → F} {z : P × E} (h : CAt k f z) :
    CAt k (fun y => f (z.1, y)) z.2 :=
  CAt.chain (f := fun y => (z.1, y)) h (contDiffAt_const.prodMk contDiffAt_id)

theorem axis_germ {q : P → Play c} {o : P} {t : ℝ} {n : ℕ}
    (hp : CAt n (fun z : P × ℝ => (q z.1).pose z.2) (o, t))
    (h : CAt n (fun z : P × X 4 => (q z.1).G z.2) (o, X.cons t focus))
    (hv : ((q o).pose t).Valid) (ht : (q o).G (X.cons t focus) ∈ Timed) :
    ∀ᶠ z : P × ℝ in 𝓝 (o, t), ((q z.1).pose z.2).Valid ∧
      (q z.1).G (X.cons z.2 focus) ∈ Timed ∧
      CAt n (q z.1).pose z.2 ∧ CAt n (q z.1).G (X.cons z.2 focus) := by
  have a : Tendsto (fun z : P × ℝ => (z.1, X.cons z.2 focus))
      (𝓝 (o, t)) (𝓝 (o, X.cons t focus)) := by
    change ContinuousAt (fun z : P × ℝ => (z.1, X.cons z.2 focus)) (o, t)
    fun_prop
  filter_upwards [hp.continuousAt.eventually hv.eventually,
    a.eventually (h.continuousAt.eventually (timed_open.mem_nhds ht)),
    hp.ev_nat, a.eventually h.ev_nat] with z hz ht hp h
  exact ⟨hz, ht, slice_c hp, slice_c h⟩

/-! ### Near axis -/

theorem tube_near {x : ℋ (X 4)} (h : Cv (X.tail x) focus) : Ev (x ∈ tube 1) := by
  evt [(h.ev (Metric.closedBall_mem_nhds _ (show 0 < (0.04:ℝ) by norm_num)))] with hy
  exact (near (by simpa [dist_eq_norm] using hy)).le

theorem safe_along [Fintype ι] [ProperSpace F] {x y : ℋ P} {A : Set F} {g : ℋ (P → F)}
    (hA : IsOpen A) (hx : ordinary.Safe A (g x)) (he : Cv (y-x) 0)
    (hg : ∀ z : ℋ P, Ev (z ∈ segment ℝ x y) → ordinary.Sym ⊤ g z 1 1) :
    ordinary.Safe A (g y) := by
  apply hx.perturb hA
  simp only [dist_eq_norm, ← cv_zero_iff]
  exact (Dom.self_norm.one_segment (fun z hz => (hg z hz).drift.lower le_top)).cv_zero
    (by simpa using he.norm)

section
variable {n : ℕ} {T : Shell n} (h : T.Cradle) {x : ℋ (X 4)} (hx : T.On x)
include h hx

theorem tiny : Cv (x - T.root) 0 := by
  rw [cv_zero_iff]
  exact fun a => h.toOk.cold hx h.cold (by simpa only [dist_eq_norm] using a.of_ordinary)

theorem tiny_spatial : Cv (X.tail x) focus := by
  have a := (tiny h hx).post (f := X.tail) (by fun_prop)
  simpa [Shell.root] using a.add (cv_const (a := focus))

theorem tube_on : Ev (x ∈ tube 1) := tube_near (tiny_spatial h hx)

end

theorem slack_m {n : ℕ} {T : Shell n} (hT : T.Cradle) :
    10 ≤ Source.m T.b ∧ T.c.α * T.c.D / 20 ≤ Source.m T.b - 10 := by
  have r := hT.rates
  have v := r.reg
  unfold Source.Config.W at v
  price only [r.many, r.deep, r.m_bounds, v, r.α_small]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal
