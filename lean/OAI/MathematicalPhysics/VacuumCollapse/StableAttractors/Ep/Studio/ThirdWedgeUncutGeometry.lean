module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeContract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameMark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI

/-!
# Geometry of trial samples

Poses of nearby samples are close; any Eulerian macro site in the sky
stays interior and admits plotting through all orders. We thus apply
Taylor to Eulerian tests as well (`Segment.test`; used in particular
for gate response prediction in `Press`). And we produce loom estimates
at *all stages along each tube* (`reader`). Deep sites can use comoving
coordinates, a regular witness and the aligned split — not requiring
the same Eulerian estimates as macroscopically.

We also need uniform low-frequency control (finite order of derivatives),
including up to boundaries. We thus go on to justify the global ambient
extension of `Pick`: low order estimates on the whole extension and how
it changes (`Seat` and `Passage`); all orders on sky; checks on slot
and frame equations (transfer of finite jets on axis). The low estimates
will be used for ray tracing in `Offers`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW Price

open Wedge Cyl ER Function Filter Topology
open Source (ChartWay)
open scoped Accelerate FastAdditive

variable [Epoch]

variable {n : ℕ}

/-! ## Period shifts -/

theorem shift_echo (σ : ChartWay) {z : ℝ → Source.Pose cfg} (h : Function.Periodic z Δ)
    (x : X 4) : σ.map z (x + X.cons Δ 0) = σ.map z x + X.cons Δ 0 := by
  simp [ChartWay.map, ← X.cons_add, h (_)]

theorem pose_periodic {x : Draft} (h : x.Periodic) : Function.Periodic x.conf.pose Δ :=
  fun t => congrArg Prod.fst (h.frame t)

/-! ## Plots and loom estimates for the tapes -/

variable [Climate] [Ladder]

omit [Climate] in
private theorem trim_cost : K.g.Dom trimOut salt := by
  unfold salt trimOut
  dominance only

namespace Canvas

variable {S : Spool} {pc : ℋ (ℝ → X n)} {p : ℋ (X n)}
  {x : ℋ (X n → Sample)}
  (h : Canvas S pc p x)
include h

theorem plumed (t : ℋ ℝ) :
    Plumed S.R p (pc t) (fun q => (x q).1.trim.conf.pose) t :=
  ⟨Modest.of_spool h.ok, (h.direct.frame_close t).fst.mono trim_cost⟩

/-- All-order symbolic bounds in sky; in particular in the *parameter* as well. -/
theorem lab (y : ℋ (X 4)) (hy : Sky y) :
    K.g.Sym ⊤ (uncurry fun q => (x q).1.trim.lab)
      (p, y) (Sum.elim (pc (y 0)) (fun _ => S.R)) 1 := by
  let z : ℋ (X 4) := (x p).1.trim.back y
  have wz := h.plumed (y 0)
  have i : Inland z := hy.inland wz.clear
  have hz := (h.direct.host z).sym_far (h.ok.good Climate.rim)
    (i.mem.mono fun m => interior_subset m)
    (by simpa using! i.lo.dom)
  exact hz.fiber (g := fun v => (x v.1).1.trim.back v.2) (x := y) (wz.fits .back)

end Canvas

section
omit [Ladder]

theorem aux_pose : Ev (∀ y, Raw.z (baseLoom.a y) =
    grad4 (fun p => -p 0) y) := by
  evt [Climate.valid] with g
  intro y
  change grad4 (station.par .inner).ell y = _
  rw [g.bg.setup.ell]; rfl

theorem aux_electric : Ev (∀ y, Raw.z (baseLoom.a y) = -Pi.single 0 1) := by
  evt [aux_pose] with g
  intro y
  rw [g]
  funext i
  change pd i (fun p => -p 0) y = -(Pi.single 0 1 : X 4) i
  rw [pd_neg, pd_apply (f := fun p => p) (hf := differentiableAt_id), pd_id, axis_pi]
  simp [Pi.single_apply, eq_comm]

theorem aux_pot : Ev (∀ y, Reed.PotentialAt baseLoom.a y) := by
  evt [aux_pose] with g
  exact fun _ => ⟨fun p => -p 0, by unfold CAt; fun_prop, .of_forall g⟩

theorem aux_per : Ev (Cyl.Periodic baseLoom.a Δ) := by
  evt [Climate.valid, Climate.per] with g he
  rw [← he]
  exact fun x => congrFun g.bg.setup.inner.periodic.base_a x

end

/-- Loom along a plot, applying alignment as usual. -/
def inked (x : ℋ (X n → Sample)) : ℋ (X n → Loom) :=
  fun p => loom (x p).1.trim

/-- A reed with loom-estimate conditions for the ribbon tape construction,
for *every* lens in the kit. Suitable for planning seed and incoming data. -/
structure ReedFit (D : Reed n) : Prop where
  count : n ≤ 2
  cap : Ev (RI ≤ D.R ∧ D.R ≤ RSolver)
  pose (t : ℋ ℝ) : D.Pose t
  inner {i : ℋ Kit.Lens} : Ev i.Ok → D.Inner (rail i)
  grounded {i : ℋ Kit.Lens} : Ev i.Ok → D.Grounded i

/-- Hypotheses to dye one canvas: the reed uses the loom of this sample plot. -/
structure Swatch (D : Reed n) (x : ℋ (X n → Sample)) : Prop extends
    Canvas (roll D.R) D.pc D.p x where
  ink : Ev (D.L = inked x)

omit [Ladder] in
private theorem ref_valid : Ev (∀ t, (reference t).Valid) :=
  Ev.forall_iff.mpr fun t => (ref_safe t).mem

omit [Ladder] in
theorem base_aligned : Ev (baseLoom.aligned = still.host) := by
  evt [ref_valid, Climate.fw.lab] with v e
  funext y
  change station.g .inner (Source.chart reference y) = _
  rw [← e]
  exact congrArg still.host (Source.unchart_chart (v (y 0)))

namespace Swatch

variable {D : Reed n} {x : ℋ (X n → Sample)} (h : Swatch D x)
include h

theorem tuft (t : ℋ ℝ) :
    Plumed D.R D.p (D.pc t) (fun q => (D.L q).pose) t := by
  have a := h.toCanvas.plumed t
  exact ⟨a.toModest, a.diff.congr (by
    evt [h.ink] with e
    rw [e]; exact EventuallyEq.rfl)⟩

theorem nimble (t : ℋ ℝ) : Nimble (D.L D.p) t := by
  have e : K.g.Dom ((D.L D.p).pose t - baseLoom.pose t) salt :=
    (h.tuft t).clear.diff.val
  unfold Nimble Fleck
  dominance only [e, Modest.salt_small]

theorem pose (t : ℋ ℝ) : D.Pose t :=
  (h.tuft t).diff.mask (fun _ _ => trivial)

omit [Ladder] in
theorem fixed (y : ℋ (X 4)) : D.Fixed y := by
  refine ⟨Gauge.Sym.zero.congr ?_, ?_, ?_⟩
  · evt [h.ink] with e
    exact Eventually.of_forall (fun z => by
      rw [e]; exact sub_self _)
  · evt [h.ink] with e
    rw [e]; exact EventuallyEq.rfl
  · evt [h.ink, aux_pot] with e pot
    rw [e]; exact Eventually.of_forall fun _ => pot _

omit [Ladder] in
theorem grounded (i : ℋ Kit.Lens) : D.Grounded i := by
  intro y _
  evt [h.ink, aux_electric] with e g
  rw [e]; exact Eventually.of_forall fun _ => g _

/-- On a joint germ, `aligned` really recovers the host; ditto at station. -/
theorem aligned (y : ℋ (X 4)) :
    Ev (∀ᶠ z in 𝓝 (D.p, y),
      ((D.L z.1).aligned - baseLoom.aligned) z.2 =
        ((x z.1).1.trim.host - still.host) z.2) := by
  evt [h.ink, (h.tuft (y 0)).left (x := y), base_aligned] with e l b
  rw [b, e]
  rw [e] at l
  filter_upwards [l] with z a
  exact congrArg (fun p => (x z.1).1.trim.host p - still.host z.2) a

/-- At a warm site, split gives the whole aligned estimate directly. -/
theorem warm (y : ℋ (X 4)) (hy : Inland ((D.L D.p).back y)) : D.Warm y := by
  refine ⟨h.pose _, h.fixed _, ?_⟩
  let q : ℋ (X 4) := (D.L D.p).back y
  have bd := (h.direct.host_close q).sym_far (h.ok.good Climate.rim)
    (hy.mem.mono fun m => interior_subset m)
    (by simpa using! hy.lo.dom)
  exact ((bd.congr (h.aligned q)).mask (fun _ _ => trivial)).mono
    trim_cost

/-- At a cold site, we can exhibit a seam: use the regular part `B` of
the split. We have (1) skew identity (forward estimate on a germ),
(2) small change from reference regular part, and (3) the tail change
small at high power of depth, with symbol estimates on comoving chart.
Here (3) uses `tail_com` and the width matched by `ice.stripe`. -/
theorem cold (A : ℋ Rail) (y : ℋ (X 4))
    (hy : K.g.Dom (X.tail y) 1)
    (hp : Ev (A.toAligned y ∈ (drum 100).punct))
    (ice : Ices A y (A.toAligned y)) : D.Cold A y := by
  let B : ℋ (X n → TenF) := fun q => (x q).1.trimPart (x q).2
  refine ⟨h.pose _, h.fixed _, B, ?_, ?_, ?_⟩
  · evt [h.ink, h.direct.germ] with e g
    rw [e]
    filter_upwards [
      continuousAt_fst.eventually (g (y 0+1)),
      continuousAt_snd.eventually (gt_mem_nhds (lt_add_one (y 0)))]
      with z v w
    exact (v _ w.le).2.2
  · intro p pg
    have mz : Ev (p ∈ Spool.plain.slow.zone) := by
      evt [pg, ice.zone] with a b
      exact b a
    exact (((h.direct.host_close p).regular mz).mono trim_cost).mask (fun _ _ => trivial)
  · let S := roll D.R
    let p : ℋ (X 4) := A.toAligned y
    let d : ℋ ℝ := depth rates A.c.center (y 0)
    have s : GoodSlow K.g S.slow := h.ok.good Climate.rim
    have pa : Ev (p ∈ S.slow.active ∩ S.slow.punct) := ice.active.and hp
    have hd : K.g.Dom d (S.slow.ρ p) := ice.shell.of_ordinary
    have tail := (h.direct.host_close p).tail_com s (y := y) (c := A.c.center)
      (by evt []; rfl) pa hy hd []
    simp only [List.length_nil, pow_zero, mul_one, pds_nil] at tail
    have ds : K.g.Dom d 1 := hd.trans (by
      dominance only [s.rho_pos pa, s.rho_le (pa.mono fun m => m.1.1)])
    have pos : Ev (0 < d) := Ev.all (depth_pos ..)
    have cost : K.g.Dom (trimOut * d ^ Source.m rates) (salt * d ^ (10000:ℝ)) :=
      trim_cost.mul (by dominance only [Tariff.many Climate.rate, ds, pos])
    evrw [← show Ev (S.slow.wid p = A.c.s.ℓ) from ice.stripe]
    refine ((tail.mono cost).mask (fun _ _ => trivial)).congr ?_
    evt [h.aligned p] with al
    have c : ContinuousAt (fun z : X n × X 4 => (z.1, A.toAligned z.2)) (D.p, y) :=
      continuousAt_fst.prodMk ((com_reg _ _ _ _).continuousAt.comp continuousAt_snd)
    refine (c.eventually al).mono fun z hz => ?_
    exact congrArg (fun g => g - (B z.1 - stillPart) (A.toAligned z.2)) hz

theorem inner (v : D.Valid) {i : ℋ Kit.Lens} (lab : Labelled i) : D.Inner (rail i) := by
  refine ⟨v, fun t ht => ⟨?_, ?_⟩⟩
  · intro ice y fy
    obtain ⟨place, cold⟩ := lab.halo.cold ht ice fy (h.nimble _)
    apply h.cold _ _ _ (place.aligned.mono fun m => (interior_subset m).2) cold
    have e : Fleck (X.tail y) (rail i).key.1 := by
      simpa using fy.tail
    exact (e.bounded lab.key.1.fst).of_ordinary
  · intro hw y fy
    have fit := lab.halo.warm ht hw fy (h.nimble _)
    exact h.warm _ ⟨fit.aligned.mono (fun m => interior_mono Set.inter_subset_left m), fit.warm hw⟩

end Swatch

/-- Take a canvas as used for slow Taylor estimates. Set up the loom. This
provides the estimates for all the reeds, reading both deep and shallow. -/
theorem reader (cat : Catalogued)
    {R : ℋ ℝ} {pc : ℋ (ℝ → X n)} {p : ℋ (X n)} {x : ℋ (X n → Sample)}
    (cnt : n ≤ 2) (cap : Ev (RI ≤ R ∧ R ≤ RSolver))
    (steps : ∀ j : Fin n, K.g.StepEnv (fun t => pc t j))
    (plot : Canvas (roll R) pc p x)
    (L : ℋ (X n → Loom)) (e : Ev (L = inked x)) :
    ReedFit ⟨L, p, R, pc⟩ := by
  let D : Reed n := ⟨L, p, R, pc⟩
  have h : Swatch D x := ⟨plot, e⟩
  have v : D.Valid := by
    refine ⟨cnt, ?_, steps⟩
    change Ev (RI ≤ R ∧ R ≤ RX)
    evt [cap, show Ev (RSolver ≤ RX) by unfold RSolver; dominance only] with c d
    exact ⟨c.1, c.2.trans d⟩
  exact ⟨cnt, cap, h.pose, fun hi => h.inner v (cat.per hi), fun _ => h.grounded _⟩

theorem Seat.fit {R : ℋ ℝ} {x : ℋ Sample} (h : Seat (roll R) x)
    (cat : Catalogued) (cap : Ev (RI ≤ R ∧ R ≤ RSolver)) :
    ReedFit (n := 0) ⟨fun _ => loom x.1, 0, R, 1⟩ := by
  refine reader cat (by decide) cap (fun i => Fin.elim0 i) h.plot _ ?_
  evt [h.fixed] with e
  funext p; change loom x.1 = loom x.1.trim; rw [e]

/-! ## Eulerian testing, even through second differences -/

variable {S : Spool} {x y d e : ℋ Sample} {z : ℋ (X 4)} {u v : ℋ (ℝ → ℝ)}

def lab [Cur] (x : Sample) : TenF := x.1.trim.lab

/-- Eulerian differences and second differences at all orders — in sky. -/
theorem Segment.test {b : ℝ} (h : Segment S b x y) (hd : Charge S v d) (hz : Sky z) (s : Snap) :
    K.g.Sym ⊤ (s.act lab x y d) z (fun _ => S.R) (s.cost (toll b) (v (z 0))) :=
  h.sym hd s (fun plot => plot.lab z hz)

theorem dlab_add (hx : Base S x)
    (hd : Charge S u d) (he : Charge S v e) (hz : Sky z) :
    Ev (x.1.dlab (d.1 + e.1) =ᶠ[𝓝 z] x.1.dlab d.1 + x.1.dlab e.1) :=
  ((plot_panel_zero hd he hx).lab z hz).uc.ev_one le_top |>.mono fun h =>
    changeAt_add (x := x) (d := d) (e := e) lab z h

variable {b : ℝ}

theorem Passage.lab_diff (h : Passage S b x y) (hz : Sky z) :
    K.g.Sym ⊤ (y.1.lab - x.1.lab) z (fun _ => S.R) (ε (b-0.001)) := by
  apply (h.test h.step.charge hz .tick).congr
  evt [h.fixed, h.fixed'] with hx hy
  change _ =ᶠ[_] y.1.trim.lab - x.1.trim.lab
  rw [hx, hy]

theorem Seat.sky_lab (h : Seat S x) (hz : Sky z) :
    K.g.Sym ⊤ x.1.lab z (fun _ => S.R) 1 := by
  apply ((h.plot.lab z hz).onFiber (m := ⊤)).congr
  evt [h.fixed] with e
  change _ =ᶠ[_] x.1.trim.lab
  rw [e]

theorem Sky.station (hz : Sky z) : Ev (still.chart '' (drum 100).wedge ∈ 𝓝 z) := by
  have a : ClearAll RI reference := .base Modest.ri
  have mem := (hz.inland (a.at_ _)).mem
  have con := (ref_drift .back z).uc.continuous
  evt [mem, con, a.right] with m c r
  have ev : ∀ᶠ x in 𝓝 z, Source.unchart reference x ∈ (drum 100).wedge :=
    c.eventually (mem_interior_iff_mem_nhds.mp m)
  exact ev.mono fun x hx => ⟨_, hx, r x⟩

/-! ## From the cone to the ambient station perturbation -/

/-- Finite order to reach up to boundaries and through the ambient extension. -/
def kWide := root / 3

/-- Reserve a derivative e.g. for a change of chart. -/
def kPage := kWide - 1

omit [Climate] [Ladder] in
theorem wide_rem : kWide ≤ kRem := by unfold kWide kRem; omega

omit [Climate] [Ladder] in
theorem wide_root : kWide ≤ root := by unfold kWide; omega

omit [Climate] in
theorem page_wide : kPage + 1 = kWide := by
  unfold kPage kWide
  have := root_large
  omega

omit [Climate] [Ladder] in
theorem page_le : kPage ≤ kWide := Nat.sub_le ..

section
omit [Ladder]

theorem wide_agree : Ev (Set.EqOn stationI (station.G .inner) (Cyl.tube 1)) := by
  evt [Climate.valid] with v
  have g := v.bg.geometry.geo
  exact CoreModel.wide_eq g.good g.pos g.periodic _

theorem wide_period : Ev (Cyl.Periodic stationI Δ) := by
  evt [Climate.valid, Climate.per] with v e
  have g := v.bg.geometry.geo
  rw [← e]
  exact CoreModel.wide_periodic g.good g.pos g.periodic _

theorem wide_packed (z : ℋ (X 4)) :
    ordinary.Sym kWide (pack ∘ stationI) z (fun _ => 1) 1 :=
  (StationBounds.wide .inner z).clm ER.packCLM

theorem cones : Ev (CKCones (drum 100).wedge Set.univ rimDelta rimDelta) := by
  obtain ⟨C, a⟩ := Climate.rim.point
  have c := Ev.const_iff.mp (a.mono fun r => r.one_le)
  have pos : 0 < C⁻¹ := by positivity
  have s : Ev (rimDelta < C⁻¹ / 4) :=
    Climate.rim.deltaCv.eventually (gt_mem_nhds (by positivity : 0 < C⁻¹ / 4))
  evt [a, s]
  have ck := ((a.drum lv100).sturdy.hCones .wedge).ck pos (inv_le_one_of_one_le₀ c)
  exact ck.mono (Set.subset_univ _) ⟨a.delta, by linarith only [pos, s]⟩ ⟨a.delta, s.le⟩

theorem closed : Ev (IsClosed (drum 100).wedge) := by
  obtain ⟨_, a⟩ := Climate.rim.point
  exact a.mono fun r => (r.drum lv100).sturdy.isClosed_wedge

/-- `ref`, built from the *wide* extension `stationI`, agrees on wedge.
Thus our ambient extension `full` recovers `ref` at station. -/
theorem ref_agree : Ev (Set.EqOn ref still.host (drum 100).wedge) := by
  obtain ⟨_, a⟩ := Climate.rim.point
  evt [a, wide_agree, base_aligned] with a e b
  rw [← b]
  intro p m
  have mem : still.chart p ∈ work 100 := by
    rw [← (a.drum lv100).full]
    exact ⟨p, (Drum.DrumSet.subset_full .wedge) m, rfl⟩
  have t := (a.work _ lv100).small mem
  change pack (stationI (still.chart p)) = _
  rw [e (show still.chart p ∈ Cyl.tube 1 from le_trans t (by norm_num : (0.3:ℝ) ≤ 1))]
  exact pack_unpack _

theorem ref_period : Ev (Cyl.Periodic ref Δ) := by
  evt [Climate.fw.periodic, wide_period] with a b
  intro p
  change pack (stationI (ChartWay.fwd.map still.conf.pose _)) = _
  rw [shift_echo _ (pose_periodic a), b]
  rfl

theorem full_agree :
    Ev (∀ x : Draft, Set.EqOn (full x) x.host (drum 100).wedge) := by
  evt [cones] with c
  intro x p m
  rw [full, Pi.add_apply, c.ckExtend_eqOn _ (subset_closure m)]
  exact add_sub_cancel _ _

theorem full_period :
    Ev (∀ x : Draft, Cyl.Periodic x.host Δ → Cyl.Periodic (full x) Δ) := by
  obtain ⟨_, a⟩ := Climate.rim.point
  evt [a, cones, ref_period] with a c e
  intro x h p
  simp only [full, Pi.add_apply]
  rw [e, c.ckExtend_period (fun y => Drum.wedge_echo _ _ (a.echo _))]
  have : (fun y => (x.host-ref) (y + X.cons Δ 0)) = x.host-ref := by
    funext y
    rw [Pi.sub_apply, h, e]; rfl
  rw [this]

theorem full_stationary : Ev (full still = ref) := by
  evt [full_agree, ref_agree, closed, cones] with a e cl c
  funext p
  by_cases m : p ∈ closure (drum 100).wedge
  · rw [cl.closure_eq] at m
    exact (a still m).trans (e m).symm
  · have eq : Set.EqOn (still.host - ref) 0 (ckReads (drum 100).wedge Set.univ rimDelta p) :=
      fun _ h => sub_eq_zero.mpr (e (interior_subset h.1)).symm
    rw [full, Pi.add_apply, c.ckExtend_congr m eq, c.ckExtend_zero, Pi.zero_apply, add_zero]

theorem global_stationary : Ev (globalHost still = pack ∘ stationI) := by
  evt [ref_valid, full_stationary] with v e
  rw [globalHost, e]
  funext p
  exact congrArg (pack ∘ stationI) (Source.chart_unchart (v _))

end

/-! ## Liquidity of finite jets

For `Seat.start`, the low-order jets of the perturbation are small
at unit pricing — liquidate even a whole `kWide` stack of derivative
costs. Add to reference, for ordinary low-order bounds. -/

omit [Climate] [Ladder] in
theorem wide_pose : kWide ≤ Station.nearLevel cfg := wide_rem

theorem Clear.ground {R : ℋ ℝ} {w : ℋ (ℝ → Source.Pose cfg)} (h : Clear R w (z 0))
    (σ : ChartWay) : ordinary.Drift kWide (σ.map w) z (fun _ => 1) 1 := by
  simpa using! (((h.low σ).lower (WithTop.coe_le_coe.mpr wide_pose)).drift.add Gauge.Drift.id)

theorem ref_low (z : ℋ (X 4)) : ordinary.Sym kWide ref z (fun _ => 1) 1 :=
  (wide_packed (still.chart z)).comp (x := z) (f := still.chart)
    ((Clear.base Modest.ri _).ground .fwd).fits_one

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℋ E} {f g : ℋ (E → F)} {R : ℋ ℝ}

omit [Climate]

theorem liquidate' (h : Modest R)
    (hf : K.g.Sym kWide f p (fun _ => R) (ε (b - 0.001))) :
    K.g.Sym kWide f p (fun _ => 1) (ε (b - 0.002)) :=
  (liquidate h wide_root hf).mono (by unfold ε; dominance only)

omit [Ladder] in
theorem via_close
    {k : ℕ∞} (hd : K.g.Sym k (f-g) p (fun _ => 1) (ε (0.60 - 0.002)))
    (hg : ordinary.Sym k g p (fun _ => 1) 1) :
    ordinary.Sym k f p (fun _ => 1) 1 := by
  simpa using! (hd.bank (s := 1) (by unfold ε; dominance only)).add hg
end

omit [Climate] [Ladder] in
theorem Base.modest (g : Base S x) : Modest S.R := Modest.of_spool g.ok

namespace Seat

variable (h : Seat S x)
include h

omit [Ladder] in
theorem continuous : Ev (ContinuousOn x.1.host (drum 100).wedge) := by
  have e : Ev (∀ y ∈ (drum 100).wedge, ContinuousAt x.1.host y) :=
    Ev.forall_iff.mpr fun y =>
      Ev.imp_iff.mpr fun m => ((h.host y).uc m).continuous
  exact e.mono fun g _ m => (g _ m).continuousWithinAt

omit [Climate] in
theorem clear : ClearAll S.R x.1.conf.pose := by
  refine ⟨fun t => ⟨h.modest, ?_⟩⟩
  exact ((h.near.frame t).fst).mono (by unfold salt ε; dominance only)

end Seat

theorem ref_continuous : Ev (Continuous ref) := by
  have e : Ev (∀ p, ContinuousAt ref p) :=
    Ev.forall_iff.mpr fun p => (ref_low p).uc.continuous
  exact e.mono fun g => continuous_iff_continuousAt.mpr g

namespace Passage

variable (h : Passage S b x y)
include h

theorem map (σ : ChartWay) (z : ℋ (X 4)) :
    K.g.Sym ⊤ (σ.map y.1.conf.pose - σ.map x.1.conf.pose) z (fun _ => S.R) (ε b) :=
  (h.seat'.clear.at_ (z 0)).change σ (h.seat.clear.at_ _) (h.step.frame _).fst

theorem low_map (σ : ChartWay) (z : ℋ (X 4)) :
    K.g.Sym kWide (σ.map y.1.conf.pose - σ.map x.1.conf.pose) z (fun _ => 1)
      (ε (b - 0.002)) :=
  liquidate' h.left.modest (((h.map σ z).lower le_top).mono (by unfold ε; dominance only))

theorem low_host (m : Ev (z ∈ (drum 100).wedge)) :
    K.g.Sym kWide (y.1.host - x.1.host) z (fun _ => 1) (ε (b - 0.002)) := by
  apply liquidate' h.left.modest
  exact Split.sym_low ⟨_, h.host⟩ (h.left.ok.good Climate.rim) m (WithTop.coe_le_coe.mpr wide_rem)
    ((Nat.cast_le.mpr wide_rem).trans rem_depth)

theorem low_part (m : Ev (z ∈ S.slow.zone)) :
    K.g.Sym kWide (y.2 - x.2) z (fun _ => 1) (ε (b - 0.002)) :=
  liquidate' h.left.modest (((h.host z).regular m).lower le_top)

/-- Difference estimate everywhere via CK extension of the difference.
`cones` for this wedge give us control even up to the faces; linearity
on continuous functions. The fixed extension scale (`rimDelta`)
costs nothing for `K.g`. -/
theorem low_full (z : ℋ (X 4)) :
    K.g.Sym kWide (full y.1 - full x.1) z (fun _ => 1) (ε (b - 0.002)) := by
  have e : Ev (full y.1 - full x.1 =
      ckExtend (drum 100).wedge Set.univ rimDelta rimDelta (y.1.host - x.1.host)) := by
    evt [cones, h.seat.continuous, h.seat'.continuous, ref_continuous] with c hx hy hr
    funext p
    have sub : ckReads (drum 100).wedge Set.univ rimDelta p ⊆ (drum 100).wedge :=
      fun _ m => interior_subset m.1
    rw [full, full, Pi.sub_apply, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub,
      ← c.ckExtend_sub ((hy.mono sub).sub hr.continuousOn)
        ((hx.mono sub).sub hr.continuousOn), sub_sub_sub_cancel_right]
  evrw [e]
  have price : K.g.Dom rimDelta⁻¹ 1 := by dominance only [Climate.rim.deltaMag]
  apply Gauge.sym_ckExtend cones price price
  · intro m j le
    have hz := h.low_host (z := z) (by evt [m, closed] with m c; rwa [c.closure_eq] at m)
    exact ((hz.uc.lower le).ev_nat).mono (fun v => v.ckAt _)
  · exact fun _ m => h.low_host (m.mono fun q => interior_subset q.1)

end Passage

namespace Seat

variable (h : Seat S x)
include h

theorem low_slots (t : ℋ ℝ) :
    ordinary.Sym kWide x.1.slots t (fun _ => 1) 1 := by
  have eq : Ev (stationary.1.slots = station.slots) := Climate.fw.slots
  apply via_close (liquidate' h.modest ((h.start.slots t).lower le_top))
  evrw [eq]
  exact (StationBounds.slots t).lower (WithTop.coe_le_coe.mpr wide_pose)

theorem low_part (m : Ev (z ∈ S.slow.zone)) :
    ordinary.Sym kWide x.2 z (fun _ => 1) 1 := by
  apply via_close (h.start.low_part m)
  exact (Climate.fw.part_low z).lower (WithTop.coe_le_coe.mpr (by unfold kWide; omega))

theorem low_full (z : ℋ (X 4)) :
    ordinary.Sym kWide (full x.1) z (fun _ => 1) 1 := by
  apply via_close (h.start.low_full z)
  change ordinary.Sym _ (full still) _ _ _
  evrw [full_stationary]
  exact ref_low _

theorem low_back (z : ℋ (X 4)) :
    ordinary.Drift kWide x.1.back z (fun _ => 1) 1 :=
  (h.clear.at_ _).ground .back

/-- Thus ordinary global bounds on ambient extension. -/
theorem low_global (z : ℋ (X 4)) :
    ordinary.Sym kWide (globalHost x.1) z (fun _ => 1) 1 :=
  (h.low_full _).comp (h.low_back z).fits_one

theorem ext : Ev (Set.EqOn (globalHost x.1 ∘ x.1.chart) x.1.host (drum 100).wedge) := by
  evt [full_agree, h.clear.left] with e l
  intro p m
  have a : x.1.back (x.1.chart p) = p := l _
  exact (congrArg (full x.1) a).trans (e _ m)

omit [Ladder] in
theorem per : Ev (x.1.Periodic → Cyl.Periodic (globalHost x.1) Δ) := by
  evt [h.fixed, h.proper.periodic, full_period] with e per a
  rw [e] at per
  intro h p
  have eq : x.1.back (p + X.cons Δ 0) = x.1.back p + X.cons Δ 0 :=
    shift_echo .back (pose_periodic h) p
  exact (congrArg (full x.1) eq).trans (a _ (per h).2.1 _)

theorem bay_germ (i : Ev (x.1.back z ∈ interior (drum 100).wedge)) :
    Ev (globalHost x.1 =ᶠ[𝓝 z] x.1.lab) := by
  evt [full_agree, i, (h.low_back z).uc.continuous] with e m c
  have ev : ∀ᶠ y in 𝓝 z, x.1.back y ∈ (drum 100).wedge :=
    c.eventually (mem_interior_iff_mem_nhds.mp m)
  exact ev.mono (fun y ym => e _ ym)

theorem global_germ (hz : Sky z) :
    Ev (globalHost x.1 =ᶠ[𝓝 z] x.1.lab) :=
  h.bay_germ (hz.inland (h.clear.at_ _)).mem

theorem high_global (hz : Sky z) :
    K.g.Sym ⊤ (globalHost x.1) z (fun _ => S.R) 1 :=
  (h.sky_lab hz).congr (h.global_germ hz)

end Seat

theorem Passage.high_global (h : Passage S b x y) (hz : Sky z) :
    K.g.Sym ⊤ (globalHost y.1 - globalHost x.1) z (fun _ => S.R) (ε (b - 0.001)) := by
  apply (h.lab_diff hz).congr
  evt [h.seat.global_germ hz, h.seat'.global_germ hz] with e f
  exact f.sub e

/-- Difference estimate in lab. Change `full` and change the chart;
for the latter we have a spare derivative. -/
theorem Passage.low_global (h : Passage S b x y) (z : ℋ (X 4)) :
    K.g.Sym kPage (globalHost y.1 - globalHost x.1) z (fun _ => 1) (ε (b - 0.002)) := by
  have le : (kPage : ℕ∞) ≤ kWide := WithTop.coe_le_coe.mpr page_le
  have dx : K.g.Sym kPage (fun p => y.1.back p - x.1.back p)
      z (fun _ => 1) (ε (b - 0.002)) :=
    (h.low_map .back z).lower le
  have i := dx.comp_sub_one
    ((h.seat'.low_back z).lower le).of_ordinary
    ((h.seat.low_back z).lower le).of_ordinary (g := full x.1)
    (fun p _ => by
      rw [← Nat.cast_add_one, page_wide]
      exact (h.seat.low_full p).drift.of_ordinary)
  have j := ((h.low_full _).comp (h.seat'.low_back z).of_ordinary.fits_one).lower le
  apply (j.add i).congr
  evt []
  exact Eventually.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm

theorem Seat.low_close (h : Seat S x) (z : ℋ (X 4)) :
    K.g.Sym kPage (globalHost x.1 - pack ∘ stationI) z (fun _ => 1)
      (ε (0.60 - 0.002)) := by
  evrw [← global_stationary]
  exact h.start.low_global z

/-! ## Transferring the slot equations -/

namespace Seat

variable (h : Seat S x)
include h

/-- Under the cusp, including axis: finite jets agree with regular part.
Use value agreement and density of interior. -/
theorem under (hw : Ev (x.1.back z ∈ S.slow.under)) :
    Ev (JEq z kWide (globalHost x.1) (x.2 ∘ x.1.back)) := by
  have s := h.ok.good Climate.rim
  have r := ((h.host (x.1.back z)).regular (hw.mono fun m => m.1)).uc.lower
    (show (kWide : ℕ∞) ≤ ⊤ from le_top)
  evt [full_agree, s.under_dense, s.under_wedge, hw, h.host.agrees, r.ev_nat,
    (h.low_full (x.1.back z)).uc.ev_nat, (h.low_back z).uc.ev_nat]
    with e dense sub m a rh rf rb
  exact (JEq.of_closure rf rh (closure_mono (interior_mono
    (show S.slow.under ⊆ _ from fun _ hp => (e _ (sub hp)).trans (a hp))) (dense m))).pre rb

omit [Ladder] in
theorem reg : Ev (∀ p ∈ S.slow.zone, Temporal (tensor x.2 p)) := by
  evrw [← h.part_fixed]
  exact h.plot.direct.regular

theorem axis_mem (t : ℋ ℝ) :
    Ev (x.1.back (x.1.conf.pose t |>.event t) ∈ S.slow.under) := by
  evt [h.clear.left, (h.ok.good Climate.rim).under_axis] with e a
  change x.1.back (x.1.chart (X.cons t focus)) ∈ _
  exact (show x.1.back (x.1.chart (X.cons t focus)) = _ from e _).symm ▸ a t

end Seat

omit [Ladder] in
theorem data_reg (m : Ev (z ∈ Cyl.tube 1)) (k : ℕ) :
    Ev (CAt k (station.law .inner).base.data z) := by
  evt [m, Climate.valid, ((StationBounds.aux .inner z m).uc.lower
    (show ((k+1:ℕ):ℕ∞) ≤ ⊤ from le_top)).ev_nat] with m v a
  have r := v.smooth .inner
  refine Frozen.data_cAt ?_ ?_ ((r.f _ m).lower le_top)
  · exact_mod_cast a
  · change CAt k (fun y => _ * Real.exp (2 * (station.par .inner).ell y)) z
    have ez : CAt k (station.par .inner).ell z := (r.ell _ m).lower le_top
    exact (CAt.const _).mul (((CAt.const _).mul ez).exp)

omit [Climate] in
theorem wide_arity : 20 * cfg.D ≤ kWide := by
  unfold kWide; change 20 * srcDepth ≤ _
  have : 60 * srcDepth ≤ root := by price only
  omega

omit [Climate] in
theorem wide_skew : cfg.N + 1 ≤ kWide := by
  have : 3 * (Epoch.num alpha_stage + 1) ≤ root := by price only
  change Epoch.num alpha_stage + 1 ≤ root / 3
  omega

/-- Exact velocities for slots; skew identity, expressed using the whole metric `G`. -/
structure Track [Cur] (x : Draft) (G : TenF) (t : ℝ) : Prop where
  slots : HasDerivAt x.slots
    (Source.velocity (station.law .inner).base G rates t (x.slots t)) t
  skew_zero : skew cfg rates (fun a => pullMetric x.chart (tensor G) (X.cons t a)) = 0

omit [Climate] [Ladder] in
theorem frame_of_slots [Cur] {x : Draft} {G : TenF} {t : ℝ}
    (h : HasDerivAt x.slots
      (Source.velocity (station.law .inner).base G rates t (x.slots t)) t) :
    HasDerivAt x.frame (Source.frameVel (tensor G) rates t (x.frame t)) t :=
  h.fst

/-- Kinematics using the extended host, by axis agreement.
Skew deduced from frame velocities so we don't need spatial-neighborhood
agreement here. -/
theorem Seat.global_track (h : Seat S x) (t : ℋ ℝ) :
    Ev (Track x.1 (globalHost x.1) t) := by
  let z : ℋ (X 4) := (x.1.slots t).pose.event t
  have m : Ev (x.1.back z ∈ S.slow.under) := h.axis_mem t
  have mz : Ev (z ∈ Cyl.tube 1) :=
    (h.clear.valid).mono fun v => le_trans ((v t).event_mem t) (by norm_num : (0.3:ℝ) ≤ 1)
  evt [h.tracks, h.under m, m, h.reg, data_reg mz cfg.arity,
    (h.tiny.frame t).uc.ev_one le_top] with a j m rg data r
  have v := (a t).1
  have tt : Temporal (tensor (x.2 ∘ x.1.back) z) := rg _ m.1
  have tg : Temporal (tensor (globalHost x.1) z) := by
    change Temporal (unpack (globalHost x.1 z))
    rw [j.value]; exact tt
  have le : (cfg.arity : ℕ∞) ≤ kWide := WithTop.coe_le_coe.mpr wide_arity
  have same : Source.velocity (station.law .inner).base (globalHost x.1) rates t (x.1.slots t)
      = Source.velocity (station.law .inner).base (x.2 ∘ x.1.back) rates t (x.1.slots t) := by
    rw [Source.velocity_eq, Source.velocity_eq, j.tape le]
    · exact ⟨Climate.rate, v, tt, j.right.lower le, data⟩
    · exact ⟨Climate.rate, v, tg, j.left.lower le, data⟩
  have slot := same.symm ▸ (a t).2.1
  have low : (cfg.N : ℕ∞)+1 ≤ kWide := by exact_mod_cast wide_skew
  exact ⟨slot, skew_of_frame r v (tensor_temporalAt (j.left.lower low) tg)
    (frame_of_slots slot)⟩

/-! ## Compactness and uniformity -/

theorem Seat.slots_safe (h : Seat S x) (t : ℋ ℝ) :
    ordinary.Safe {s : Source.Slots cfg | s.Valid} (x.1.slots t) := by
  have low := h.low_slots t
  have fr := (h.clear.at_ t).safe.prod low.fst.snd.val.safe_univ_ord
  exact (fr.prod low.snd.val.safe_univ_ord).mono (fun _ m => m.1.1)

theorem Seat.compact (h : Seat S x) :
    ∃ K : Set (Source.Frame cfg), IsCompact K ∧ K ⊆ {z | z.Valid} ∧ Ev (∀ t, x.1.frame t ∈ K) := by
  apply uniform_compact_range (Source.Pose.isOpen_valid.preimage continuous_fst)
  intro t
  obtain ⟨s, v, c⟩ := (h.slots_safe t).exists_cv
  exact ⟨s.1, v, c.post continuousAt_fst⟩

omit [Ladder] in
theorem Seat.temporal (h : Seat S x) :
    ∃ C : ℝ, Ev (∀ z, x.1.back z ∈ S.slow.zone →
      let g := tensor (x.2 ∘ x.1.back) z
      Temporal g ∧ temporalSize g ≤ C) := by
  have bd (p : ℋ (X 4)) (m : Ev (p ∈ S.slow.zone)) :
      ordinary.Dom (temporalSize (tensor x.2 p)) 1 := by
    evrw [← h.part_fixed]
    exact h.plot.direct.temporalSize p m
  obtain ⟨C, -, e⟩ := Gauge.Dom.uniform_ordinary_one (p := fun p => p ∈ S.slow.zone)
    (x := fun p => temporalSize (tensor x.2 p)) bd
  refine ⟨C, ?_⟩
  evt [e, h.reg] with e r
  exact fun z m => ⟨r _ m, (le_abs_self _).trans (e _ m)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
