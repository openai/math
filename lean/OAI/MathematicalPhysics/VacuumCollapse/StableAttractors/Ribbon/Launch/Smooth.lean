module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

/-!
# Local regularity of ruling trajectories

Internal to `Traj`, shared by `Geometry` and the low and high estimates.

* `Fiber`, `Seam`: master-ODE coefficients and seam data via smooth
  algebra on finite-jet fibers.
* `Runs.plot`, `plot_B`: smooth dependence on a plot in the master region.
* `Deep.plot`: similarly in the early region via `Ray`.

A plot here is a parameterized family; we use joint smoothness in
plot and other variables. We recover regularity without parameters
by specializing to constant plots.

We use `(term :)` to block expected-type propagation around function
compositions (like writing `have := term`, then `exact this`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch

set_option autoImplicit false

open Ray (Phase)
open Set Filter Topology Function

open scoped Accelerate

/-! ## The master vector field and transport coefficient

Isolate the smooth expressions on a finite jet fiber. Useful also
for boundedness of the coefficient jets in the hyperreal argument.
-/

variable {L : Launch} {k : ℕ∞} {x : X 4} {z : Phase 4}

def scale (x : X 4) : ℝ := Real.exp (-2 * x 0)

lemma scale_reg : CAt k scale x := by unfold CAt scale; fun_prop

lemma A_eq : L.A z = -(conn L.g z.1 (L.vel z)).clm :=
  congrArg Neg.neg (conn L.g z.1 (L.vel z)).clm.fderiv

namespace Fiber
open scoped Est

abbrev Input := Phase 4 × (Mat 4 × (Fin 4 → Mat 4)) × X 4

def data (L : Launch) (z : Phase 4) : Input :=
  (z, (L.G z.1, fun i => pd i L.G z.1), L.T z.1)

def speed (q : Input) : ℝ :=
  q.2.2 ⬝ᵥ q.2.1.1.inv.mv q.1.2

def velocity (q : Input) : X 4 :=
  (speed q)⁻¹ • q.2.1.1.inv.mv q.1.2

def gamma (d : Mat 4 × (Fin 4 → Mat 4)) (v : X 4) : Mat 4 :=
  fun i j => ∑ a, (∑ l, d.1.inv i l * (d.2 a j l + d.2 j a l - d.2 l a j) / 2) * v a

def field (q : Input) : Phase 4 :=
  (velocity q, (gamma q.2.1 (velocity q)).tp.mv q.1.2)

def phys (q : Input) : Mat 4 × (Fin 4 → Mat 4) :=
  (scale q.1.1 • q.2.1.1,
    fun i => pd i scale q.1.1 • q.2.1.1 + scale q.1.1 • q.2.1.2 i)

def coeff (q : Input) : X 4 →L[ℝ] X 4 :=
  -(gamma (phys q) (velocity q)).clm

lemma speed_data : speed (data L z) = L.rate z := rfl
lemma field_data : field (data L z) = L.vf z := rfl

lemma coeff_data (h : CAt 1 L.G z.1) : coeff (data L z) = L.A z := by
  have hp : phys (data L z) = (L.g z.1, fun i => pd i L.g z.1) := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact (pd_smul i (scale_reg (k := 1)).diff1 h.diff1).symm
  unfold coeff
  rw [hp, A_eq]
  rfl

structure Good (q : Input) : Prop where
  det : q.2.1.1.det ≠ 0
  speed : 0 < speed q

variable {q : Input}

lemma good_data (h : L.Ready z) : Good (data L z) := ⟨h.metric.det, h.rate⟩

lemma speed_reg (h : q.2.1.1.det ≠ 0) : CAt ⊤ speed q := by
  unfold speed
  est

lemma velocity_reg (h : Good q) : CAt ⊤ velocity q :=
  ((speed_reg h.det).inv h.speed.ne').smul
    (CAt.mv (CAt.matInv contDiffAt_snd.fst.fst h.det) contDiffAt_fst.snd)

lemma gamma_reg {d : Mat 4 × (Fin 4 → Mat 4)} {v} (h : d.1.det ≠ 0) :
    CAt ⊤ (uncurry gamma) (d, v) := by unfold uncurry gamma; est

lemma field_reg (h : Good q) : CAt ⊤ field q := by
  have hg := (gamma_reg h.det).comp q (contDiffAt_snd.fst.prodMk (velocity_reg h))
  exact (velocity_reg h).prodMk (CAt.mv (CAt.tp hg) contDiffAt_fst.snd)

lemma phys_reg : CAt ⊤ phys q := by
  have hx : CAt ⊤ (fun q => q.1.1) q := contDiffAt_fst.fst
  refine (ContDiffAt.smul (scale_reg.chain hx) contDiffAt_snd.fst.fst).prodMk
    (contDiffAt_pi.mpr fun i => ?_)
  exact ((CAt.chain (scale_reg.pd i le_top) hx).smul contDiffAt_snd.fst.fst).add
    ((scale_reg.chain hx).smul (contDiffAt_pi.mp contDiffAt_snd.fst.snd i))

lemma coeff_reg (h : Good q) : CAt ⊤ coeff q := by
  have hd : (phys q).1.det ≠ 0 := by
    simp only [phys, Mat.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') h.det
  have hg := (gamma_reg hd).comp q (phys_reg.prodMk (velocity_reg h))
  exact ((Mat.clmEquiv.contDiff.contDiffAt.comp q hg).neg :)

end Fiber

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {M : P → Launch}

/-- Germ of a regular master vector field on a plot. -/
structure MasterReg (k : ℕ∞) (M : P → Launch) (p : P) (z : Phase 4) : Prop where
  order : 2 ≤ k
  ready : (M p).Ready z
  metric : CAt (k+1) (fun q => (M q.1).G q.2) (p, z.1)
  clock : CAt k (fun q => (M q.1).T q.2) (p, z.1)
  symm : ∀ᶠ q in 𝓝 (p, z.1), ((M q.1).G q.2).Symm

lemma Ready.master (h : L.Ready z) (p : P) : MasterReg 2 (fun _ => L) p z := by
  have ht : Tendsto Prod.snd (𝓝 (p, z.1)) (𝓝 z.1) := continuousAt_snd
  have hg := h.metric.reg.comp (p, z.1) contDiffAt_snd
  have hc := h.clock.comp (p, z.1) contDiffAt_snd
  have hs := ht.eventually h.metric.symm
  exact ⟨le_rfl, h, hg, hc, hs⟩

namespace MasterReg

variable (h : MasterReg k M p z)
include h

lemma data : CAt k (fun q => Fiber.data (M q.1) q.2) (p, z) := by
  have hg := h.metric.lower (show k ≤ k+1 by simp)
  have hg' := CAt.pi_iff.mpr (fun i => h.metric.pd_snd i le_rfl)
  have hh := ((hg.prodMk hg').prodMk h.clock).comp (p, z)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact contDiffAt_snd.prodMk hh

lemma rate : CAt k (fun q => (M q.1).rate q.2) (p, z) :=
  (((Fiber.speed_reg (Fiber.good_data h.ready).det).lower le_top).comp (p, z) h.data :)

lemma vf : CAt k (fun q => (M q.1).vf q.2) (p, z) :=
  (((Fiber.field_reg (Fiber.good_data h.ready)).lower le_top).comp (p, z) h.data :)

lemma eventually : ∀ᶠ q in 𝓝 (p, z), (M q.1).Ready q.2 := by
  have hr : ∀ᶠ q in 𝓝 (p, z), 0 < (M q.1).rate q.2 :=
    h.rate.continuousAt.eventually (lt_mem_nhds h.ready.rate)
  have ht : Tendsto (fun q => (q.1, q.2.1)) (𝓝 (p, z)) (𝓝 (p, z.1)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  have ho := (h.metric.continuousAt.prodMk h.clock.continuousAt).eventually
    h.ready.oriented.eventually
  have hg := h.metric.lower (show 3 ≤ k+1 from add_le_add_left h.order 1)
  filter_upwards [hr, ht.eventually ho, ht.eventually (hg.ev (by decide)),
    ht.eventually ((h.clock.lower h.order).ev (by decide)),
    ht.eventually (eventually_eventually_nhds.mpr h.symm)] with ⟨q, w⟩ hr' ho' hg' hc' hs
  have hi : Tendsto (fun x => (q, x)) (𝓝 w.1) (𝓝 (q, w.1)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hs' := hi.eventually hs
  have ho'' := ho' hs.self_of_nhds
  exact ⟨⟨CAt.right hg', hs', ho''.isMetric.det⟩, ho'', CAt.right hc', hr'⟩

lemma coeff : CAt k (fun q => (M q.1).A q.2) (p, z) := by
  have hd := ((Fiber.coeff_reg (Fiber.good_data h.ready)).lower le_top).comp (p, z) h.data
  apply CAt.congr hd
  filter_upwards [h.eventually] with q hq
  exact (Fiber.coeff_data (hq.metric.reg.lower (by decide))).symm

end MasterReg

lemma Ready.coeff (h : L.Ready z) : CAt 2 L.A z :=
  ((h.master (0 : ℝ)).coeff.right :)

lemma Ready.regular (h : L.Ready z) (t : ℝ) : Ode.Regular (fun _ => L.vf) t z :=
  Ode.regular_of_contDiffAt ((h.master t).vf) (by simp)

/-! ## Running in master -/

variable {s t a : ℝ} {w : Phase 3}

namespace Runs

lemma restrict (h : L.Runs s w) (ht : t ∈ uIcc L.lo s) : L.Runs t w :=
  ⟨h.chart, h.nz, h.flows.mono ht, fun _ hu => h.ready _ (uIcc_subset_uIcc_left ht hu)⟩

lemma between (ha : L.Runs a w) (hs : L.Runs s w) (ht : t ∈ uIcc a s) : L.Runs t w := by
  rcases uIcc_subset_uIcc_union_uIcc (b := L.lo) ht with h | h
  · exact ha.restrict (by rwa [uIcc_comm])
  · exact hs.restrict h

lemma extend (ha : L.Runs a w)
    (hf : Ode.Flows (fun _ => L.vf) a s (L.state a w))
    (hr : ∀ t ∈ uIcc a s, L.Ready (Ode.flow (fun _ => L.vf) a t (L.state a w))) :
    L.Runs s w := by
  refine ⟨ha.chart, ha.nz, ha.flows.trans hf, fun t ht => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := a) ht with h | h
  · exact ha.ready _ h
  · unfold state
    rw [← ha.flows.flow_trans (hf.mono h)]
    exact hr _ h

lemma from_eq (ha : L.Runs a w) (hs : L.Runs s w) :
    Ode.flow (fun _ => L.vf) a s (L.state a w) = L.state s w :=
  ha.flows.flow_change hs.flows

end Runs

/-- Tube lemma for a fixed initial time and a varying endpoint;
no assumption on their order. -/
lemma tube {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {p : P} {w : Y} {R : P × ℝ × Y → Prop}
    (h : ∀ t ∈ uIcc a s, ∀ᶠ q in 𝓝 (p, t, w), R q) :
    ∀ᶠ q in 𝓝 (p, s, w), ∀ t ∈ uIcc a q.2.1, R (q.1, t, q.2.2) := by
  apply Ray.eventually_uIcc continuousAt_const continuousAt_snd.fst
  intro t ht
  have hm : Tendsto (fun z => (z.1.1, z.2, z.1.2.2))
      (𝓝 ((p, s, w), t)) (𝓝 (p, t, w)) :=
    continuousAt_fst.fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_fst.snd.snd)
  exact (hm.eventually (h t ht) :)

/-- Master leg `a` to `s`. Run at base point; smooth start in parameters;
regular geometry along leg. Gives persistence with smooth dependence.
We restart at `a`: in particular previous time may be taken care of
in the early chart. -/
lemma Runs.plot [CompleteSpace P] (hs : (M p).Runs s w)
    (ha : ∀ᶠ q in 𝓝 (p, w), (M q.1).Runs a q.2)
    (hx : CAt k (fun q => (M q.1).state a q.2) (p, w))
    (hr : ∀ t ∈ uIcc a s, MasterReg k M p ((M p).state t w)) :
    (∀ᶠ q in 𝓝 (p, s, w), (M q.1).Runs q.2.1 q.2.2) ∧
    CAt k (fun q => (M q.1).state q.2.1 q.2.2) (p, s, w) := by
  let v (q : P) (_ : ℝ) := (M q).vf
  let y (z : P × ℝ × Phase 3) := Ode.flow (v z.1) a z.2.1 ((M z.1).state a z.2.2)
  have ha' := ha.self_of_nhds
  have hf : Ode.Flows (v p) a s ((M p).state a w) := ha'.flows.change hs.flows
  have hry (t) (ht : t ∈ uIcc a s) : MasterReg k M p (y (p, t, w)) := by
    have he : y (p, t, w) = (M p).state t w := ha'.from_eq (ha'.between hs ht)
    rw [he]
    exact hr t ht
  -- Nearby IVPs persist smoothly in parameters.
  have hp (t) (ht : t ∈ uIcc a s) : CAt k y (p, t, w) ∧ ∀ᶠ z in 𝓝 (p, t, w),
      Ode.Flows (v z.1) a z.2.1 ((M z.1).state a z.2.2) := by
    have hk := (hr t ht).order
    obtain ⟨h₁, h₂⟩ := Ode.contDiffAt_flow_param (v := v)
      (show (1 : ℕ∞) ≤ k from le_trans (by decide) hk) (hf.mono ht) fun r hr' =>
        ((hry r (uIcc_subset_uIcc_left ht hr')).vf.comp (p, r, y (p, r, w))
          (contDiffAt_fst.prodMk contDiffAt_snd.snd) :)
    have hx' := hx.comp (p, t, w) (contDiffAt_fst.prodMk contDiffAt_snd.snd)
    have hc := contDiffAt_fst.prodMk
      ((contDiffAt_const (c := a)).prodMk (contDiffAt_snd.fst.prodMk hx'))
    have h₃ := h₁.comp (p, t, w) hc
    have h₄ := hc.continuousAt.eventually h₂
    exact ⟨h₃, h₄⟩
  -- And are ready throughout, so the nearby trajectories run to the end.
  have htu := tube (R := fun z => (M z.1).Ready (y z)) (a := a) (s := s)
    (p := p) (w := w) fun t ht =>
      ((continuousAt_fst.prodMk (hp t ht).1.continuousAt).eventually
        (hry t ht).eventually :)
  have hm : Tendsto (fun z => (z.1, z.2.2)) (𝓝 (p, s, w)) (𝓝 (p, w)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  obtain ⟨hy, he⟩ := hp s right_mem_uIcc
  have hg : ∀ᶠ q in 𝓝 (p, s, w), (M q.1).Runs q.2.1 q.2.2 := by
    filter_upwards [hm.eventually ha, he, htu] with z ha'' he' htu'
    exact ha''.extend he' htu'
  refine ⟨hg, hy.congr ?_⟩
  filter_upwards [hm.eventually ha, hg] with z ha'' hg'
  exact (ha''.from_eq hg').symm

lemma plot_B (hm : CAt k (fun q => (M q).mid) p)
    (hr : ∀ t ∈ uIcc (M p).mid s, MasterReg k M p ((M p).state t w))
    (hs : ∀ t ∈ uIcc (M p).mid s, CAt k (fun q => (M q.1).state q.2.1 q.2.2) (p, t, w)) :
    CAt k (fun q => (M q.1).B q.2.1 q.2.2) (p, s, w) := by
  let c (z : P × Phase 3) (r : ℝ) := (M z.1).A ((M z.1).state r z.2)
  have hc (t) (ht : t ∈ uIcc (M p).mid s) : CAt k (uncurry c) ((p, w), t) := by
    have h₁ := (hs t ht).comp ((p, w), t)
      (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd))
    exact ((hr t ht).coeff.comp ((p, w), t) (contDiffAt_fst.fst.prodMk h₁) :)
  have hp := Ode.contDiffAt_prop_param hc
  exact (hp.comp (p, s, w) ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk
    ((hm.comp (p, s, w) contDiffAt_fst).prodMk contDiffAt_snd.fst)) :)

/-! ## Early chart -/

namespace Chart

lemma row (h : L.Chart x) : jac L.C x 0 = dtCov :=
  jac_time_row (h.smooth.diff (by decide)) h.time

lemma pullback (h : L.Chart x) : TemporalAt 3 L.moving x :=
  .of_metricAt (h.metric.metricAt.pull h.smooth h.det) (h.metric.temporal.pull_time h.det h.row)

lemma good (h : L.Chart (Ray.event t w)) (hw : w.2 ≠ 0) :
    Ray.Good L.moving 0 t w :=
  ⟨h.pullback.of_le (by decide), contDiffAt_const,
    (Ray.radicand_zero_pos h.pullback.temporal).mpr hw⟩

lemma eventually (h : L.Chart x) : ∀ᶠ y in 𝓝 x, L.Chart y := by
  have hm := h.smooth.continuousAt
  filter_upwards [h.smooth.ev (by decide), ev_jac_det (h.smooth.lower (by decide)) h.det,
    eventually_eventually_nhds.mpr h.time, hm.eventually (h.metric.eventually (by decide)),
    hm.eventually (eventually_eventually_nhds.mpr h.clock)] with y hs hd ht hg hc
  exact ⟨hs, hd, ht, hg, hc⟩

end Chart

namespace Seam

/-- Data to convert the momentum. -/
abbrev Input := Mat 4 × Mat 4 × X 3

def data (L : Launch) (t : ℝ) (w : Phase 3) : Input :=
  let x := Ray.event t w
  (jac L.C x, L.G (L.C x), w.2)

def cov (q : Input) : X 4 :=
  q.1.inv.tp.mv (Ray.cov (q.2.1.pull q.1) 0 q.2.2)

lemma cov_data : cov (data L t w) = (L.push t w).2 := rfl

variable {q : Input}

lemma reg (hd : q.1.det ≠ 0) (ht : Temporal (q.2.1.pull q.1)) (hn : q.2.2 ≠ 0) : CAt ⊤ cov q := by
  have hp := Ray.cov_reg ht ((Ray.radicand_zero_pos ht).mpr hn)
  have hg : CAt ⊤ (fun q => q.2.1.pull q.1) q :=
    CAt.pull contDiffAt_snd.fst contDiffAt_fst
  have hc := hp.comp q (hg.prodMk ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_snd.snd))
  exact CAt.mv (CAt.tp (CAt.matInv contDiffAt_fst hd)) hc

end Seam

/-- Germ of a regular early chart on a plot. -/
structure ChartReg (k : ℕ∞) (M : P → Launch) (p : P) (x : X 4) : Prop where
  chart : ∀ᶠ q in 𝓝 (p, x), (M q.1).Chart q.2
  coord : CAt (k+1+1) (fun q => (M q.1).C q.2) (p, x)
  metric : CAt (k+1) (fun q => (M q.1).G q.2) (p, (M p).C x)

lemma Chart.reg (h : L.Chart x) (p : P) : ChartReg 2 (fun _ => L) p x := by
  have hc := h.smooth.comp (p, x) contDiffAt_snd
  have hg := h.metric.smooth.comp (p, L.C x) contDiffAt_snd
  have ht : Tendsto Prod.snd (𝓝 (p, x)) (𝓝 x) := continuousAt_snd
  have he := ht.eventually h.eventually
  exact ⟨he, hc, hg⟩

namespace ChartReg

lemma matrix (h : ChartReg k M p x) : CAt (k+1) (fun q => jac (M q.1).C q.2) (p, x) :=
  (Mat.clmEquiv.symm.contDiff.contDiffAt.comp (p, x) (h.coord.fderiv_snd le_rfl) :)

lemma composed (h : ChartReg k M p x) :
    CAt (k+1) (fun q => (M q.1).G ((M q.1).C q.2)) (p, x) :=
  (h.metric.comp (p, x) (contDiffAt_fst.prodMk (h.coord.lower (by simp))) :)

lemma moving (h : ChartReg k M p x) :
    CAt (k+1) (fun q => (M q.1).moving q.2) (p, x) :=
  CAt.pull h.composed h.matrix

lemma push (h : ChartReg k M p (Ray.event t w)) (hw : w.2 ≠ 0) :
    CAt k (fun q => (M q.1).push q.2.1 q.2.2) (p, t, w) := by
  have he := ((Ray.event_reg t w).lower (show k+1 ≤ ⊤ from le_top)).comp (p, t, w) contDiffAt_snd
  have hi := contDiffAt_fst.prodMk he
  have hd : CAt (k+1) (fun q => Seam.data (M q.1) q.2.1 q.2.2) (p, t, w) :=
    ((h.matrix.comp (p, t, w) hi).prodMk
      ((h.composed.comp (p, t, w) hi).prodMk contDiffAt_snd.snd.snd) :)
  have hc := h.chart.self_of_nhds
  have hs := Seam.reg (q := Seam.data (M p) t w) hc.det hc.pullback.temporal hw
  have hh := ((h.coord.lower (by simp)).comp (p, t, w) hi).prodMk
    ((hs.lower le_top).comp (p, t, w) hd)
  exact CAt.lower hh (by simp)

end ChartReg

/-- Early leg. Persistence and smooth dependence in the comoving chart. -/
lemma Deep.plot [CompleteSpace P] (hs : (M p).Deep s w) (hk : 1 ≤ k)
    (hl : ∀ᶠ q in 𝓝 p, (M q).lo = (M p).lo)
    (hr : ∀ t ∈ uIcc (M p).lo s, ChartReg k M p (Ray.event t ((M p).Z t w))) :
    (∀ᶠ q in 𝓝 (p, s, w), (M q.1).Deep q.2.1 q.2.2) ∧
    CAt k (fun q => (M q.1).Z q.2.1 q.2.2) (p, s, w) := by
  let G (p) := (M p).moving
  have hc : CAt k (fun q => (M q).lo) p := CAt.congr contDiffAt_const hl
  have hi (t : ℝ) : CAt k (fun q => (q.1, (M q.1).lo, q.2)) (p, t, w) :=
    contDiffAt_fst.prodMk ((hc.comp (p, t, w) contDiffAt_fst).prodMk contDiffAt_snd)
  have hz (t) (ht : t ∈ uIcc (M p).lo s) :
      CAt k (fun q => (M q.1).Z q.2.1 q.2.2) (p, t, w) := by
    have hv := Ray.flow_reg_param (G := G) (μ := fun _ => 0) hk (hs.flows.mono ht)
      (fun r hu => (hr r (uIcc_subset_uIcc_left ht hu)).moving)
      (fun _ _ => contDiffAt_const)
    exact (hv.comp (p, t, w) (hi t) :)
  have hf := Ray.eventually_flows (G' := G) (μ' := fun _ => 0) hs.flows
    (fun r hu => joint_of_contDiffAt ((hr r hu).moving.lower (add_le_add_left hk 1)))
    (fun _ _ => joint_of_contDiffAt contDiffAt_const)
    (fun r hu => (hr r hu).chart.mono fun _ h => h.pullback.metricAt.symm.self_of_nhds)
  have htube := tube (p := p) (a := (M p).lo) (s := s) (w := w)
    (R := fun q => (M q.1).Chart (Ray.event q.2.1 ((M q.1).Z q.2.1 q.2.2)))
    fun t ht => by
      have hv := Ray.tendsto_event continuousAt_snd.fst (hz t ht).continuousAt
      exact ((continuousAt_fst.prodMk_nhds hv).eventually (hr t ht).chart :)
  refine ⟨?_, hz s right_mem_uIcc⟩
  filter_upwards [(hi s).continuousAt.eventually hf, htube,
    (continuousAt_fst (p := (p, s, w))).eventually hl] with q h₁ h₂ h₃
  refine ⟨h₁, ?_⟩
  rw [h₃]
  exact h₂

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch
