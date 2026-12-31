module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusBoothSweep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth.BoothPlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ThroughAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Estimates and identities on plotted readings

[V] K. We gather the standing hypotheses
on a formal scroll in `Console`. First, uniform symbolic estimates
jointly with the dial settings: in particular on the plotted lab
settings and plotted ports. Then isolation of the centered
oscillations (blips and hiss) on sensor patches, proving
nonvanishing lab phase gradient there wherever active. Sampling
them gives `QuietTest` inputs for the channels: we prove this
directly by IBP, with a vector field built from angular primitives.
Finally the Taylor estimates and comparison with a series receipt.
The actual sampling identity and passage to actual ports are treated
separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Focus.Booth
open scoped Dominance

open scoped Accelerate FastAdditive

open Aug

open ER Veil
open Source (Config Slots)

open Set Filter Topology

variable {c : Config}
variable {j : Job c} {v : j.Venue}

open Gauge

variable {K : Scale} {s : ℋ (Scroll c)}
variable {x : ℋ Pt} {e : ℋ Plane}

structure Console (v : j.Venue) (K : Scale) (s : ℋ (Scroll c)) : Prop where
  base : Base j
  sound : v.Sound
  packed : Scroll.Packed v K s

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.unit_smul
    {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Gauge} {f : ℋ (E → ℝ)} {g : ℋ (E → F)} {x : ℋ E}
    {c : ℋ (I → ℝ)} {b : ℋ ℝ} {k : ℕ∞} {m : Mask I}
    (hf : P.Sym k f x c 1 m) (hg : P.Sym k g x c b m) :
    P.Sym k (fun y => f y • g y) x c b m := by
  simpa using hf.smul hg

private lemma unitJet (K : Scale) {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E I] (x : ℋ E) :
    K.g.Drift ⊤ (fun y => y) x 1 1 :=
  .id

/-! ## Estimates at infinitesimal dial settings -/

namespace Console

variable (h : Console v K s)
include h

lemma slots : SlotJoint j K.g (fun d => (s.eval d).slots) where
  base := h.base
  center := h.packed.neat.mono fun hn => (Book.eval_origin _).trans (Neat.shape hn)
  sym he t := h.packed.slots_est he.unit t

variable [c.Ready]

lemma origin_g : Ev ((s.eval 0).g = j.base.g) := by
  evt [h.packed.neat] with hn
  change (sample s Target.zero 0).g = _
  rw [Neat.origin hn]
  exact h.base.cancel

variable (he : Fine K.g e) (hx : Ev (x ∈ patch j))
include he hx

lemma rig : Rig K.g e x (fun d => (s.eval d).psi) := by
  obtain ⟨_, _, _, hs⟩ := h.base.sweep_patch hx
  exact h.slots.rig false he hs

lemma site : ∃ n, ∃ p ∈ interior v.exterior, Sweep j n ((s.eval e).psi x) p := by
  obtain ⟨n, p, hp, hs⟩ := h.base.sweep_patch hx
  exact ⟨n, _, h.base.psi_exterior h.sound hp, h.slots.path_sweep false he hs⟩

lemma exterior : Ev ((s.eval e).psi x ∈ interior v.exterior) := by
  obtain ⟨_, _, hp, hs⟩ := h.site he hx
  exact h.base.exterior hs hp

lemma arena : Ev ((s.eval e).psi x ∈ j.arena) :=
  (h.exterior he hx).mono fun hx => (interior_subset hx).1

lemma cost (i) : K.g.Dom (j.cost ((s.eval e).psi x) i) 1 := by
  obtain ⟨_, _, hp, hs⟩ := h.site he hx
  exact h.base.cost_finite hs (interior_subset hp).1.2 i

lemma g_sym :
    K.g.Sym ⊤ (fun z => (s.eval z.1).g z.2) (e, x) 1 1 :=
  (h.rig he hx).pull_sym (g := fun d => (s.eval d).metric)
    ((h.packed.metric_est h.base he.unit (h.arena he hx)).cost
      (Sum.rec (fun _ => Dom.refl) (h.cost he hx)))

lemma angle_sym :
    K.g.Sym ⊤ (fun z => (s.eval z.1).angle z.2) (e, x) 1 1 :=
  (h.rig he hx).comp (f := fun z => s.phi z.1 z.2)
    ((h.packed.phi_est he.unit ((h.exterior he hx).mono fun hx => interior_subset hx)).cost
      (Sum.rec (fun _ => Dom.refl) (h.cost he hx)))

lemma u_spatial (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (s.eval z.1.1).u z.1.2 z.2) ((e, θ), x) 1 1 := by
  have rig : Rig K.g (e, θ) x (fun d => (s.eval d.1).psi) := by
    exact (h.rig he hx).reparam (σ := Prod.fst) ((unitJet K (e, θ)).fst.sym he.dom)
  have ha : K.g.Sym ⊤ (fun z => s.V z.1 z.2.2 z.2.1) (e, (s.eval e).psi x, θ) 1 1 := by
    obtain ⟨_, _, hp, hs⟩ := h.site he hx
    refine ((h.packed.V_est he.unit ((h.exterior he hx).mono fun hx => interior_subset hx)
      θ).cost ?_).mono (h.base.rho_finite hs (interior_subset hp).1.2 j.m)
    exact Sum.rec (fun _ => Dom.refl) (Sum.rec (h.cost he hx) (fun _ => Dom.refl))
  have d := unitJet K ((e, θ), (s.eval e).psi x)
  exact rig.pull_sym (g := fun d => s.V d.1 d.2)
    ((d.fst.fst.prodMk (d.snd.prodMk d.fst.snd)).fits_one.postSym ha)

omit h [c.Ready] he hx in
private lemma swap (K : Scale) (e : ℋ Plane) (x : ℋ Pt) (θ : ℋ ℝ) :
    K.g.Fits ⊤ (fun z => ((z.1.1, z.2), z.1.2)) ((e, x), θ) 1 1 := by
  have d := unitJet K ((e, x), θ)
  exact ((d.fst.fst.prodMk d.snd).prodMk d.fst.snd).fits_one

lemma u_sym (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (s.eval z.1.1).u z.2 z.1.2) ((e, x), θ) 1 1 :=
  (swap K e x θ).postSym (h.u_spatial he hx θ)

lemma u_grad (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => grad4 ((s.eval z.1.1).u z.2) z.1.2)
      ((e, x), θ) 1 1 :=
  (swap K e x θ).postSym (h.u_spatial he hx θ).drift.binGrad_unit

lemma u_angular (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => pd () (fun t => (s.eval z.1.1).u t z.1.2) z.2)
      ((e, x), θ) 1 1 := by
  simpa using (h.u_sym he hx θ).drift.binPdR ()

lemma g_good : Nondegenerate ((s.eval e).g x) := by
  obtain ⟨_, p, hp, hs⟩ := h.base.sweep_patch hx
  have hp' := interior_subset (h.base.psi_arena hp)
  have hp'' := h.base.charts.phi_psi p
  refine ⟨j.base.g p,
    he.shift_cv (f := fun d => (s.eval d).g x) (fun _ hd => (h.g_sym hd hx).curryL.drift) ?_,
    (h.base.lab_temporal ⟨_, hp'.1, hp''⟩).lorentz.det⟩
  refine (hs.periodic_cv (h.base.lab p ⟨_, hp', hp''⟩).continuousAt
    h.base.solves.periodic.g).congr_ev ?_
  evt [h.origin_g] with h0
  rw [h0]

lemma gu_good {δ : ℋ ℝ} (hd : Fine K.g δ) (θ : ℋ ℝ) :
    Nondegenerate ((s.eval e).g x + δ • (s.eval e).u θ x) := by
  obtain ⟨v', hc, hv⟩ := h.g_good he hx
  have hu : K.g.Dom ((s.eval e).u θ x) 1 := (h.u_sym he hx θ).val
  have hd' : Fine K.g (δ • (s.eval e).u θ x) := hd.mono (by dominance only [hu])
  refine ⟨v', ?_, hv⟩
  simpa using hc.add hd'.cv

omit hx in
lemma meter : Meter j K 1 e (fun d => (s.eval d).g) where
  base := h.base
  cost := Dom.refl
  sym _ := h.g_sym he
  good _ := h.g_good he

lemma constraint_sym {δ : ℋ (Plane → ℝ)} (hd : Fine K.g (δ e))
    (hd' : K.g.Sym ⊤ δ e 1 1) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (s.eval z.1.1).constraint j (δ z.1.1) (z.1.2, z.2))
      ((e, x), θ) 1 1 := by
  have fst := (unitJet K ((e, x), θ)).fst
  have dd := fst.fst.fits_one.postSym hd'
  have hg := fst.fits_one.postSym (h.g_sym he hx)
  have hh := fst.fits_one.postSym (h.g_sym he hx).drift.binGrad_unit
  have ha := fst.fits_one.postSym (h.angle_sym he hx).drift.binGrad_unit
  have hf := fst.fits_one.postSym ((h.meter he).gauge_sym (h.base.patch_tube hx))
  simp only [Monitor.constraint_eq]
  refine sym_con (hg.add (dd.unit_smul (h.u_sym he hx θ))) (h.gu_good he hx hd θ) ?_
  refine .prodMk (.add (hh.add ?_) (dd.unit_smul (h.u_grad he hx θ))) hf
  exact .pi fun i => (ha.apply i).unit_smul (h.u_angular he hx θ)

omit h hx [c.Ready] in section
private lemma fourth_sym :
    K.g.Sym ⊤ (fun d => d.1 ^ 4) e 1 1 := by
  have hi := (unitJet K e).sym he.dom
  simpa using hi.fst.pow 4

lemma fourth_fine : Fine K.g (e.1 ^ 4) := by
  have ht := he.shift (f := fun d => d.1 ^ 4) (fun _ hd => (fourth_sym hd).drift)
  simpa using ht
end

lemma full_sym (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (s.eval z.1.1).constraint j (z.1.1.1 ^ 4) (z.1.2, z.2))
      ((e, x), θ) 1 1 :=
  h.constraint_sym he hx (δ := fun d => d.1 ^ 4) (fourth_fine he) (fourth_sym he) θ

lemma empty_sym (θ : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (s.eval z.1.1).constraint j 0 (z.1.2, z.2))
      ((e, x), θ) 1 1 :=
  h.constraint_sym he hx (δ := fun _ => 0) Fine.zero .zero θ

lemma signal_sym :
    K.g.Sym ⊤ (fun z => (s.eval z.1).signal j (z.1.1 ^ 4) z.2)
      (e, x) 1 1 := by
  let f : ℋ ((Plane × Pt) × ℝ → Pt) := fun z =>
    (s.eval z.1.1).constraint j (z.1.1.1 ^ 4) (z.1.2, z.2) -
    (s.eval z.1.1).constraint j 0 (z.1.2, z.2)
  have hmean : K.g.Sym ⊤ (Cyc.mean f) (e, x) 1 1 :=
    Cyc.sym_mean (d := 1) (fun θ => by
      rw [Sum.elim_one_one]
      exact ((h.full_sym he hx θ).sub (h.empty_sym he hx θ)).mask le_top)
  exact ((h.meter he).C_sym hx).add hmean

omit hx in section

lemma lab_sym (ht : Ev (x ∈ Cyl.tube 1)) :
    K.g.Sym ⊤ (fun z => lab (s.frozen j z.1) z.2) (e, x) 1 1 := by
  simp only [Scroll.frozen, lab_monitor]
  exact (h.meter he).feedback_sym (s := fun d => (s.eval d).signal j (d.1 ^ 4))
    (fun _ => h.signal_sym he) ht

lemma forward (hw : Ev (x ∈ j.base.D)) :
    Rig K.g e x (fun d => (s.eval d).phi) ∧ Ev ((s.eval e).phi x ∈ Cyl.tube 1) := by
  obtain ⟨n, p, hp, hs⟩ := h.base.sweep_wedge hw
  have hs' : Sweep j n ((s.eval e).phi x) (j.base.phi p) :=
    h.slots.path_sweep true he hs
  have hp' := tube_germ ((h.base.charts.phi_tube (by norm_num)).mpr (h.base.small hp))
    (b := 1) (by norm_num)
  exact ⟨h.slots.rig true he hs, (hs'.cv.ev hp').mono fun hx => (echo_tube _).mp hx⟩

variable {r : ℋ Target}

omit h [c.Ready] in
lemma target_sym (hr : Admissible j K r) (x : ℋ Pt) :
    K.g.Sym ⊤ (fun z => (z.1.1 ^ 4 * z.1.2) • r.fields z.2)
      (e, x) 1 1 := by
  have hi := (unitJet K e).sym he.dom
  have hp := (fourth_sym he).unit_smul hi.snd
  have d := unitJet K (e, x)
  exact (d.fst.fits_one.postSym hp).unit_smul (d.snd.fits_one.postSym (hr.cost x))

/-- Joint symbolic control at arbitrary infinitesimal settings and aligned
points of the base wedge, for arbitrary admissible targets. -/
lemma ports (hr : Admissible j K r) (hw : Ev (x ∈ j.base.D)) :
    K.g.Sym ⊤ (fun z => s.ports j r z.1 z.2) (e, x) 1 1 := by
  obtain ⟨hf, ht⟩ := h.forward he hw
  simp only [Scroll.ports, Monitor.ports, pack_eq]
  exact hf.send_sym (u := fun d => lab (s.frozen j d))
    (r := fun d => (d.1 ^ 4 * d.2) • r.fields)
    (h.lab_sym he ht) (target_sym he hr _)

end
end Console

/-! ## Gradient separation on active set -/

namespace Console

variable [c.Ready] (h : Console v K s)
variable {n : ℋ ℤ} {p : Pt}
include h

omit [c.Ready] in
private lemma wide : j.w / 2 < 4 * j.w ∧ 4 * j.w ≤ 32 * j.w := by
  constructor <;> linarith only [h.sound.pos]

private lemma inactive (hp : p ∈ patch j) (hl : Sweep j n x p)
    (he : Fine K.g e) (hn : j.base.psi p ∉ j.tubes (j.w / 2)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ θ, (s.eval e).u θ y = 0) := by
  have hex := h.base.psi_exterior h.sound hp
  have hq : ∀ᶠ y in 𝓝 (j.base.psi p), y ∈ v.exterior ∧ y ∉ j.tubes (j.w / 2) := by
    refine Eventually.and (mem_interior_iff_mem_nhds.mp hex) ?_
    have ht := h.sound.tubes_closed h.base.deck (h.wide.1.le.trans h.wide.2)
    change (j.tubes (j.w / 2))ᶜ ∈ 𝓝 _
    apply mem_interior_iff_mem_nhds.mp
    rw [interior_compl]
    exact (fun hc => hn (ht ⟨hc, (interior_subset hex).1.2⟩))
  have hs : Sweep j n ((s.eval e).psi x) (j.base.psi p) := h.slots.path_sweep false he hl
  evt [h.packed.neat, h.packed.focus, hs.cv.ev hq,
    (h.slots.drift false he hl).uc.ev_one le_top] with hs' hf hm hd
  have hc : ContinuousAt (s.eval e).psi x :=
    hd.continuousAt.comp (f := fun y => (e, y)) (continuousAt_const.prodMk continuousAt_id)
  have hb := hs'.ok.blackout (fun i => hf i _ ((v.echo_exterior h.base.deck n).mp hm.1)
    (fun ht => hm.2 ((j.echo_tubes n).mpr ht)))
  filter_upwards [hc.eventually hb] with y hy θ
  rw [Monitor.u, carryTensor_eq, show (s.eval e).amp ((s.eval e).psi y, θ) = 0 from hy e θ, map_zero]

private lemma active (hp : p ∈ patch j) (hl : Sweep j n x p)
    (ht : j.base.psi p ∈ j.tubes (j.w / 2)) :
    ∃ v' ≠ 0, Cv (grad4 (s.eval 0).angle x) v' := by
  obtain ⟨i, m, ht⟩ := ht
  have hex := h.base.psi_exterior h.sound hp
  have hex' := (v.echo_exterior h.base.deck (-m)).mpr (interior_subset hex)
  have hg := (h.sound.beam i).mono h.wide.2
  have hp0 := h.sound.exterior_punct (h.wide.1.le.trans h.wide.2) ht hex'
  have him := hg.punct_interior h.wide.1 hp0
    (hg.time_lt (Beam.tube_mono h.wide.1.le ht) (subset_closure hex'.1))
  obtain ⟨hf0, -, hneg⟩ := (hg.eikonal (interior_subset him)).self_of_nhds
  let f := (j.beam i).phase ∘ j.echo (-m)
  have hf : CAt ⊤ f (j.base.psi p) := hf0.comp _ (j.echo_reg _ _)
  let F := f ∘ j.base.psi
  have hF : CAt ⊤ F p := hf.comp _ (h.base.charts.psi_reg p)
  refine ⟨grad4 F p, h.base.psi_grad p hf ?_, ?_⟩
  · rw [Job.grad4_echo]
    intro h0
    apply (ne_of_lt hneg)
    rw [show (fun i' => pd i' (j.beam i).phase _) = 0 from h0, Mat.mv_zero]
    rfl
  · have hq : ∀ᶠ y in 𝓝 p, j.base.psi y ∈ v.exterior ∧
        j.echo (-m) (j.base.psi y) ∈ (j.beam i).punct j.G (4 * j.w) :=
      (h.base.charts.psi_reg p).continuousAt.eventually
        (Eventually.and (mem_interior_iff_mem_nhds.mp hex)
          ((j.echo_reg _ _).continuousAt.eventually (mem_interior_iff_mem_nhds.mp him)))
    refine (hl.cv.post (grad4_cAt (k := ⊤) hF).continuousAt).congr_ev ?_
    evt [h.packed.neat, h.packed.optic, hl.cv.ev hq.eventually_nhds] with hn ho hq
    change _ = grad4 (sample s Target.zero 0).angle x
    rw [← Job.grad4_echo, Neat.origin hn]
    change _ = grad4 (s.phase 0 ∘ j.base.psi) x
    apply grad4_congr
    filter_upwards [(j.echo_reg _ _).continuousAt.eventually hq] with y hy
    have e : j.base.psi (j.echo n y) = j.echo n (j.base.psi y) :=
      (h.base.path_echo false n y).symm
    rw [e, ← j.echo_add] at hy
    dsimp only [F, f, Function.comp_apply]
    rw [e, ← j.echo_add]
    exact (ho i _ _ ((v.echo_exterior h.base.deck n).mp hy.1) (Beam.punct_tube hy.2)).symm

/-- Pass to a standard point after suitable echo. Off the active tubes we are
locally silent; on them the zeroth phase is locally prescribed, so at zero setting
we recover nonvanishing limiting lab gradient by eikonal + invertibility of the
base chart. Perturbing the dial preserves the limit. -/
lemma emission (he : Fine K.g e) (hx : Ev (x ∈ patch j)) :
    (∃ v' ≠ 0, Cv (grad4 (s.eval e).angle x) v') ∨
    Ev (∀ᶠ y in 𝓝 x, ∀ θ, (s.eval e).u θ y = 0) := by
  obtain ⟨n, p, hp, hl⟩ := h.base.sweep_patch hx
  by_cases ht : j.base.psi p ∈ j.tubes (j.w / 2)
  · obtain ⟨v', hne, hv⟩ := h.active hp hl ht
    refine .inl ⟨v', hne, he.shift_cv (f := fun d => grad4 (s.eval d).angle x) ?_ hv⟩
    intro d hd
    exact (h.angle_sym hd hx).drift.binGrad_unit.curryL.drift
  · exact .inr (h.inactive hp hl he ht)

end Console

/-! ## Centered amplitudes -/

/-- Metric-channel oscillation (before multiplying by δ). -/
def blip (m : Monitor c) (z : Pt × ℝ) := m.u z.2 z.1

/-- Constraint-channel oscillation, accounting for the nonlinear mean shift. -/
def hiss (j : Job c) (m : Monitor c) (δ : ℝ) (z : Pt × ℝ) :=
  m.constraint j δ z - m.signal j δ z.1

lemma blip_per (s : Scroll c) (e : Plane) : Cyc.Per (blip (s.eval e)) :=
  fun _ t => congrFun ((sample s Target.zero e).u_periodic (sample_per _ _ _) t) _

lemma hiss_per (s : Scroll c) (e : Plane) (δ : ℝ) : Cyc.Per (hiss j (s.eval e) δ) :=
  fun x t => congrArg (· - _) ((sample s Target.zero e).constraint_periodic j
    (sample_per _ _ _) δ x t)

lemma blip_mean {s : Scroll c} (hs : Neat v s) (e : Plane) (x : Pt) :
    Cyc.mean (blip (s.eval e)) x = 0 := by
  let f : Pt × ℝ → T2 := fun z => (s.eval e).amp ((s.eval e).psi z.1, z.2)
  have hc : Continuous (fun t => f (x, t)) :=
    continuous_iff_continuousAt.mpr fun t => continuousAt_pi.mpr
      fun l => (Sheet.eval_deriv (hs.finite l) e t _).continuousAt
  have hm : Cyc.mean f x = 0 := by
    funext l
    change ContinuousLinearMap.proj (R := ℝ) l (Cyc.mean f x) = 0
    rw [← Cyc.mean_clm hc]
    exact Sheet.mean_eval (hs.finite l) e ((s.eval e).psi x) (fun i hi => congrFun (hs.mean l i hi) _)
  refine (Cyc.mean_congr ?_).trans ((Cyc.mean_clm hc
    (carryTensor (jac (s.eval e).psi x))).trans (by rw [hm, map_zero]))
  exact fun _ => carryTensor_eq ..

private lemma hiss_center (q : Monitor c) (δ : ℝ) (x : Pt)
    (hp : Cyc.Per q.amp)
    (hu : Differentiable ℝ (fun t => q.u t x))
    (hc : Continuous (fun t => q.constraint j δ (x, t)))
    (hc0 : Continuous (fun t => q.constraint j 0 (x, t))) :
    Cyc.mean (hiss j q δ) x = 0 := by
  let L (v : T2) := conL (q.g x) (cross (grad4 q.angle x) v, 0)
  -- At δ=0, the constraint minus the ordinary constraint is a phase derivative.
  have h₁ : Cyc.mean (fun z => q.constraint j 0 z - j.base.law.C q.g z.1) x = 0 := by
    refine Cyc.mean_of_deriv (f := fun z => L (q.u z.2 z.1)) ?_ ?_
      (hc0.sub (continuous_const (y := j.base.law.C q.g x)))
    · intro t
      rw [Monitor.constraint_eq, zero_smul, zero_smul, add_zero, add_zero, law_C,
        ← map_sub, Prod.mk_sub_mk, sub_self, add_sub_cancel_left]
      have : HasDerivAt (fun t => q.u t x) (q.dtheta t x) t := (hu t).hasDerivAt
      refine (conL (q.g x)).hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
      exact hasDerivAt_pi.mpr fun i => this.const_smul (grad4 q.angle x i)
    · exact fun t => congrArg L (congrFun (q.u_periodic hp t) x)
  rw [Cyc.mean_sub (g := fun z => j.base.law.C q.g z.1) hc0
    (continuous_const (y := j.base.law.C q.g x)), Cyc.mean_base, sub_eq_zero] at h₁
  unfold hiss
  rw [Cyc.mean_sub (g := fun z => q.signal j δ z.1) hc
    (continuous_const (y := q.signal j δ x)), Cyc.mean_base,
    Monitor.signal, Pi.add_apply,
    show Cyc.mean (_ - _) x = _ from Cyc.mean_sub hc hc0, h₁,
    add_sub_cancel, sub_self]

private lemma hiss_silent (q : Monitor c) (δ : ℝ) {x : Pt}
    (h : ∀ᶠ y in 𝓝 x, ∀ θ, q.u θ y = 0) :
    ∀ᶠ y in 𝓝 x, ∀ θ, hiss j q δ (y, θ) = 0 := by
  filter_upwards [h.eventually_nhds] with y hy θ
  have hc (d : ℝ) (t : ℝ) : q.constraint j d (y, t) = j.base.law.C q.g y := by
    have hg : grad4 (q.u t) y = 0 := funext fun i =>
      (pd_congr _ (hy.mono fun _ hx => hx t)).trans (pd_const _ _)
    have ha : q.angular t y = 0 := by
      rw [Monitor.angular, Monitor.dtheta, funext hy.self_of_nhds, pd_const]
      exact funext fun _ => smul_zero _
    rw [Monitor.constraint_eq, hy.self_of_nhds, ha, hg, smul_zero, smul_zero, add_zero, add_zero,
      add_zero, law_C]
  rw [hiss, hc, Monitor.signal, Pi.add_apply, Cyc.mean_congr
    (g := fun _ => (0 : Pt)) (fun t => by rw [Pi.sub_apply, hc, hc, sub_self]),
    Cyc.mean_base (fun _ => 0), add_zero, sub_self]

/-- Centered amplitudes with phase gradient separated from zero when active. -/
structure Centered {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Scale) (W : Set Pt) (f : ℋ (Pt → ℝ)) (u : ℋ (Pt × ℝ → F)) : Prop where
  phase (x : ℋ Pt) (_ : Ev (x ∈ W)) : K.g.Sym ⊤ f x 1 1
  per : Ev (Cyc.Per u)
  sym (x : ℋ Pt) (_ : Ev (x ∈ W)) (θ : ℋ ℝ) :
    K.g.Sym ⊤ u (x, θ) 1 1
  mean (x : ℋ Pt) (_ : Ev (x ∈ W)) : Ev (Cyc.mean u x = 0)
  active (x : ℋ Pt) (_ : Ev (x ∈ W)) :
    (∃ v ≠ 0, Cv (grad4 f x) v) ∨ Ev (∀ᶠ y in 𝓝 x, ∀ θ, u (y, θ) = 0)

namespace Console

variable [c.Ready] (h : Console v K s) (he : Fine K.g e)
include h he

lemma blip_centered : Centered K (patch j) (s.eval e).angle (blip (s.eval e)) where
  phase x hx := (h.angle_sym he hx).curryR
  per := Ev.all (blip_per s e)
  mean x _ := h.packed.neat.mono fun hn => blip_mean hn e x
  active x hx := h.emission he hx
  sym x hx θ := by
    have d := unitJet K (x, θ)
    exact (((Drift.const e).prodMk d.fst).prodMk d.snd).fits_one.postSym (h.u_sym he hx θ)

lemma hiss_centered :
    Centered K (patch j) (s.eval e).angle (hiss j (s.eval e) (e.1 ^ 4)) where
  phase x hx := (h.angle_sym he hx).curryR
  per := Ev.all (hiss_per s e _)
  sym x hx θ := by
    have d := unitJet K (x, θ)
    have a := (Drift.const e).prodMk d.fst
    exact ((a.prodMk d.snd).fits_one.postSym (h.full_sym he hx θ)).sub
      (a.fits_one.postSym (h.signal_sym he hx))
  active x hx := (h.emission he hx).imp_right fun hh =>
    hh.mono fun hh => hiss_silent (s.eval e) _ hh
  mean x hx := by
    have hu : Ev (Differentiable ℝ (fun θ => (s.eval e).u θ x)) :=
      Ev.forall_iff.mpr fun t => (h.u_sym he hx t).curryR.uc.diff le_top
    have hf := Ev.forall_iff.mpr fun t => (h.full_sym he hx t).curryR.uc.continuous
    have hf₀ := Ev.forall_iff.mpr fun t => (h.empty_sym he hx t).curryR.uc.continuous
    evt [hu, hf, hf₀] with hu hf hf₀
    exact hiss_center (s.eval e) _ x (sample_per s Target.zero e) hu
      (continuous_iff_continuousAt.mpr hf) (continuous_iff_continuousAt.mpr hf₀)

end Console

/-! ## Suppression by oscillation

A centered amplitude on the sensor patch, sampled at the carrier
angle, passes all delayed channel tests to negligible order.
After multiplying by a test we can work with global amplitudes.
No phase hypothesis off the support. Integration by parts uses
a periodic primitive in the angular variable:

* From a `Pulse` amplitude `u`, make the vector `v` with components
  `vector` (product of normalized phase gradient and angular primitive,
  remove mean to keep a `Pulse`). Its trace on the fast graph has divergence
  equal to k times trace of `u`, plus terms from differentiating at fixed angle.
* These terms are again `Pulse` profiles on that graph (same amplitude
  bound); in particular slow differentiation preserves vanishing mean.
* Thus integrating gains one power of k, iteratively. See `Pulse.recurrence`
  for the step and `Centered.quiet` for the application.
-/

def traceOn {F : Type} (k : ℝ) (f : Pt → ℝ) (u : Pt × ℝ → F) (x : Pt) := u (x, k*f x)

namespace Suppress

open MeasureTheory

abbrev Amp := Pt × ℝ → ℝ

def Silent (u : Amp) (x : Pt) : Prop := ∀ᶠ y in 𝓝 x, ∀ t, u (y, t) = 0

/-- Requirements at an active site. -/
structure Active (K : Scale) (f : ℋ ScalF) (c : ℋ Pt) (σ : ℝ)
    (x : ℋ Pt) (u : ℋ Amp) : Prop where
  mem : Ev (x ∈ Metric.closedBall c K.val)
  phase : K.g.Sym ⊤ f x 1 1
  grad : ∃ v ≠ 0, Cv (grad4 f x) v
  sym (θ : ℋ ℝ) : K.g.Sym ⊤ u (x, θ) 1 (K.val ^ σ)
  mean : Ev (Cyc.mean u x = 0)

/-- A periodic amplitude satisfying the estimates with support in a ball.
Mean zero locally; either vanishes or the phase gradient is separated. -/
structure Pulse (K : Scale) (f : ℋ ScalF) (c : ℋ Pt) (σ : ℝ) (u : ℋ Amp) : Prop where
  per : Ev (Cyc.Per u)
  site (x : ℋ Pt) : Ev (Silent u x) ∨ Active K f c σ x u

def coeff (i : Fin 4) (p : Pt) : ℝ := p i / (p ⬝ᵥ p)

section Real
variable {u : Amp} {p : Pt}

lemma coeff_cat (h : p ≠ 0) (i) : CAt ⊤ (coeff i) p := by
  have ht := contDiffAt_pi.mp (show CAt ⊤ id p from contDiffAt_id)
  exact (ht i).div (ContDiffAt.sum (fun i _ => (ht i).mul (ht i))) (mt dotProduct_self_eq_zero.mp h)

lemma coeff_contract (h : p ≠ 0) : ∑ i, p i * coeff i p = 1 := by
  simp only [coeff, ← mul_div_assoc, ← Finset.sum_div]
  exact div_self (mt dotProduct_self_eq_zero.mp h)

def vector (f : ScalF) (u : Amp) (i : Fin 4) : Amp :=
  Cyc.osc (fun z => coeff i (grad4 f z.1) * Cyc.prim u z)

def partialX (v : Amp) (i : Fin 4) (z : Pt × ℝ) := pd i (fun y => v (y, z.2)) z.1

lemma vector_per (f : ScalF) (hu : Cyc.Per u) (i) : Cyc.Per (vector f u i) :=
  Cyc.Per.osc (fun y t => congrArg (_ * ·) (hu.prim y t))

lemma vector_deriv (f : ScalF) (hu : Cyc.Per u) (hz : Cyc.mean u = 0)
    (hc : Continuous (fun t => u (p, t))) (i) (t : ℝ) :
    HasDerivAt (fun s => vector f u i (p, s)) (coeff i (grad4 f p) * u (p, t)) t := by
  have hh := Cyc.prim_deriv hc (hu p) t
  rw [Cyc.osc_eq_self hz] at hh
  simp only [vector, Cyc.osc]
  exact (hh.const_mul _).sub_const _

lemma vector_silent (f : ScalF) (h : Silent u p) (i) : Silent (vector f u i) p := by
  filter_upwards [h] with y hy t
  simp [vector, Cyc.osc, Cyc.mean, Cyc.prim, hy]

lemma partial_silent (h : Silent u p) (i) : Silent (partialX u i) p := by
  filter_upwards [Eventually.eventually_nhds h] with y hy t
  exact (pd_congr i (hy.mono fun _ h => h t)).trans (pd_const _ _)

lemma partial_per (h : Cyc.Per u) (i) : Cyc.Per (partialX u i) :=
  fun _ t => pd_congr i (Eventually.of_forall fun z => h z t)

lemma partial_mean (h : Cyc.mean u = 0) (hc : ∀ z, CAt 1 u z) (i) :
    Cyc.mean (partialX u i) = 0 := by
  have he : (fun x => ∫ t in (0:ℝ)..(2*Real.pi), u (x, t)) = fun _ => 0 := by
    funext x
    have hx := congrFun h x
    rw [Cyc.mean, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hx
    exact hx.resolve_left (by positivity)
  funext x
  simp only [Cyc.mean, partialX]
  change _ • (∫ t in (0:ℝ)..(2*Real.pi), pds [i] (fun y => u (y, t)) x) = 0
  rw [← pds_intervalIntegral (f := fun y t => u (y, t)) (fun _ _ => hc _) [i] (by simp),
    he, pds_cons, pds_nil, pd_const, smul_zero]

lemma pd_trace {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℝ) {f : ScalF} (hf : DifferentiableAt ℝ f p) {u : Pt × ℝ → F}
    (hu : DifferentiableAt ℝ u (p, k*f p)) (i : Fin 4) :
    pd i (traceOn k f u) p =
      pd i (fun y => u (y, k*f p)) p +
      (k * pd i f p) • pd () (fun t => u (p, t)) (k*f p) := by
  refine (pd_chain₂ (fun x θ => u (x, θ)) (a := fun x => x) (b := fun x => k*f x)
    hu differentiableAt_id (hf.const_mul k) i).trans ?_
  rw [pd_id, pd_mul i (differentiableAt_const k) hf, pd_const, zero_mul, zero_add,
    fderiv_eq_smul_deriv]
  rfl

def child (f : ScalF) (u : Amp) (i : Fin 4) := partialX (vector f u i) i

lemma divergence (k : ℝ) {f : ScalF}
    (hu : Cyc.Per u) (hz : Cyc.mean u = 0)
    (hc : Continuous u) (hv : ∀ i, Differentiable ℝ (vector f u i))
    (hp : Silent u p ∨ (DifferentiableAt ℝ f p ∧ grad4 f p ≠ 0)) :
    ∑ i, pd i (traceOn k f (vector f u i)) p =
      (∑ i, traceOn k f (child f u i) p) + k * traceOn k f u p := by
  rcases hp with hp | ⟨hf, hg⟩
  · rw [show traceOn k f u p = 0 from Eventually.self_of_nhds hp _, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := vector_silent f hp i
    have h2 : traceOn k f (child f u i) p = 0 :=
      Eventually.self_of_nhds (partial_silent h1 i) _
    rw [h2]
    exact (pd_congr i (Eventually.mono h1 fun _ hy => hy _)).trans (pd_const _ _)
  · let a := grad4 f p
    have he (i : Fin 4) : pd i (traceOn k f (vector f u i)) p =
        traceOn k f (child f u i) p + (a i * coeff i a) * (k * traceOn k f u p) := by
      rw [pd_trace k hf (hv i _)]
      congr 1
      change (k * a i) * deriv (fun t => vector f u i (p, t)) (k*f p) = _
      rw [(vector_deriv f hu hz (hc.comp (continuous_const.prodMk continuous_id)) i _).deriv]
      change (_ * _) * (coeff i a * traceOn k f u p) = _
      ring
    simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [coeff_contract hg, one_mul]

lemma ibp (k : ℝ) (v : Pt → ℝ) (w a : Fin 4 → Pt → ℝ)
    (hc : ∀ i, HasCompactSupport (w i)) (hw : ∀ i x, CAt 1 (w i) x)
    (ha : ∀ i, Integrable (a i))
    (e : ∀ x, ∑ i, pd i (w i) x = (∑ i, a i x) + k * v x) :
    k * (∫ x, v x) = - ∑ i, ∫ x, a i x := by
  have h := integral_add_sum_pd (μ := volume) hc hw (fun x => - ∑ i, a i x)
  simp_rw [e, neg_add_cancel_left] at h
  rw [integral_neg, integral_finsetSum _ (fun i _ => ha i), integral_const_mul] at h
  exact h

variable {v : Pt → ℝ}

lemma ball_test {x : Pt} {r : ℝ} (hr : 0 ≤ r) (h : Continuous v)
    (hoff : Function.support v ⊆ Metric.closedBall x r) :
    ∃ p, ‖∫ y, v y‖ ≤ ‖v p‖ * (r ^ 4 * volume.real (Metric.ball (0 : Pt) 1)) := by
  have hc := isCompact_closedBall x r
  obtain ⟨p, -, hp⟩ := hc.exists_isMaxOn ⟨x, Metric.mem_closedBall_self hr⟩
    h.norm.continuousOn
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := v) hc.measure_lt_top
    (fun _ hy => hp hy)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by_contra fun hn => hy (hoff hn)),
    volume.addHaar_real_closedBall x hr, show Module.finrank ℝ Pt = 4 by simp [Pt, X]] at hb
  exact ⟨p, hb⟩

end Real

namespace Pulse
variable {u : ℋ Amp} {f : ℋ ScalF} {center : ℋ Pt} {σ : ℝ}
variable (h : Pulse K f center σ u)
include h

lemma sym (x : ℋ Pt) (θ : ℋ ℝ) : K.g.Sym ⊤ u (x, θ) 1 (K.val ^ σ) := by
  rcases h.site x with hs | ha
  · refine Sym.zero.congr ?_
    evt [hs]
    exact ((show ContinuousAt Prod.fst (x, θ) from continuousAt_fst).eventually hs).mono
      fun _ hh => hh _
  · exact ha.sym θ

lemma reg : Ev (∀ z, CAt 1 u z) :=
  Ev.forall_iff.mpr fun z => (h.sym z.1 z.2).uc.ev_one le_top

lemma mean : Ev (Cyc.mean u = 0) := by
  suffices Ev (∀ x, Cyc.mean u x = 0) from this.mono fun h => funext h
  refine Ev.forall_iff.mpr fun x => ?_
  rcases h.site x with hs | ha
  · evt [hs]
    exact (Cyc.mean_congr (Eventually.self_of_nhds hs)).trans (Cyc.mean_base (fun _ => 0) x)
  · exact ha.mean

lemma reg_trace : Ev (∀ x, CAt 1 (traceOn K.val f u) x) := by
  refine Ev.forall_iff.mpr fun x => ?_
  rcases h.site x with hs | ha
  · evt [hs]
    exact (CAt.const _).congr (Eventually.mono hs fun _ hx => hx _)
  · evt [h.reg, ha.phase.uc.ev_one le_top] with hr hf
    exact (hr _).chain (contDiffAt_id.prodMk (contDiffAt_const.mul hf))

lemma support :
    Ev (Function.support (traceOn K.val f u) ⊆ Metric.closedBall center K.val) := by
  refine Ev.forall_iff.mpr fun x => ?_
  rcases h.site x with hs | ha
  · evt [hs]
    exact fun hn => (hn (Eventually.self_of_nhds hs _)).elim
  · exact ha.mem.mono fun hx _ => hx

lemma continuous : Ev (Continuous (traceOn K.val f u)) :=
  h.reg_trace.mono fun hr => continuous_iff_continuousAt.mpr fun x => (hr x).continuousAt

lemma compact : Ev (HasCompactSupport (traceOn K.val f u)) :=
  h.support.mono (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _))

lemma integrable : Ev (Integrable (traceOn K.val f u)) := by
  evt [h.continuous, h.compact] with hc hp
  exact hc.integrable_of_hasCompactSupport hp

lemma vector_pulse (i : Fin 4) : Pulse K f center σ (vector f u i) where
  per := h.per.mono fun hp => vector_per _ hp i
  site x := by
    rcases h.site x with hs | ha
    · exact .inl (hs.mono fun hh => vector_silent f hh i)
    · refine .inr { ha with mean := Ev.all (congrFun (Cyc.mean_osc _) _), sym := ?_ }
      obtain ⟨v, hv, hg⟩ := ha.grad
      have hg' : K.g.Sym ⊤ (grad4 f) x 1 1 :=
        .pi fun i => by simpa [grad4] using ha.phase.pd (l := ⊤) i le_top
      have hc := hg'.drift.post_smooth_cv hg (coeff_cat hv i)
      exact Cyc.sym_osc fun t =>
        ((unitJet K (x, t)).fst.fits_one.postSym hc).unit_smul (Cyc.sym_prim ha.sym t)

lemma partial_pulse (i : Fin 4) : Pulse K f center σ (partialX u i) where
  per := h.per.mono fun hp => partial_per hp i
  site x := by
    rcases h.site x with hs | ha
    · exact .inl (hs.mono fun hh => partial_silent hh i)
    · refine .inr { ha with sym := ?_, mean := ?_ }
      · intro θ
        unfold partialX
        simpa using (ha.sym θ).drift.binPdL i
      · evt [h.mean, h.reg] with hm hr
        exact congrFun (partial_mean hm hr i) x

lemma recurrence :
    Ev (K.val * (∫ x, traceOn K.val f u x) =
      - ∑ i, ∫ x, traceOn K.val f (child f u i) x) := by
  have hh : Ev (∀ p, Silent u p ∨ (DifferentiableAt ℝ f p ∧ grad4 f p ≠ 0)) := by
    refine Ev.forall_iff.mpr fun p => ?_
    rcases h.site p with hs | ha
    · exact hs.mono fun hs => .inl hs
    · obtain ⟨v, hv, hg⟩ := ha.grad
      evt [ha.phase.uc.diff le_top, hg.ev (compl_singleton_mem_nhds hv)] with hd hn
      exact .inr ⟨hd, hn⟩
  have hp := h.vector_pulse
  evt [eventually_all.mpr (fun i => (hp i).compact),
    eventually_all.mpr (fun i => (hp i).reg_trace),
    eventually_all.mpr (fun i => ((hp i).partial_pulse i).integrable),
    h.per, h.mean, h.reg, eventually_all.mpr (fun i => (hp i).reg), hh]
    with hc hw ha hp hm hr hv hh
  exact ibp _ _ _ _ hc hw ha (fun p => divergence _ hp hm
    (continuous_iff_continuousAt.mpr fun z => (hr z).continuousAt)
    (fun i z => (hv i z).diff1) (hh p))

lemma estimate (n : ℕ) :
    K.g.Dom (∫ x, traceOn K.val f u x) (K.val ^ (σ + 4 - n)) := by
  induction n generalizing u with
  | zero =>
    obtain ⟨p, hp⟩ := Ev.exists_iff.mp ((h.continuous.and h.support).mono fun ht =>
      ball_test K.pos.le ht.1 ht.2)
    have ht : K.g.Dom (traceOn K.val f u p) (K.val ^ σ) := (h.sym p _).val
    refine Dom.mono_left (y := ‖traceOn K.val f u p‖ *
      (K.val ^ 4 * volume.real (Metric.ball (0:Pt) 1))) ?_ (hp.mono fun hp => hp.trans (le_abs_self _))
    dominance only [ht]
  | succ n ih =>
    have hr : K.g.Dom (K.val * ∫ x, traceOn K.val f u x) (K.val ^ (σ + 4 - n)) := by
      refine Dom.congr ?_ (h.recurrence.mono fun he => he.symm)
      exact (Dom.sum _ (fun i _ => ih ((h.vector_pulse i).partial_pulse i))).neg
    dominance only [hr]

lemma negl : K.Negl (∫ x, traceOn K.val f u x) := by
  intro d
  obtain ⟨n, hn⟩ := exists_nat_gt (σ + 4 - d)
  have ht := h.estimate n
  dominance only [ht, hn]

end Pulse
end Suppress

namespace Centered

variable {ι : Type} [Fintype ι] {u : ℋ (Pt × ℝ → ι → ℝ)}
  {W : Set Pt} {f : ℋ ScalF} (h : Centered K W f u)
include h

lemma trace_continuous : Ev (ContinuousOn (traceOn K.val f u) W) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  evt [(h.phase x hx).uc.continuous, (h.sym x hx (K.val * f x)).uc.continuous] with hf hu
  exact (hu.comp (f := fun x => (x, K.val * f x))
    (continuousAt_id.prodMk (continuousAt_const.mul hf))).continuousWithinAt

open Suppress

lemma quiet : QuietTest K W (traceOn K.val f u) := by
  refine ⟨h.trace_continuous, fun φ center i hc hs => ?_⟩
  obtain ⟨b, hb⟩ := hc
  have hf (x : ℋ Pt) : K.g.Sym ⊤ φ x 1 (K.val ^ b) :=
    Sym.of_fin fun n _ => by simpa [View.all] using! hb n x trivial
  let v : ℋ Amp := fun z => φ z.1 * u z i
  suffices hp : Pulse K f center b v from hp.negl
  refine ⟨h.per.mono (fun hp x θ => congrArg (fun t => φ x * t i) (hp x θ)), fun x => ?_⟩
  by_cases hx : Ev (x ∈ tsupport φ)
  · have hx' := (hx.and hs).mono fun hh => hh.2 hh.1
    have hxw := hx'.mono fun hh => hh.1
    rcases h.active x hxw with ha | ha
    · refine .inr ⟨hx'.mono fun hh => hh.2, h.phase x hxw, ha, fun θ => ?_, ?_⟩
      · have hφ := (unitJet K (x, θ)).fst.fits_one.postSym (hf x)
        simpa only [mul_one] using hφ.mul ((h.sym x hxw θ).apply i)
      · have hc := Ev.forall_iff.mpr fun θ => (h.sym x hxw θ).curryR.uc.continuous
        evt [h.mean x hxw, hc] with hm hc
        let L : (ι → ℝ) →L[ℝ] ℝ := φ x • ContinuousLinearMap.proj i
        exact (Cyc.mean_clm (continuous_iff_continuousAt.mpr hc) L).trans (by rw [hm, map_zero])
    · exact .inl (ha.mono fun ha => ha.mono fun y hy θ => by simp [v, hy])
  · left
    evt [Ev.not_iff.mpr hx] with hx
    have hz : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    exact hz.mono fun y hy t => by simp [v, hy]

end Centered

/-! ## Taylor estimates -/

lemma Fine.line {t : ℋ ℝ} (ht : Ev (|t| ≤ |a K.val|)) :
    Fine K.g (t, (0:ℝ)) :=
  Fine.prod (Fine.a_fine.mono (.of_le (by simpa))) Fine.zero

namespace Console

variable [c.Ready] (h : Console v K s)
include h

lemma codes {r : ℋ Target} (hr : Admissible j K r)
    (hw : Ev (x ∈ j.base.D)) (z : Tick) :
    K.g.Sym ⊤ (s.codes j r z) x 1 1 := by
  refine (plot_est (f := fun z => s.ports j r z.1 z.2) ?_ z).congr ?_
  · rw [Sum.elim_one_one]
    exact h.ports Fine.zero hr hw
  · evt [hw]
    filter_upwards [tube_germ (h.base.small hw) (b := 0.8) (by norm_num)] with y hy
    exact ite_eq_left hy

lemma desk_center : Ev (desk j (sample s Target.zero) 0 = lab j.base.frozen) := by
  evt [h.packed.neat] with hn
  rw [desk, Neat.origin hn, h.base.silence_settings]

/-- If no change through the prescribed order, we win a full extra
power of `a` in the plotted settings error. -/
lemma drift (hq : ∀ n ≤ j.order, Ev (Quiet v ⟨n, false⟩ s)) (hx : Ev (x ∈ Cyl.tube 0.6)) :
    K.g.Sym ⊤ (lab (s.frozen j (a K.val, 0)) - lab j.base.frozen) x 1
      (j.drift K.val) := by
  have ht : Ev (x ∈ Cyl.tube 1) :=
    hx.mono fun hx => (tube_germ hx (by norm_num)).self_of_nhds
  let f : ℋ (Plane × Pt → Lab) := fun z =>
    desk j (sample s Target.zero) z.1 z.2 - lab j.base.frozen z.2
  suffices hh : K.g.Sym ⊤ (fun y => f ((a K.val, 0), y)) x 1
      (a K.val ^ (j.order+1) * 1) by
    simpa only [mul_one] using! hh
  refine plot_value_zero _ (f := f) ?_ ?_
  · have hb : K.g.Sym ⊤ (lab j.base.frozen) x 1 1 := by
      refine (h.lab_sym Fine.zero ht).curryR.congr ?_
      evt [h.desk_center] with he
      exact Eventually.of_forall fun y => congrFun he.symm y
    intro t hlt
    rw [Sum.elim_one_one]
    have d := unitJet K ((t, (0 : ℝ)), x)
    exact (h.lab_sym (Fine.line hlt) ht).sub (d.snd.fits_one.postSym hb)
  · intro n hn w
    evt [hq n (Nat.lt_succ_iff.mp hn), hx, h.packed.neat] with hq hx hs
    refine (pds_congr _ ?_).trans (pds_zero _)
    filter_upwards [tube_germ hx (b := 0.8) (by norm_num)] with y hy
    have hr := (Neat.fit hs h.base h.sound zero_target).desk_reg (room hy trivial)
    dsimp only [f]
    rw [plotCoeff_sub _ _ contDiffAt_const,
      (hq.match_silence h.base h.sound hs (room hy trivial)).1, sub_self]
    exact hr.left

end Console

variable {r : ℋ Target} {d : ℋ Codes}

lemma receipt_est (hd : Receipt j K r s d) (hx : Ev (x ∈ j.arena)) (he : Fine K.g e) :
    K.g.Sym ⊤ (fun z => Book.eval z.1 d z.2) (e, x) 1 1 := by
  have hh := Book.eval_est hd.ok (fun t ht => Scale.Bd.zero_iff.mp (hd.depth t ht))
    (fun t => hd.bound t x hx) he.unit
  rwa [Sum.elim_one_one] at hh

namespace Console
variable [c.Ready] (h : Console v K s) (hr : Admissible j K r)
include h hr

private lemma plot_exact (hd : Receipt j K r s d) (z : Tick) :
    Ev (∀ x ∈ j.arena, plotCoeff z (fun e => s.ports j r e x - Book.eval e d x) = 0) := by
  evt [hd.ok, hd.match_std z, h.packed.neat, hr.smooth] with hf hm hs hr
  intro x hx
  have hx' : x ∈ Cyl.tube 0.8 := (tube_germ (h.base.small hx.1) (by norm_num)).self_of_nhds
  have hc : CAt ⊤ (fun e => s.ports j r e x) 0 := by
    simp only [Sample.ports_eq]
    exact ((Neat.fit hs h.base h.sound hr).board_reg (room hx' trivial)).left
  rw [plotCoeff_sub _ hc (Book.eval_c_at hf x), Book.plotCoeff_eval_at hf,
    hm hx, Scroll.codes, ite_eq_left hx', sub_self]

/-- Comparing port plot to series: negligible at value and first variation,
to every order of spacetime differentiation. Although coefficient agreement
is only on the arena, all derivatives agree there by thickness. -/
lemma compare_receipt (hd : Receipt j K r s d) (hx : Ev (x ∈ j.arena)) (b : ℝ) :
    K.g.Sym ⊤ (fun z => s.ports j r (a K.val, z.1) z.2 - Book.eval (a K.val, z.1) d z.2)
      (0, x) 1 (K.val ^ b) (Mask.limit 1).left := by
  let f : ℋ (Plane × Pt → Ports ℝ) :=
    fun z => s.ports j r z.1 z.2 - Book.eval z.1 d z.2
  have ht (e : ℋ Plane) (he : Fine K.g e) : K.g.Sym ⊤ f (e, x) (Sum.elim 1 1) 1 := by
    rw [Sum.elim_one_one]
    exact (h.ports he hr (hx.mono fun hx => hx.1)).sub (receipt_est hd hx he)
  have he (z : Tick) (w : List (Fin 4)) :
      Ev (pds w (fun y => plotCoeff z (fun e => f (e, y))) x = 0) := by
    evt [(plot_est (ht 0 Fine.zero) z).uc w.length le_top, hx,
      h.plot_exact hr hd z] with hc hx hz
    exact (pds_eq_boundary (h.base.dense hx)
      (eventually_mem_nhdsWithin.mono hz) w hc contDiffAt_const).trans (pds_zero _)
  obtain ⟨n, hn⟩ := exists_nat_gt (-4 * b)
  have hb : K.g.Dom (a K.val ^ n * 1) (K.val ^ b) := by
    unfold a
    dominance only [hn]
  rw [← Sum.elim_one_one]
  exact (plot_taylor_zero n (fun _ hl => ht _ (Fine.line hl)) (fun z _ => he z)).mono hb

end Console
end Focus.Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
