module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustBeacon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Away
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.NearVertices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Reference optical chart for a packet away from its vertex

Along rays we use (aligned) time. Label by time of emission (= phase) and
stereographic angles at emission; thus labels stay fixed on the null
generators even in the past cusp region. We prepare here a rectangular
chart and its power price, both in fixed nonfocusing regions and in
the cusp. At the end this gives the patch test away from the nodes
and cusp, `regular_patch`.

* `sextant`: the chart on an arbitrary echo of a given beam.
  `Vista`: where it works.
* `sextant_near`: coverage, with margin, when near the central label;
  `sextant_null`: null generator property.
* `ballast`: map estimates. Thus the `Optical` input to
  the parametrix.
* `Fix`: a fixed observation point right on a central ray.
  `fixed_lens` finds a sufficiently small, but ordinary-sized,
  box there. Thus one packet with the desired estimates and
  coverage; it handles an infinitesimal window around that point.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open scoped Accelerate
open Filter Topology Set Metric Veil ER Aug Robust Robust.Train

section
namespace Job

variable {c : Source.Config} (j : Job c) (i : j.Id)

def pole : Bool := stereoBest (X.tail (j.beam i).o)

def unsky (l : Pt) : X 3 :=
  X.cons (l 0) (stereo (j.pole i) (X.tail l))

def sky (y : X 3) : Pt :=
  X.cons (y 0) (unstereo (j.pole i) (X.tail y))

def ctr : X 3 := j.unsky i (j.beam i).o

def code (n : ℤ) (x : Pt) : Pt :=
  (j.beam i).dec (j.echo (-n) x)

def sextant_coord (n : ℤ) (x : Pt) : Pt :=
  X.cons (x 0) (j.unsky i (j.code i n x))

def sextant_param (n : ℤ) (z : Pt) : Pt :=
  j.echo n ((j.beam i).a.fire j.G (j.sky i (X.tail z)) (j.echo (-n) z 0))

def sextant (n : ℤ) (δ a b : ℝ) : Tube where
  lo := X.cons a (fun s => j.ctr i s - δ)
  hi := X.cons b (fun s => j.ctr i s + δ)
  coord := j.sextant_coord i n
  param := j.sextant_param i n

def LensWidth (δ : ℝ) :=
  ∀ y ∈ closedBall (j.ctr i) δ, j.sky i y ∈ Labels (j.beam i).o j.w

structure Vista (n : ℤ) (z : Pt) : Prop where
  label : j.sky i (X.tail z) ∈ Labels (j.beam i).o j.w
  time : j.echo (-n) z 0 ≤ (j.beam i).hi
  gap : j.echo (-n) z 0 ≠ X.tail z 0

theorem sextant_time (n : ℤ) (z : Pt) : j.sextant_param i n z 0 = z 0 := by
  simp [sextant_param, echo_time, Axis.fire_time]

theorem sextant_lab (n : ℤ) (δ a b : ℝ) :
    (j.sextant i n δ a b).lab 0 = (j.beam i).phase ∘ j.echo (-n) := rfl

theorem unsky_sky (y : X 3) : j.unsky i (j.sky i y) = y := by
  simp [unsky, sky, stereo_unstereo]

theorem sky_ok (y : X 3) : X.tail (j.sky i y) ∈ stereoDom (j.pole i) := by
  simp [sky, unstereo_mem]

theorem sky_reg (y : X 3) : CAt ⊤ (j.sky i) y := by
  exact (X.contDiff_cons.comp ((contDiff_apply ℝ ℝ _).prodMk
    ((contDiff_unstereo _).comp X.contDiff_tail))).contDiffAt

variable {j i}
  {δ a b : ℝ} {n : ℤ}
  {l z x : Pt}

theorem sextant_box (hδ : 0 < δ) : z ∈ (j.sextant i n δ a b).box ↔
    z 0 ∈ Icc a b ∧ X.tail z ∈ closedBall (j.ctr i) δ := by
  rw [Tube.box, mem_Icc, Pi.le_def, Pi.le_def,
    Fin.forall_fin_succ, Fin.forall_fin_succ (n := 3)]
  simp only [sextant, X.cons_zero, X.cons_succ, mem_Icc, mem_closedBall, dist_pi_le_iff hδ.le,
    Real.dist_eq, abs_sub_le_iff, X.tail_apply, sub_le_iff_le_add', forall_and, add_comm]
  tauto

theorem sky_unsky (hl : X.tail l ∈ stereoDom (j.pole i)) :
    j.sky i (j.unsky i l) = l := by
  simp [sky, unsky, unstereo_stereo hl]

theorem unsky_reg (hl : X.tail l ∈ stereoDom (j.pole i)) : CAt ⊤ (j.unsky i) l :=
  CAt.thenPost ((contDiff_apply ℝ ℝ _).contDiffAt.prodMk
    ((contDiffAt_stereo hl).comp _ X.contDiff_tail.contDiffAt))
    X.contDiff_cons.contDiffAt

theorem stereo_near (hl : X.tail l ∈ stereoDom (j.pole i)) :
    ∀ᶠ y in 𝓝 l, Label y → X.tail y ∈ stereoDom (j.pole i) := by
  filter_upwards [X.continuous_tail.continuousAt.eventually (compl_singleton_mem_nhds hl.2)]
    with _ h hy
  exact ⟨hy, h⟩

theorem Vista.punct (hz : j.Vista i n z) :
    j.echo (-n) (j.sextant_param i n z) ∈ (j.beam i).punct j.G j.w := by
  rw [sextant_param, echo_neg_echo]
  exact Beam.fire_punct hz.label hz.time hz.gap

namespace Venue.Sound
variable {v : j.Venue} (hv : v.Sound)
include hv

theorem w32 : j.w ≤ 32 * j.w := by linarith [hv.pos]

theorem beam_w (i : j.Id) :
    (j.beam i).Good j.G j.arena j.w := hv.beam_of hv.w32 i

theorem pole_o (i : j.Id) : X.tail (j.beam i).o ∈ stereoDom (j.pole i) :=
  stereoBest_mem (hv.beam i).center

theorem sky_ctr (i : j.Id) : j.sky i (j.ctr i) = (j.beam i).o :=
  sky_unsky (hv.pole_o i)

theorem lens_width (i : j.Id) : ∃ δ > 0, j.LensWidth i δ := by
  have c : Tendsto (j.sky i) (𝓝 (j.ctr i)) (𝓝 (j.beam i).o) :=
    hv.sky_ctr i ▸ (j.sky_reg i _).continuousAt
  have e := c.eventually (labels_near hv.pos ((hv.beam i).center.center le_rfl))
  exact nhds_basis_closedBall.eventually_iff.mp (e.mono fun y h => h (j.sky_ok i y).1)

theorem sextant_inside (hδ : 0 < δ)
    (hx : j.echo (-n) x ∈ (j.beam i).punct j.G j.w)
    (hs : X.tail (j.code i n x) ∈ stereoDom (j.pole i))
    (hd : dist (j.unsky i (j.code i n x)) (j.ctr i) < δ)
    (ht : x 0 ∈ Ioo a b) :
    x ∈ interior (j.sextant i n δ a b).image := by
  let g := hv.beam_w i
  have cc : ContinuousAt (j.code i n) x :=
    ((j.echo_reg _ x).thenPost (g.dec_reg hx)).continuousAt
  have back := (g.decoder hx).back
  rw [g.fire_dec hx] at back
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(j.echo_reg _ x).continuousAt.eventually back,
    cc.eventually (stereo_near hs),
    ((unsky_reg hs).continuousAt.comp cc).eventually (isOpen_ball.mem_nhds hd),
    (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.mem_nhds ht)]
    with y hy hs hd ht
  refine ⟨j.sextant_coord i n y, (sextant_box hδ).mpr ⟨⟨ht.1.le, ht.2.le⟩, ?_⟩, ?_⟩
  · rw [sextant_coord, X.tail_cons]; exact ball_subset_closedBall hd
  · change j.sextant_param _ _ _ = y
    rw [sextant_param, sextant_coord, X.tail_cons, sky_unsky (hs hy.1)]
    exact (congrArg (j.echo n) hy.2).trans (j.echo_echo_neg n y)

theorem sextant_near {δ : ℝ} (hδ : 0 < δ)
    {x : ℋ Pt} {a b d : ℋ ℝ} {n : ℋ ℤ}
    (hx : Ev (j.echo (-n) x ∈ (j.beam i).punct j.G j.w))
    (hc : Cv (j.code i n x) (j.beam i).o)
    (hd : Cv d 0) :
    Ev ((j.sextant i n δ a b).margin x d ∧
      (x 0 ∈ Ioo a b → x ∈ interior (j.sextant i n δ a b).image)) := by
  have hk : Cv (j.unsky i (j.code i n x)) (j.ctr i) :=
    hc.post (unsky_reg (hv.pole_o i)).continuousAt
  evt [hx, hc.ev (stereo_near (hv.pole_o i)),
      hk.ev (ball_mem_nhds _ (_root_.half_pos hδ)),
      hd.ev (gt_mem_nhds (_root_.half_pos hδ))] with hx hs he hd
  refine ⟨fun s => ?_, hv.sextant_inside hδ hx (hs ((hv.beam_w i).mem hx).1)
    (he.trans (half_lt_self hδ))⟩
  change j.unsky i (j.code i n x) s ∈ Icc (j.ctr i s - δ + d) (j.ctr i s + δ - d)
  have e := (dist_pi_le_iff (_root_.half_pos hδ).le).mp he.le s
  rw [Real.dist_eq, abs_le] at e
  constructor <;> linarith only [hd, e]

section
variable (hz : j.Vista i n z)
include hz

theorem vista_punct_domain : j.sextant_param i n z ∈ j.D.punct :=
  (j.echo_punct (-n)).mp (hv.avoids i (Beam.tube_mono hv.w32 (Beam.punct_tube hz.punct)))

theorem vista_code : j.code i n (j.sextant_param i n z) = j.sky i (X.tail z) := by
  rw [code, sextant_param, echo_neg_echo]
  exact (hv.beam_w i).dec_fire hz.label hz.time hz.gap

theorem vista_left : j.sextant_coord i n (j.sextant_param i n z) = z := by
  rw [sextant_coord, sextant_time, hv.vista_code hz, unsky_sky, X.cons_tail]

end

/-- Derivative along generator annihilates functions of label. -/
private theorem label_null {u : Pt → ℝ} (hp : x ∈ (j.beam i).punct j.G j.w)
    (hd : DifferentiableAt ℝ (u ∘ (j.beam i).dec) x) :
    (j.G x).inv.bil (grad4 (j.beam i).phase x) (grad4 (u ∘ (j.beam i).dec) x) = 0 := by
  have g := hv.beam_w i
  obtain ⟨ht, l, hl, e, hn⟩ := hp
  let T := x 0
  have hc := g.clear _ hl T ht
  have dec := g.decodes _ hl T ht hn
  rw [← e] at hd ⊢

  have b : Tendsto (fun t => (l, t)) (𝓝 T) (𝓝 (l, T)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have der := hd.hasFDerivAt.comp_hasDerivAt T hc.q_unique_vel
  have zero := der.unique ((hasDerivAt_const T (u l)).congr_of_eventuallyEq
    ((b.eventually dec.forward).mono fun t h => congrArg u (h hl.1)))
  rw [map_smul, smul_eq_zero_iff_right (inv_ne_zero hc.q_time.ne), fderiv_eq_sum] at zero
  let y := (j.beam i).a.fire j.G l T
  have eg : grad4 (j.beam i).phase y = (j.beam i).a.q j.G l T :=
    (Beam.Good.grad_phase (dec.smooth.diff le_top)).trans dec.jac
  have hg : Mat.Symm (j.G y) := unpack_swap _
  rw [eg, hg.inv.bil, Mat.bil_eq_dot, dotProduct_comm]
  exact zero

theorem sextant_null (he : j.G x = j.G (j.echo (-n) x))
    (hp : j.echo (-n) x ∈ (j.beam i).punct j.G j.w)
    (hs : X.tail (j.code i n x) ∈ stereoDom (j.pole i))
    (s : Fin 3) :
    (j.G x).inv.bil (grad4 ((j.sextant i n δ a b).lab 0) x)
      (grad4 ((j.sextant i n δ a b).lab s) x) = 0 := by
  have r := ((hv.beam_w i).dec_reg hp).thenPost (unsky_reg hs)
  let u (l : Pt) := j.unsky i l s
  rw [he, sextant_lab, show (j.sextant i n δ a b).lab s = (u ∘ (j.beam i).dec) ∘ j.echo (-n) from rfl,
    grad4_echo, grad4_echo]
  exact hv.label_null hp ((r.thenPost (contDiff_apply ℝ ℝ s).contDiffAt).diff le_top)

end Venue.Sound

structure Ballast (j : Job c) (i : j.Id) (n : ℤ) (H : ℝ) (z : Pt) : Prop where
  vista : j.Vista i n z
  param : MapJets (j.sextant_param i n) z H
  coord : MapJets (j.sextant_coord i n) (j.sextant_param i n z) H
  ref : Jets 5 j.base.pull (j.sextant_param i n z) H
  safe : Safe (j.base.pull (j.sextant_param i n z)) H

theorem Venue.Sound.sextant_optical {v : j.Venue} (hv : v.Sound)
    (he : ∀ x, j.G x = j.G (j.echo (-n) x)) {H : ℝ}
    (hδ : 0 < δ) (ht : a < b) (hs : b - a ≤ H)
    (h : ∀ z ∈ (j.sextant i n δ a b).box, j.Ballast i n H z) :
    (j.sextant i n δ a b).Optical H j.base.pull where
  width r := by
    cases r using Fin.cases with
    | zero => exact ht
    | succ s =>
      simp only [sextant, X.cons_succ]
      exact (sub_lt_self _ hδ).trans (lt_add_of_pos_right _ hδ)
  length := hs
  param z hz := (h z hz).param
  coord _ := by rintro ⟨z, hz, rfl⟩; exact (h z hz).coord
  time z _ := j.sextant_time i n z
  left _ hz := hv.vista_left (h _ hz).vista
  ref _ := by rintro ⟨z, hz, rfl⟩; exact (h z hz).ref
  safe _ := by rintro ⟨z, hz, rfl⟩; exact (h z hz).safe
  null _ := by
    rintro ⟨z, hz, rfl⟩
    have g := (h z hz).vista
    exact hv.sextant_null (x := j.sextant_param i n z) (he _) g.punct
      (by rw [hv.vista_code g]; exact j.sky_ok ..)

/-! ## Pricing the maps

Price the parameterization by `fly_fits`. This first requires
changing spatial label from stereographic to limiting-position
coordinates. Only the label has to stay bounded for this step;
the time can be arbitrarily early. -/

namespace Venue.Sound
open Gauge

variable {v : j.Venue} (hv : v.Sound)

private def rekey (v : j.Venue) (i : j.Id) (n : ℤ) (z : Pt) :=
  X.cons (j.echo (-n) z 0) ((v.sail i).store (j.sky i (X.tail z)))

include hv

private theorem rekey_ok (hz : j.Vista i n z) :
    X.tail (rekey v i n z) ∈ v.patch i (32*j.w) ∧ rekey v i n z 0 ≤ (j.beam i).hi := by
  refine ⟨?_, hz.time⟩
  rw [rekey, X.tail_cons]
  exact ⟨_, labels_mono hv.w32 hz.label, rfl⟩

private theorem rekey_germ (hz : j.Vista i n z) :
    v.fly i ∘ rekey v i n =ᶠ[𝓝 z] j.echo (-n) ∘ j.sextant_param i n := by
  have hs := ((hv.sail i).store _ (labels_mono hv.w32 hz.label)).2
  have hc := ((j.sky_reg i (X.tail z)).comp z X.contDiff_tail.contDiffAt).continuousAt
  filter_upwards [hc.eventually hs] with y hy
  simp only [Function.comp_apply, sextant_param, echo_neg_echo,
    Venue.fly, rekey, X.tail_cons, X.cons_zero]
  dsimp only [Function.comp_apply] at hy
  rw [hy (j.sky_ok i _).1]

variable {z : ℋ Pt} {n : ℋ ℤ} {y : X 3}
  (hz : Ev (j.Vista i n z)) (hy : Cv (X.tail z) y)
include hz hy

private theorem rekey_drift :
    ordinary.Drift ⊤ (rekey v i n) z 1 1 := by
  have hl : j.sky i y ∈ Labels (j.beam i).o (32*j.w) :=
    (hy.post (j.sky_reg i _).continuousAt).mem_closed (labels_compact _ _).isClosed
      (hz.mono fun h => labels_mono hv.w32 h.label)
  have g := (j.sky_reg i y).thenPost ((hv.sail i).store _ hl).1
  have I : ordinary.Drift ⊤ id z 1 1 := Drift.id
  have T : ordinary.Drift ⊤ (fun z => j.echo (-n) z 0) z 1 1 :=
    (I.add (Drift.const _)).clm (Axes.coord 0)
  have A : ordinary.Drift ⊤ X.tail z 1 1 := I.clm (X.tailL _)
  have S := (CvJet.fixed g hy).sym.drift.comp A.fits_one
  exact (T.prodMk S).clm (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

variable (hd : j.root.Deck j.D)
include hd

private theorem param_drift : ordinary.Drift ⊤ (j.sextant_param i n) z 1 1 := by
  let f : ℋ (Pt → Pt) := v.fly i ∘ rekey v i n
  have hf : ordinary.Fits ⊤ f z 1 (j.cost (f z)) :=
    (hv.fly_fits hd (hz.mono fun h => hv.rekey_ok h)).comp (hv.rekey_drift hz hy).fits_one
  have I : ordinary.Drift ⊤ (j.echo n) (f z) (j.cost (f z)) 1 := by
    refine (Drift.id.cost ?_).add (Drift.const _)
    intro s
    apply Dom.of_le
    evt [hz] with hz
    have a := hv.rekey_ok hz
    have h := (j.cost_mem hd.nest.sturdy.choose_spec.toSound
      (hv.avoids i (hv.fly_tube le_rfl a.1 a.2)) s).1
    simpa [f] using h.trans (le_abs_self _)
  refine (I.comp hf).congr ?_
  evt [hz] with hz
  filter_upwards [hv.rekey_germ hz] with z g
  exact ((congrArg (j.echo n) g).trans (j.echo_echo_neg ..)).symm

private theorem coord_drift (ha : Away (j.vertices j.w) (j.sextant_param i n z)) :
    let pt : ℋ Pt := j.sextant_param i n z
    ordinary.Drift ⊤ (j.sextant_coord i n) pt (j.cost pt) 1 := by
  intro pt
  have T : ordinary.Drift ⊤ (fun x : Pt => x 0) pt (j.cost pt) 1 := by
    refine Drift.coord_self 0 ?_
    simp only [j.cost_zero, mul_one]
    exact Dom.refl
  have hd' : ordinary.Sym ⊤ (j.code i n) pt (j.cost pt) 1 :=
    hv.dec_sym hd hv.w32 (hz.mono fun h => Beam.punct_tube h.punct) ha
  have hc : Cv (j.code i n pt) (j.sky i y) :=
    (hy.post (j.sky_reg i _).continuousAt).congr_ev (hz.mono fun h => (hv.vista_code h).symm)
  have S := (CvJet.fixed (unsky_reg (j.sky_ok ..)) hc).sym.drift.comp hd'.drift.fits_one
  exact (T.prodMk S).clm (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

end Venue.Sound

end Job
end

namespace Presented
open scoped Dominance Source.Config

open Robust
variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {f : ℋ Image}

variable (h : Presented v K p)
include h

variable {τ β : ℝ} (hp : Pace j τ β)

omit h [c.Ready] in
private theorem map_price {g : ℋ (Pt → Pt)} {z : ℋ Pt} {cost : ℋ (Fin 4 → ℝ)}
    (hp : Pace j τ β)
    (hf : ordinary.Drift 5 g z cost 1)
    (hc : ∀ s, K.Bd β (cost s)) :
    Ev (MapJets g z (K.val ^ τ)) := by
  have f := hf.of_ordinary.cost (P := K.g) (c' := fun _ => K.val ^ β) (fun s => by dominance only [hc s])
  have h : Ev (∀ w : List (Fin 4), w.length ≤ 5 → w ≠ [] → ‖pds w g z‖ ≤ K.val ^ τ) := by
    refine Ev.forall_words (fun w hw => ?_)
    by_cases he : w ≠ []
    · have b := f.bound w he (by exact_mod_cast hw)
      simp only [one_mul, List.map_const', List.prod_replicate] at b
      have : Ev (‖pds w g z‖ ≤ K.val ^ τ) := by dominance only [b, hp.pos, hp.rel, hw]
      exact this.mono fun h _ => h
    · exact Ev.all (fun h => (he h).elim)
  evt [hf.uc 5 (by norm_num), h] with hr h
  exact ⟨hr, fun w e l => h w l e⟩

omit [c.Ready] in
theorem echoG (n : ℤ) (x : Pt) : j.G x = j.G (j.echo n x) :=
  congrArg unpack (h.base_echo n x).symm

variable {i : j.Id} {z : ℋ Pt}
include hp

/-- Price on any box point where
* the echo has not run beyond the reference estimates,
* away from beam vertices,
* and not too deep. -/
theorem ballast {n : ℋ ℤ} {y : X 3}
    (hz : Ev (j.Vista i n z)) (hy : Cv (X.tail z) y)
    (ht : Ev (j.sextant_param i n z ∈ Cyl.tube 1))
    (ha : Job.Away (j.vertices j.w) (j.sextant_param i n z))
    (hd : K.Lo (-β) (j.ρ (j.sextant_param i n z))) :
    Ev (j.Ballast i n (K.val ^ τ) z) := by
  let x : ℋ Pt := j.sextant_param i n z
  obtain ⟨hr, hf⟩ := h.deck.pull_origin ht
  have hr : Ev (Jets 5 j.base.pull x (K.val ^ τ)) :=
    set_jets (hr.lower (by budget c [])).of_ordinary (by dominance only [hp.pos])
  change Fleet _ at hf
  have hv := h.guard.toSound
  have hx : Ev (x ∈ j.D.punct) := hz.mono fun h => hv.vista_punct_domain h
  have fee (s) : K.Bd β (j.cost x s) := by
    have h : Ev (j.cost x s ∈ Icc 1 (j.ρ x)⁻¹) :=
      hx.mono fun hx => j.cost_mem h.soundD hx s
    simp only [mem_Icc, Ev.and_iff] at h
    change K.Lo (-β) (j.ρ x) at hd
    dominance only [hd, h.1, h.2]
  have h₁ := map_price (K := K) hp ((hv.param_drift hz hy h.deck).lower le_top) (fun s => by
    simp only [Pi.one_apply]; dominance only [hp.positive])
  have h₂ := map_price hp ((hv.coord_drift hz hy h.deck ha).lower le_top) fee
  evt [hz, h₁, h₂, hr, hf.safe (K := K) hp.pos] with hz h₁ h₂ hr hs
  exact ⟨hz, h₁, h₂, hr, hs⟩

/-! ## Patch away from the nodes and cusp -/

structure Fix (j : Job c) (x : Pt) (i : j.Id) (n : ℤ) : Prop where
  base : x ∈ j.arena
  punct : j.echo (-n) x ∈ (j.beam i).punct j.G 0
  away (z : ℋ Pt) : Cv z x → Job.Away (j.vertices j.w) z

variable {u : Pt}

omit hp in
private theorem get_fix (hu : u ∈ j.arena) (hn : u ∉ j.nodes)
    (hf : Resolves j K p f) {x : ℋ Pt} (hc : Cv x u)
    (hx : Ev (x ∈ j.D.wedge)) (ha : Ev (amber K.val (Pinned.eqn p x) (Pinned.eqn j.base x))) :
    ∃ i n, Fix j u i n := by
  have hv := h.guard.toSound
  obtain ⟨hx, hs⟩ := h.amber_shines hx hf ha (h.away_cv hc hn)
  have hl : u ∈ j.lines := by
    by_contra bad
    obtain ⟨_, hu, he⟩ := hf.dark_nhds h.deck hv hu.2 bad
    apply Ev.not_iff.mp hs
    evt [he, hc.ev hu, hx.1] with he hu hx
    exact he ⟨hu, hx⟩
  have ha : u ∉ j.vertices j.w := by
    obtain ⟨ε, hε, ha⟩ := (hf.support x hx hs).1.2.1
    intro bad
    exact Ev.not_iff.mp (ha.mono fun h => not_lt_of_ge (h _ bad))
      (hc (ball_mem_nhds u hε))
  obtain ⟨i, n, hl⟩ := hl
  refine ⟨i, n, hu, ?_, fun _ hz => Job.Away.cv (hv.vertices_closed h.deck hv.w32) hz ha⟩
  refine (((hv.beam_w i).mono hv.pos.le).punct_or hl).resolve_right ?_
  rintro ⟨ht, he⟩
  exact hn ⟨i, n, _, he.symm, ht⟩

section

variable {n : ℤ} (hl : Fix j u i n)
include hl

local notation "center" => (X.cons (u 0) (j.ctr i))

section
omit hp [c.Ready]

private theorem rear_punct : j.echo (-n) u ∈ (j.beam i).punct j.G j.w :=
  Beam.punct_mono h.guard.pos.le hl.punct

private theorem rear_time : j.echo (-n) u 0 < (j.beam i).hi :=
  (h.guard.beam_w i).time_lt (Beam.punct_tube (h.rear_punct hl))
    (subset_closure ((j.echo_arena h.deck _).mpr hl.base))

private theorem rear_code : (j.beam i).dec (j.echo (-n) u) = (j.beam i).o :=
  dist_le_zero.mp (((h.guard.beam_w i).mono h.guard.pos.le).mem hl.punct).2

private theorem rear_gap : j.echo (-n) u 0 ≠ (j.beam i).o 0 := by
  simpa only [Beam.phase, h.rear_code hl] using (h.guard.beam_w i).ne (h.rear_punct hl)

private theorem center_param : j.sextant_param i n center = u := by
  have e := (h.guard.beam_w i).fire_dec (h.rear_punct hl)
  rw [h.rear_code hl] at e
  rw [Job.sextant_param, X.tail_cons, h.guard.sky_ctr]
  exact (congrArg (j.echo n) e).trans (j.echo_echo_neg ..)

private theorem rear_near {x : ℋ Pt} (hx : Cv x u) :
    Ev (j.echo (-n) x ∈ (j.beam i).punct j.G j.w) ∧ Cv (j.code i n x) (j.beam i).o := by
  have g := h.guard.beam_w i
  have hc := hx.post (j.echo_reg (-n) _).continuousAt
  refine ⟨hc ?_, ?_⟩
  · exact mem_interior_iff_mem_nhds.mp (g.punct_interior h.guard.pos hl.punct (h.rear_time hl))
  · exact h.rear_code hl ▸ hc.post (g.dec_reg (h.rear_punct hl)).continuousAt

private theorem rear_phase : CAt ⊤ ((j.beam i).phase ∘ j.echo (-n)) u :=
  (j.echo_reg _ _).thenPost ((h.guard.beam_w i).phase_reg (h.rear_punct hl))

include hp

private theorem rear_depth {x : ℋ Pt} (hx : Cv x u) : K.Lo (-β) (j.ρ x) := by
  obtain ⟨a, ha, hr⟩ := j.ρ_cv h.soundD hl.base.2 hx
  have hb : Ev (a/2 ≤ j.ρ x) := hr (le_mem_nhds (half_lt_self ha))
  dominance only [ha, hb, hp.positive]

private theorem rear_channel (x : ℋ Pt) (hx : Cv x u) (hd : Ev (x ∈ j.D.wedge)) :
    Robust.Channel j K β x ((j.beam i).phase ∘ j.echo (-n)) := by
  have ht : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w) :=
    (h.rear_near hl hx).1.mono fun h => Beam.punct_tube h
  have hv := h.guard.toSound
  have ht' := ht.mono (q := j.echo (-n) x ∈ (j.beam i).tube j.G (32*j.w)) fun h => Beam.tube_mono hv.w32 h
  have ha := hl.away _ hx
  have ho : j.Optic x := by
    refine ⟨⟨?_, ?_⟩, ha, ht.mono fun h => ⟨i, n, h⟩⟩
    · evt [hd, ht']
      exact ⟨hd, (j.echo_punct (-n)).mp (hv.avoids i ht')⟩
    · exact ha.mono (Job.vertices_mono hv.pos.le)
  exact ⟨ho, h.rear_depth hp hl hx, i, n, Ev.all rfl, ht⟩

omit hp in
private theorem center_vista : ∀ᶠ y in 𝓝 center, j.Vista i n y := by
  have c := h.guard.toSound
  have ht : j.echo (-n) center 0 < (j.beam i).hi := h.rear_time (u := u) hl
  have he : j.echo (-n) center 0 ≠ X.tail center 0 := by
    rw [X.tail_cons]
    exact h.rear_gap (u := u) hl
  have hc := ((continuous_apply 0).continuousAt.comp
    (j.echo_reg (-n) center).continuousAt)
  obtain ⟨δ, hδ, hw⟩ := c.lens_width i
  have y : Tendsto X.tail (𝓝 center) (𝓝 (j.ctr i)) := by
    simpa using X.continuous_tail.tendsto center
  filter_upwards [y (closedBall_mem_nhds _ hδ), hc.eventually (ge_mem_nhds ht),
    (hc.sub ((continuous_apply 0).comp X.continuous_tail).continuousAt).eventually_ne
      (sub_ne_zero.mpr he)]
    with z hz ht hn
  exact ⟨hw _ hz, ht, sub_ne_zero.mp hn⟩

end

local notation "box(" d ")" => (j.sextant i n d (u 0 - d) (u 0 + d))

private theorem fixed_lens (P : ℋ (Pt → Prop))
    (hh : ∀ x : ℋ Pt, Cv x u → Ev (P x)) :
    ∃ d : ℝ, 0 < d ∧ Ev (
      box(d).Optical (K.val ^ τ) j.base.pull ∧
      box(d).image ⊆ Cyl.tube 1 ∧ ∀ x ∈ box(d).image, P x) := by
  refine Spillover.right (p := fun d => box(d).Optical (K.val ^ τ) j.base.pull ∧
      box(d).image ⊆ Cyl.tube 1 ∧ ∀ x ∈ box(d).image, P x) ?_
  intro d hc hd
  have hbox : Ev (∀ z ∈ box(d).box,
      j.Ballast i n (K.val ^ τ) z ∧ box(d).param z ∈ Cyl.tube 1 ∧ P (box(d).param z)) := by
    refine Ev.forall_imp.mpr fun z hz => ?_
    have cz : Cv z center := by
      apply tiny_ball hc
      evt [hd, hz] with hd hz
      obtain ⟨⟨ht, ht'⟩, htail⟩ := (Job.sextant_box hd).mp hz
      rw [mem_closedBall, dist_pt, X.cons_zero, X.tail_cons]
      exact max_le (abs_le.mpr ⟨by linarith only [ht], by linarith only [ht']⟩)
        (by simpa [dist_eq_norm] using htail)
    have v₀ := (h.center_vista hl).self_of_nhds
    have cp : ContinuousAt (j.sextant_param i n) center :=
      (((h.guard.param_drift (Ev.all v₀) cv_const h.deck).uc 0 le_top).exists.choose_spec).continuousAt
    have cx : Cv (j.sextant_param i n z) u :=
      (cz.post cp).trans_eq (congrArg _ (h.center_param hl))
    have rad : Continuous Cyl.rad := continuous_len.comp X.continuous_tail
    have lt : Cyl.rad u < 1 := (h.soundD.bounded hl.base.1.1).trans_lt (by norm_num)
    have ht : Ev (j.sextant_param i n z ∈ Cyl.tube 1) :=
      cx (rad.continuousAt (ge_mem_nhds lt))
    exact Ev.and (h.ballast hp (cz.ev (h.center_vista hl))
      (cz.post X.continuous_tail.continuousAt) ht
      (hl.away _ cx) (h.rear_depth hp hl cx)) (Ev.and ht (hh _ cx))
  have gt : Ev (2 ≤ (K.val ^ τ)) := by dominance only [hp.pos]
  evt [hd, hc.ev (ge_mem_nhds zero_lt_one), hbox, gt] with hd h₁ hb gt
  refine ⟨h.guard.sextant_optical (h.echoG _) hd (by linarith only [hd]) (by linarith only [h₁, gt])
    (fun z hz => (hb z hz).1), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hb z hz).2.1
  · rintro _ ⟨z, hz, rfl⟩
    exact (hb z hz).2.2

private theorem fixed_patch (hn : u ∉ j.nodes)
    (hf : Resolves j K p f) :
    PatchTest j K.val (K.val ^ τ) p u := by
  have hc := h.rear_channel hp hl
  obtain ⟨q, s, φ, ⟨M, hM⟩, hg⟩ := h.line_light hp hf hl.base.1 hn
    ((h.rear_phase hl).lower le_top) hc
  obtain ⟨d, hd, ht⟩ := h.fixed_lens hp hl
    (Calibrated K.val (K.val ^ τ) j.base.pull s ((j.beam i).phase ∘ j.echo (-n)) φ q)
    (fun x hx => (hg x hx).1)
  refine ⟨q, M, hM, ?_⟩
  intro a b W ha hb hsl hw
  have domain (x : ℋ Pt) (hx : Ev (x ∈ closure W)) : Ev (x ∈ j.D.wedge) := by
    evt [hx, hsl]
    exact (hsl hx).1
  have lo : u 0 - d < u 0 := sub_lt_self _ hd
  have hi : u 0 < u 0 + d := lt_add_of_pos_right _ hd
  have hH : Cv ((K.val ^ τ)⁻¹) 0 := cv_zero_iff.mpr (by dominance only [hp.pos])
  have near (x : ℋ Pt) (hx : Ev (x ∈ closure W)) :
      Ev (box(d).margin x (K.val ^ τ)⁻¹) ∧ Ev (x ∈ interior box(d).image) := by
    obtain ⟨h₁, h₂⟩ := h.rear_near hl (hw x hx)
    rw [← Ev.and_iff]
    have t := (hw x hx).post (continuous_apply 0).continuousAt
    evt [h.guard.sextant_near (a := u 0-d) (b := u 0+d) hd h₁ h₂ hH,
      t.ev (Ioo_mem_nhds lo hi)] with hn ht
    exact ⟨hn.1, hn.2 ht⟩

  let r : ℋ Packet := bundle box(d) s φ f
  have hr : Ev (ReadyPacket j K.val (K.val ^ τ) p q a b W r) := by
    refine h.packet_ready hp hf (ht.mono fun h => h.1) (hb.ev (gt_mem_nhds hi))
      (ht.mono fun h => h.2.1)
      ((ha.ev (lt_mem_nhds lo)).mono fun h => Or.inl h)
      (fun x hx => ?_) (fun x hx _ => ?_)
    · evt [ht, hx]
      exact ht.2.2 _ hx
    · exact ⟨hc x (hw x hx) (domain x hx),
        ((hg x (hw x hx)).2 (domain x hx)).mono fun h => h.2,
        fun _ => (near x hx).1⟩

  have hs : Ev (∀ x ∈ closure W,
      q x = replacePot (Pinned.eqn p) (Pinned.eqn j.base) x ∧ x ∈ interior r.image) := by
    refine Ev.forall_imp.mpr fun x hx =>
      Ev.and (((hg x (hw x hx)).2 (domain x hx)).mono fun h => h.1) (near x hx).2
  evt [hs, hr]
  refine ⟨{r}, finite_singleton _, ?_, ?_, ?_⟩
  · simp [PairwiseDisjoint]
  · simpa only [mem_singleton_iff, forall_eq]
  · intro x hx _
    exact ⟨(hs x hx).1, fun _ => ⟨r, rfl, (hs x hx).2⟩⟩

end

/-- A single packet suffices at any ordinary point away from the
nodes and cusp. In fact either no packet is needed, or we are
right on an echo of a central ray. -/
theorem regular_patch (hf : Resolves j K p f)
    (hu : u ∈ j.arena) (hn : u ∉ j.nodes) :
    PatchTest j K.val (K.val ^ τ) p u := by
  by_cases hs : ∃ x : ℋ Pt, Cv x u ∧ Ev (x ∈ j.D.wedge) ∧
      Ev (amber K.val (Pinned.eqn p x) (Pinned.eqn j.base x))
  · obtain ⟨_, hc, hx, ha⟩ := hs
    obtain ⟨_, _, hl⟩ := h.get_fix hu hn hf hc hx ha
    exact h.fixed_patch hp hl hn hf
  · exact h.quiet_patch hu.1 hn hs _

end Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
