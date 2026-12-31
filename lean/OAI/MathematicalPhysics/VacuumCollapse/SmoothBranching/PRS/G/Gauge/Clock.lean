module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Tail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Fixing the cylindrical clock

Clock step of `Gauge.Step` for the diamond representation (PRS VI.A.1).
Given the completed wings (`Prepared`), we have two inputs on them:

* `Ribbon`, coordinates for the horizontal seam. The wing charts
  in this file are outward-oriented; thus the Ribbon symmetry,
  reversing time and keeping space fixed, is for gluing the wings.
* `Tail`, exact cylinder coordinates near spatial infinity; also,
  symmetrically, the map to be applied to the seam coordinates.

Here we build through the whole of each wing an outward cylinder
time coordinate and accompanying spatial coordinates. This is an
explicit choice made to obtain the cylindrical gauge; we have
leeway with the foliation, provided we get temporality, smooth
dependence and compatibility with our static and core markings.

Result `makeClockAPI`: we have the `Sketch` of the cylindrical
gauge, also in affine coordinates near the vertex. From now on
the time and markings are set; the remaining adjustment to the
cylinder is by changes of spatial coordinates *only*.

## Guide

In a completed wing, write s for bent time. We need a new clock
on this wing, from 0 at the base to π at the vertex. We'll make
it jointly with a local diffeomorphism to cylinder coordinates
(working in time × spatial normal coordinates extended as
ℝ × ℝ³; we won't fit it all into the actual diamond yet).

* `Good` specifies an open first-order inequality (at regular
  sliced points). It makes the clock temporal; and on level sets
  of the new clock it requires spatial positivity: if y denotes
  spatial coordinates and z the new ones, then dy(h) · dz(h)
  is positive on nonzero tangent vectors.
* The Ribbon (after mapping) covers the base, the Tail covers a
  punctured neighborhood of spatial infinity; they overlap
  through. Combine to preliminary coordinates `Setup.P`, good on
  a collar by openness near the compact part and explicit form
  near the singularity. On this collar they already fit in the
  diamond. Write T for this clock.
* To get coordinates on the whole wing, use an affine chart
  (`high`) with time H, a positive affine function of s, and a
  spatial translation to center the vertex. H is bounded below by
  a uniform positive constant, as is T on the collar frontier.
  Choose a smaller scale e (`Setup.window`).
* Blend to get `Setup.Window.L`. The new clock on the collar is
  `S = T + cutoff(T) * (H−T)`, transitioning from T to H across
  times [2e,3e]. Spatial coordinates use S cutoffs: start with
  the P coordinates, undo to original y over [e,2e], and switch
  on the translation over [2e,3e]. Thus outside the collar we
  just use the affine chart.
* `Blended.good`: the time derivative gets a *good* error by
  design. Spatial positivity only tests within time levels;
  and while changing over from P spatial coordinates, we're
  still in P time. So it follows by convexity.
* Finally the radial test `Setup.Window.radial`, key to later
  adjustments to fit the diamond. At face points other than
  vertex, the radial spatial vector of these coordinates
  (at fixed time) must point strictly out of our wing. For
  points in the compact cap K this follows from `AxisStar`
  (the collar doesn't meet this part of the face). Otherwise
  we're in the early part s < 0 of the face, where we can see
  it using the explicit end formulas and the design of the
  spatial interpolation (`Blended.outward`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Clock

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith TangentTactic

open Set Filter
open CapWing Cabinet
open scoped ContDiff Topology Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section Analysis
open SmoothBranching.Extensions

/-! ### The derivative inequality -/

def vertical : V 4 := Pi.single 0 1

lemma vertical_zero : vertical 0 = 1 := Pi.single_eq_same _ _

lemma splitTime (h : V 4) (hz : sp h = 0) : h = h 0 • vertical := by
  conv_lhs => rw [← tx_sp h, hz]
  simp [vertical, ← tx_single_zero, ← tx_smul]

/-- First-order test. Spatial positivity tests nonzero vectors
tangent to a time level. Speed ensures such vectors indeed aren't vertical.
Temporality tested in a sliced coordinate space (our formulation doesn't
require decided regularity at the core). -/
structure Good (g : Mat 4 4) (D : V 4 →L[ℝ] V 4) : Prop where
  speed : 0 < D vertical 0
  temporal {h : V 4} : 0 < h 0 → bil g h h ≤ 0 → 0 < D h 0
  slice {h : V 4} : h ≠ 0 → D h 0 = 0 → 0 < sp h ⬝ᵥ sp (D h)

variable {g : Mat 4 4} {D : V 4 →L[ℝ] V 4} {p h : V 4}

lemma Good.injective (hg : Good g D) : Function.Injective D := by
  rw [injective_iff_map_eq_zero D]
  intro h hh
  by_contra ne
  simpa [hh] using hg.slice ne (by rw [hh]; rfl)

lemma sp_ne (hs : 0 < D vertical 0) (hh : h ≠ 0) (hz : D h 0 = 0) : sp h ≠ 0 := by
  intro e
  rw [splitTime h e, map_smul, Pi.smul_apply, smul_eq_mul] at hz
  apply hh
  rw [splitTime h e, (mul_eq_zero.mp hz).resolve_right hs.ne', zero_smul]

lemma Good.of_unit (hs : 0 < D vertical 0)
    (ht : ∀ h, bil g h h ≤ 0 → ‖h‖ = 1 → 0 < h 0 → 0 < D h 0)
    (hx : ∀ h, ‖h‖ = 1 → D h 0 = 0 → 0 < sp h ⬝ᵥ sp (D h)) : Good g D where
  speed := hs
  temporal {h} hh hb := by
    have ne : h ≠ 0 := by rintro rfl; exact lt_irrefl (0:ℝ) hh
    obtain ⟨r, hr, hu⟩ := exists_pos_smul_unit ne
    have hb' : bil g (r • h) (r • h) ≤ 0 := by
      rw [bil_smul_left, bil_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le (mul_nonpos_of_nonneg_of_nonpos hr.le hb)
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hr] using
      ht _ hb' hu (mul_pos hr hh)
  slice {h} hh hz := by
    obtain ⟨r, hr, hu⟩ := exists_pos_smul_unit hh
    simpa only [map_smul, sp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_pos_iff_of_pos_left hr] using hx _ hu (by rw [map_smul, Pi.smul_apply, hz, smul_zero])

lemma Good.persists {I : Type} {L : Filter I}
    {metric : I → Mat 4 4} {jet : I → V 4 →L[ℝ] V 4}
    (h : Good g D) (hs : Sliced g)
    (hm : Tendsto metric L (𝓝 g)) (hj : Tendsto jet L (𝓝 D)) :
    ∀ᶠ i in L, Good (metric i) (jet i) := by
  have he (v : V 4) : Tendsto (fun z => jet z.1 z.2) (L ×ˢ 𝓝 v) (𝓝 (D v)) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (D, v)).comp
      ((hj.comp tendsto_fst).prodMk_nhds tendsto_snd)
  have h1 : ∀ᶠ i in L, ∀ v, bil (metric i) v v ≤ 0 → ‖v‖ = 1 → 0 < v 0 → 0 < jet i v 0 := by
    refine eventually_forall_bil_unit hm fun v hb hu => ?_
    rcases lt_or_ge (v 0) 0 with hv | hv
    · filter_upwards [(tendsto_snd.apply_nhds 0).eventually (gt_mem_nhds hv)]
        with _ hv he using (lt_asymm hv he).elim
    have hv' := hs.causal_pos (hs.causal_iff.mpr ⟨hb, hv⟩) (ne_zero_of_norm_one hu)
    exact (((he v).apply_nhds 0).eventually (lt_mem_nhds (h.temporal hv' hb))).mono fun _ hz _ => hz
  have h2 : ∀ᶠ i in L, ∀ v, ‖v‖ = 1 → jet i v 0 = 0 → 0 < sp v ⬝ᵥ sp (jet i v) := by
    refine eventually_forall_unit fun v hu => ?_
    rcases eq_or_ne (D v 0) 0 with hv | hv
    · have ht : Tendsto (fun z => sp z.2 ⬝ᵥ sp (jet z.1 z.2)) (L ×ˢ 𝓝 v)
          (𝓝 (sp v ⬝ᵥ sp (D v))) :=
        ((continuous_sp.tendsto v).comp tendsto_snd).dotProduct
          ((continuous_sp.tendsto _).comp (he v))
      exact (ht.eventually (lt_mem_nhds (h.slice (ne_zero_of_norm_one hu) hv))).mono
        fun _ hz _ => hz
    · exact (((he v).apply_nhds 0).eventually_ne hv).mono fun _ hn hz => (hn hz).elim
  have ht : Tendsto (fun i => jet i vertical) L (𝓝 (D vertical)) :=
    ((continuous_id.clm_apply continuous_const).tendsto D).comp hj
  filter_upwards [(ht.apply_nhds 0).eventually (lt_mem_nhds h.speed), h1, h2] with
    _ hs h1 h2 using Good.of_unit hs h1 h2

lemma dot_self_pos {v : V 3} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  rad_sq v ▸ pow_pos (rad_pos_iff.mpr hv) _

lemma Good.flat {c : ℝ} (hc : 0 < c) (hd : ∀ h, D h = tx (c * h 0) (sp h)) :
    Good g D := by
  have hs : 0 < D vertical 0 := by simpa only [hd, tx_zero, vertical_zero, mul_one] using hc
  refine ⟨hs, fun {h} hh _ => ?_, fun {h} hh hz => ?_⟩
  · rw [hd, tx_zero]
    exact mul_pos hc hh
  · rw [hd, sp_tx]
    exact dot_self_pos (sp_ne hs hh hz)

/-! ### Seam test

For a chart prescribed on the whole base, temporal and spatial positivity
there can be read off without mixed derivative estimates.
-/

lemma decompose_point (R : ℝ) (q : V 4) : depth R q • vertical + base R (sp q) = q := by
  simp [vertical, ← tx_single_zero, ← tx_smul, base, ← tx_add, depth]

lemma decompose [Static.API] {R : ℝ} (hR : 20000 < R) (h : V 4) :
    h = fderiv ℝ (depth R) p h • vertical + fderiv ℝ (base R) (sp p) (sp h) := by
  -- Differentiate the decomposition of a point into depth and its projection.
  have ht := HasTan.id p h
  have hd := HasTan.of_diff (v := h) ((depth_cd hR).differentiable (by simp) p)
  have hb := HasTan.of_diff (v := sp h) ((base_cd hR).differentiable (by simp) (sp p))
  have step := ((hd.smul (.const p h vertical)).add (ht.sp.comp hb)).eq
  have e : (fun q => depth R q • vertical + base R (sp q)) = (fun q => q) := by
    exact funext (decompose_point R)
  simpa only [e, ht.eq, smul_zero, add_zero] using step

lemma Good.atBase [Static.API] {R : ℝ} (hR : 20000 < R)
    {P : V 4 → V 4} {f : V 3 → V 3} {y : V 3}
    (hp : DifferentiableAt ℝ P (base R y)) (hf : DifferentiableAt ℝ f y)
    (hb : ∀ z, P (base R z) = tx 0 (f z))
    (hfpos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ fderiv ℝ f y v)
    (hs : 0 < fderiv ℝ P (base R y) vertical 0)
    (ht : ∀ h : V 4, 0 < h 0 → bil g h h ≤ 0 → 0 < fderiv ℝ (depth R) (base R y) h) :
    Good g (fderiv ℝ P (base R y)) := by
  let p := base R y
  let D := fderiv ℝ P p
  have trace (v) : D (fderiv ℝ (base R) y v) = tx 0 (fderiv ℝ f y v) := by
    have hb' := HasTan.of_diff (v := v) ((base_cd hR).differentiable (by simp) y)
    have he := (hb'.comp (HasTan.of_diff hp)).eq
    rw [show (fun z => P (base R z)) = _ from funext hb,
      ((HasTan.const y v 0).tx (.of_diff hf)).eq] at he
    exact he.symm
  have calcD (h) : D h = fderiv ℝ (depth R) p h • D vertical + tx 0 (fderiv ℝ f y (sp h)) := by
    conv_lhs => rw [decompose (p := p) hR h, map_add, map_smul, sp_base, trace]
  have ctime (h) : D h 0 = fderiv ℝ (depth R) p h * D vertical 0 := by
    conv_lhs => rw [calcD h, Pi.add_apply, tx_zero, add_zero, Pi.smul_apply, smul_eq_mul]
  change Good g D
  refine ⟨hs, fun {h} h0 hh => ?_, fun {h} hh hz => ?_⟩
  · rw [ctime]
    exact mul_pos (ht _ h0 hh) hs
  · have hn := sp_ne hs hh hz
    rw [ctime] at hz
    rw [calcD, (mul_eq_zero.mp hz).resolve_right hs.ne', zero_smul, zero_add, sp_tx]
    exact hfpos _ hn

variable {X : Type} [TopologicalSpace X] {x : X}

lemma positive_atBase [Static.API] {R : ℝ} (hR : 20000 < R)
    {P : X → V 4 → V 4} {y : V 3} (hp : Through P x (base R y))
    (hb : ∀ u z, P u (base R z) 0 = 0)
    (hs : 0 < fderiv ℝ (P x) (base R y) vertical 0) :
    ∀ᶠ z in 𝓝 (x, base R y), 0 < depth R z.2 → 0 < P z.1 z.2 0 := by
  let L := 𝓝[{z : X × V 4 | 0 < depth R z.2}] (x, base R y)
  have hu : Tendsto Prod.fst L (𝓝 x) := continuous_fst.continuousWithinAt
  have hq : Tendsto Prod.snd L (𝓝 (base R y)) := continuous_snd.continuousWithinAt
  have hr : Tendsto (fun z => base R (sp z.2)) L (𝓝 (base R y)) := by
    simpa only [Function.comp_def, sp_base] using
      (((base_cd hR).continuous.comp continuous_sp).tendsto _).comp hq
  have hd : ∀ᶠ z in L, 0 < depth R z.2 := self_mem_nhdsWithin
  have he : Tendsto (fun z => (depth R z.2)⁻¹ • (z.2 - base R (sp z.2))) L (𝓝 vertical) :=
    tendsto_const_nhds.congr' (hd.mono fun z hz => by
      dsimp only
      rw [← eq_sub_iff_add_eq.mpr (decompose_point R z.2), inv_smul_smul₀ hz.ne'])
  have ht := (((hp.tends.reindex hu).of_le (by simp)).tendsto_smul_sub
    (c := fun z => (depth R z.2)⁻¹) hr hq he).apply_nhds 0
  suffices ∀ᶠ z in L, 0 < P z.1 z.2 0 from eventually_nhdsWithin_iff.mp this
  filter_upwards [hd, ht.eventually (lt_mem_nhds hs)] with z hz (h : 0 < _)
  rwa [Pi.smul_apply, Pi.sub_apply, hb, sub_zero, smul_eq_mul,
    mul_pos_iff_of_pos_left (inv_pos.mpr hz)] at h

/-! ### Affine high-time chart -/

/-- Constant speed depending on the tip. -/
def rate (v : V 4) : ℝ := π / (v 0 + 4)

def H (v p : V 4) : ℝ := rate v * (p 0 + 4)

def high (v p : V 4) : V 4 := tx (H v p) (sp p - sp v)

section

variable {R : ℝ} {w : CapWing}

lemma rate_pos (hw : w.Sound R) : 0 < rate w.v :=
  div_pos Real.pi_pos (by rarith [hw.shape.time_pos])

lemma rate_le_H [Static.API] (hw : w.Sound R) (hp : p ∈ w.area R) :
    rate w.v ≤ H w.v p := by
  have hd := hw.depth_nonneg hp
  unfold depth at hd
  exact le_mul_of_one_le_right (rate_pos hw).le
    (by rarith [hd, (height_bounds hw.radius (sp p)).1])

lemma H_vertex (hw : w.Sound R) : H w.v w.v = π :=
  div_mul_cancel₀ _ (by rarith [hw.shape.time_pos])

lemma H_lt (hw : w.Sound R) (hp : p ∈ w.area R) (hne : p ≠ w.v) :
    H w.v p < π := by
  rw [← H_vertex hw]
  exact mul_lt_mul_of_pos_left (by rarith [hw.last hp hne]) (rate_pos hw)

end

lemma tanH (v p h) : HasTan p h (H v) (rate v * h 0) := by
  unfold H
  tangent_deriv
  simp

lemma dhigh (v p h) : fderiv ℝ (high v) p h = tx (rate v * h 0) (sp h) := by
  simpa only [sub_zero] using!
    ((tanH v p h).tx ((HasTan.id p h).sp.sub (.const _ _ (sp v)))).eq

section

variable {v : X → V 4}

structure Tips (v : X → V 4) : Prop where
  cont : Continuous v
  pos (x : X) : 0 < v x 0

lemma Tips.rate_cont (hv : Tips v) : Continuous (fun u => rate (v u)) :=
  continuous_const.div ((t_cd.continuous.comp hv.cont).add continuous_const)
    fun u => show v u 0 + 4 ≠ 0 by rarith [hv.pos u]

lemma Tips.H_through (hv : Tips v) : Through (fun u => H (v u)) x p :=
  .of_forall fun z =>
    (tendsCAt_const (hv.rate_cont.tendsto z.1)).mul
      (t_cd.contDiffAt.tendsCAt.add tendsCAt_fixed)

lemma Tips.high_through (hv : Tips v) : Through (fun u => high (v u)) x p := by
  filter_upwards [hv.H_through] with z hz
  exact (hz.prodMk ((tendsCAt_id.clm (spCLM 3)).sub
    (tendsCAt_const (hv.cont.sp.tendsto z.1)))).clm (txCLE 3).toContinuousLinearMap

end

/-! ### Joining the charts

`P` will be the preliminary low-time chart, a good coordinate system
on a collar of the base together with spatial infinity. We first use a
monotone cutoff according to P-time to transition to the affine high
time H, which is *larger* in the transition region; positivity properties
of both clocks pass to the result. According to the new clock we blend the
spatial coordinates:

* first remove any distortion at low times, before switching clocks;
* then translate relative to the tip.

This gives invertibility via spatial positivity on time levels; for the
radial test on early scri we show that a ray in target space must correspond
to increasing radius in our original coordinates (during the first blend
use both spatial positivity and radiality of the preliminary coordinates;
during the second, use the smallness of the translation).
-/

def cut (e i s : ℝ) : ℝ := Real.smoothTransition (s / e - i)

def S (e : ℝ) (v : V 4) (P : V 4 → V 4) (p : V 4) : ℝ :=
  P p 0 + cut e 2 (P p 0) * (H v p - P p 0)

def blend (e : ℝ) (v : V 4) (P : V 4 → V 4) (p : V 4) : V 4 :=
  let s := S e v P p
  tx s ((1 - cut e 1 s) • sp (P p) + cut e 1 s • sp p - cut e 2 s • sp v)

variable {e i s : ℝ}

lemma cut_bounds (e i s) : cut e i s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cut_zero (he : 0 < e) (hs : s ≤ i * e) : cut e i s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ he).mpr hs))

lemma cut_one (he : 0 < e) (hs : (1+i)*e ≤ s) : cut e i s = 1 :=
  Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr ((le_div_iff₀ he).mpr hs))

lemma cut_cd (e i) : ContDiff ℝ ∞ (cut e i) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const e).sub contDiff_const)

lemma cut_deriv_nonneg (he : 0 < e) (i s) : 0 ≤ deriv (cut e i) s := by
  refine Monotone.deriv_nonneg fun _ _ h => Real.smoothTransition.monotone ?_
  exact sub_le_sub (div_le_div_of_nonneg_right h he.le) le_rfl

lemma tan_cut (e i) {f : V 4 → ℝ} {a : ℝ} (hf : HasTan p h f a) :
    HasTan p h (fun q => cut e i (f q)) (deriv (cut e i) (f p) * a) := by
  refine hf.comp ⟨(cut_cd e i).differentiable (by simp) _, ?_⟩
  rw [mul_comm, ← smul_eq_mul, deriv, ← map_smul, smul_eq_mul, mul_one]

lemma Tips.blend_through (e) {v : X → V 4} {P : X → V 4 → V 4}
    (hv : Tips v) (hp : Through P x p) :
    Through (fun u => blend e (v u) (P u)) x p := by
  filter_upwards [hv.H_through, hp] with z hH hp
  have ht := hp.post t_cd.contDiffAt
  have hs := ht.add ((ht.post (cut_cd e 2).contDiffAt).mul (hH.sub ht))
  have ha := hs.post (cut_cd e 1).contDiffAt
  have hb := hs.post (cut_cd e 2).contDiffAt
  have hj := ((tendsCAt_fixed (c := 1)).sub ha).smul (hp.clm (spCLM 3))
  have hk := ha.smul (tendsCAt_id.clm (spCLM 3))
  have hl := hb.smul (tendsCAt_const (hv.cont.sp.tendsto z.1))
  exact (hs.prodMk ((hj.add hk).sub hl)).clm (txCLE 3).toContinuousLinearMap

variable {v : V 4} {P L : V 4 → V 4}

lemma blend_low (he : 0 < e) (ht : P p 0 ≤ e) : blend e v P p = P p := by
  have ha : cut e 1 (P p 0) = 0 := cut_zero he (by rarith [ht])
  have hb : cut e 2 (P p 0) = 0 := cut_zero he (by rarith [ht, he])
  simp [blend, S, ha, hb]

lemma blend_high (he : 0 < e) (ht : 3*e ≤ P p 0) (hv : 3*e ≤ H v p) :
    blend e v P p = high v p := by
  have hs : S e v P p = H v p := by
    rw [S, cut_one he (by rarith [ht]), one_mul, add_sub_cancel]
  have ha : cut e 1 (H v p) = 1 := cut_one he (by rarith [he, hv])
  have hb : cut e 2 (H v p) = 1 := cut_one he (by rarith [hv])
  simp [blend, hs, ha, hb, high]

lemma convex_pos {a t u : ℝ} (ha : a ∈ Icc 0 1) (ht : 0 < t) (hu : 0 < u) :
    0 < (1-a)*t + a*u := by
  rcases eq_or_ne a 1 with rfl | h
  · simpa using hu
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (ha.2.lt_of_ne h)) ht)
    (mul_nonneg ha.1 hu.le)

/-- Local data in the blend region. -/
structure Blended (e : ℝ) (v : V 4) (P L : V 4 → V 4) (p : V 4) (g : Mat 4 4) : Prop where
  pos : 0 < e
  fast : 0 < rate v
  le : P p 0 ≤ H v p
  diff : DifferentiableAt ℝ P p
  test : Good g (fderiv ℝ P p)
  diffL : DifferentiableAt ℝ L p
  germ : L =ᶠ[𝓝 p] blend e v P

namespace Blended

variable (b : Blended e v P L p g)
include b

-- The two projection equations.

lemma time : (fun q => L q 0) =ᶠ[𝓝 p] S e v P :=
  b.germ.mono fun q h => show L q 0 = _ by rw [h, blend]; exact tx_zero ..

lemma space : (fun q => sp (L q)) =ᶠ[𝓝 p] fun q =>
    (1 - cut e 1 (L q 0)) • sp (P q) + cut e 1 (L q 0) • sp q - cut e 2 (L q 0) • sp v := by
  filter_upwards [b.germ] with q h
  simp only [h, blend, sp_tx, tx_zero]

lemma lower : P p 0 ≤ L p 0 := by
  rw [b.time.eq_of_nhds, S]
  exact le_add_of_nonneg_right (mul_nonneg (cut_bounds ..).1 (sub_nonneg.mpr b.le))

lemma upper : L p 0 ≤ H v p := by
  rw [b.time.eq_of_nhds, S]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (sub_nonneg.mpr b.le)
    (cut_bounds ..).2)).trans_eq (add_sub_cancel _ _)

/-- The time derivative is a convex blend plus an extra nonnegative
multiple of the low time derivative. -/
lemma dtime (h) : ∃ a : ℝ, 0 ≤ a ∧
    fderiv ℝ L p h 0 =
      (1 - cut e 2 (P p 0)) * fderiv ℝ P p h 0 +
      cut e 2 (P p 0) * (rate v * h 0) +
      a * fderiv ℝ P p h 0 := by
  refine ⟨_, mul_nonneg (cut_deriv_nonneg b.pos 2 (P p 0)) (sub_nonneg.mpr b.le), ?_⟩
  have hL := (HasTan.of_diff (v := h) b.diffL).eval 0
  have ht := (HasTan.of_diff (v := h) b.diff).eval 0
  rw [← hL.eq, b.time.fderiv_eq]
  exact (ht.add ((tan_cut e 2 ht).mul ((tanH v p h).sub ht))).eq.trans (by rarith)

lemma increasing (hs : 0 < h 0) (ht : 0 < fderiv ℝ P p h 0) : 0 < fderiv ℝ L p h 0 := by
  obtain ⟨a, ha, hL⟩ := b.dtime h
  rw [hL]
  exact add_pos_of_pos_of_nonneg (convex_pos (cut_bounds ..) ht (mul_pos b.fast hs))
    (mul_nonneg ha ht.le)

lemma decreasing (hs : h 0 < 0) (ht : fderiv ℝ P p h 0 < 0) : fderiv ℝ L p h 0 < 0 := by
  have hn : 0 < fderiv ℝ P p (-h) 0 := by simpa using ht
  simpa using b.increasing (by simpa using hs) hn

lemma dspace (hz : fderiv ℝ L p h 0 = 0) :
    sp (fderiv ℝ L p h) =
      (1 - cut e 1 (L p 0)) • sp (fderiv ℝ P p h) + cut e 1 (L p 0) • sp h := by
  have hL := HasTan.of_diff (v := h) b.diffL
  have hP := HasTan.of_diff (v := h) b.diff
  have hc (i) := tan_cut e i (hL.eval 0)
  have ha := ((HasTan.const p h 1).sub (hc 1)).smul hP.sp
  have hk := (hc 1).smul (HasTan.id p h).sp
  have hm := (hc 2).smul (.const p h (sp v))
  rw [← hL.sp.eq, b.space.fderiv_eq]
  exact ((ha.add hk).sub hm).eq.trans (by simp [hz])

lemma early (ha : cut e 1 (L p 0) ≠ 1) : L p 0 ≤ 2 * e :=
  le_of_not_gt fun h => ha (cut_one b.pos (by rarith [h]))

lemma good : Good g (fderiv ℝ L p) := by
  have hs := b.increasing (by rw [vertical_zero]; exact zero_lt_one) b.test.speed
  refine ⟨hs, fun hh hb => b.increasing hh (b.test.temporal hh hb), fun {h} hh hz => ?_⟩
  have hp := dot_self_pos (sp_ne hs hh hz)
  rw [b.dspace hz]
  rcases eq_or_ne (cut e 1 (L p 0)) 1 with ha | ha
  · simpa [ha] using hp
  -- We're blending space; not yet blending time.
  have hb := cut_zero b.pos (b.lower.trans (b.early ha))
  obtain ⟨a, ha', hd⟩ := b.dtime h
  have ht : fderiv ℝ P p h 0 = 0 := by
    rw [hz, hb, sub_zero, zero_mul, add_zero, ← add_mul] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (by rarith [ha'])
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
  exact convex_pos (cut_bounds ..) (b.test.slice hh ht) hp

end Blended

lemma outward_sub {y m : V 3} (hy : rad m < rad y) :
    0 < y ⬝ᵥ (y-m) := by
  rw [dotProduct_sub, ← rad_sq, pow_two]
  exact sub_pos.mpr ((dotProduct_le ..).trans_lt
    (mul_lt_mul_of_pos_left hy ((rad_nonneg m).trans_lt hy)))

lemma Blended.outward (b : Blended e v P L p g) (hm : rad (sp v) < rad (sp p))
    (hrad : ∃ c : ℝ, 0 < c ∧ sp (P p) = c • sp p)
    (hz : fderiv ℝ L p h 0 = 0) (hr : sp (fderiv ℝ L p h) = sp (L p)) :
    0 < sp p ⬝ᵥ sp h := by
  rcases eq_or_ne (cut e 1 (L p 0)) 1 with ha | ha
  · -- Translation stage: generated spatial ray is small translate of the original.
    rw [b.dspace hz, b.space.eq_of_nhds] at hr
    simp only [ha, sub_self, zero_smul, one_smul, zero_add] at hr
    rw [hr]
    apply outward_sub
    obtain ⟨hl, hu⟩ := cut_bounds e 2 (L p 0)
    rw [rad_smul, abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (rad_nonneg _) hu).trans_lt hm
  -- Initial stage: spatial image is radial, so slice positivity gives it.
  have hb := cut_zero b.pos (b.early ha)
  obtain ⟨c, hc, hP⟩ := hrad
  rw [b.space.eq_of_nhds, hb, zero_smul, sub_zero, hP, smul_smul, ← add_smul] at hr
  have hd : 0 < (1 - cut e 1 (L p 0)) * c + cut e 1 (L p 0) := by
    simpa using convex_pos (cut_bounds e 1 (L p 0)) hc zero_lt_one
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero, sp_zero] at hr
    exact smul_ne_zero hd.ne' (rad_pos_iff.mp ((rad_nonneg _).trans_lt hm)) hr.symm
  have hs := b.good.slice hh hz
  rwa [hr, dotProduct_smul, smul_eq_mul, mul_pos_iff_of_pos_left hd, dotProduct_comm] at hs

end Analysis

/-! ## Preliminary chart -/

open TopologicalSpace

def radius (p : V 4) := rad (sp p)

lemma continuous_radius : Continuous radius := continuous_rad.comp continuous_sp

variable {X : Type} [TopologicalSpace X]

structure Setup (a : Car X) (r : Raw X) where
  prep : Prepared a r
  tail : Tail a.R
  U : Charts X
  ribbon : Ribbon a U
  N : ℝ
  large : tail.M ≤ N
  far {b x p} : p ∈ (a.cap b x).K → radius p ≤ N

variable {a : Car X} {r : Raw X} {p : V 4} {y : V 3} {b : Bool} {x : X}

lemma setup [RibbonAPI] [TailAPI] (ha : Prepared a r) : Nonempty (Setup a r) := by
  obtain ⟨t⟩ := TailAPI.endChart ha.ready.radius
  obtain ⟨U, hu⟩ := RibbonAPI.build ha
  have hf : ∀ᶠ N in atTop, ∀ b x p, p ∈ (a.cap b x).K → radius p ≤ N := by
    refine eventually_all.mpr fun b => ?_
    obtain ⟨M, hM⟩ := (ha.ready.sweep b).compact.bddAbove_image
      ((continuous_radius.comp continuous_snd).continuousOn)
    exact eventually_atTop.mpr ⟨M, fun _ h x p hp => le_trans (hM ⟨(x, p), hp, rfl⟩) h⟩
  obtain ⟨N, hN, h⟩ := ((eventually_ge_atTop t.M).and hf).exists
  exact ⟨ha, t, U, hu, N, hN, h _ _ _⟩

namespace Setup

variable (s : Setup a r)
include s

lemma hR : 20000 < a.R := s.prep.ready.radius

lemma sound (b x) : (a.cap b x).Sound a.R := s.prep.sound b x

lemma tips (b) : Tips (fun x => (a.cap b x).v) :=
  ⟨(s.prep.ready.sweep b).vertex, fun x => (s.sound b x).shape.time_pos⟩

/-- Preliminary chart. The two formulas agree near the seam on the overlap. -/
def P : Charts X := fun b x p =>
  if s.N < radius p then s.tail.L p else s.tail.A (s.U b x p)

lemma wedge_of_far (hp : p ∈ (a.cap b x).area a.R) (hf : s.N < radius p) :
    p ∈ wedge a.R :=
  hp.resolve_left fun h => hf.not_ge (s.far h)

lemma tailAt (hp : p ∈ wedge a.R) (hf : s.N < radius p) :
    TailAt a.R s.tail.L p :=
  s.tail.onTail hp (s.large.trans hf.le)

lemma far_germ (hf : s.N < radius p) : ∀ᶠ q in 𝓝 p, ∀ b x, s.P b x q = s.tail.L q :=
  (continuous_radius.continuousAt.eventually (lt_mem_nhds hf)).mono
    fun _ h _ _ => ite_eq_left h

lemma far_eq (b x) (hf : s.N < radius p) : s.P b x =ᶠ[𝓝 p] s.tail.L :=
  (s.far_germ hf).mono fun _ h => h b x

lemma seam_germ (y) :
    ∀ᶠ p in 𝓝 (base a.R y), ∀ b x, s.P b x p = s.tail.A (s.U b x p) := by
  rcases lt_or_ge (rad y) s.N with hy | hy
  · have h : radius (base a.R y) < s.N := by simpa only [radius, sp_base] using hy
    exact (continuous_radius.continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ (hq : _ < _) _ _ => ite_eq_right (asymm hq)
  have hy' := s.large.trans hy
  filter_upwards [s.tail.germ hy', s.ribbon.tail y (by linarith only [hy', s.hR, s.tail.large])]
    with p hL hU b x
  unfold P
  split
  · rw [hL, hU]
    rfl
  · rfl

lemma seam_eq (b x y) : s.P b x =ᶠ[𝓝 (base a.R y)] s.tail.A ∘ s.U b x :=
  (s.seam_germ y).mono fun _ h => h b x

lemma seam (b x y) : s.P b x (base a.R y) = tx 0 (s.tail.f y) := by
  rw [(s.seam_eq b x y).eq_of_nhds, Function.comp_apply, s.ribbon.base, s.tail.base]

lemma seam_zero (b x y) : s.P b x (base a.R y) 0 = 0 := by rw [seam, tx_zero]

lemma core_germ (b) : ∀ᶠ p in 𝓝 0, ∀ x, s.P b x p = stamp a.m⁻¹ true p := by
  have hs : Tendsto (stamp a.m⁻¹ true) (𝓝 0) (𝓝 0) := by
    simpa only [stamp_origin] using ((stamp_cd a.m⁻¹ true).continuous.tendsto 0)
  have he := s.seam_germ 0
  rw [base_origin s.hR] at he
  filter_upwards [he, s.ribbon.core b, hs.eventually s.tail.core] with p hp hu ha x
  rw [hp, hu]
  exact ha

lemma seam_through (b x y) : Through (s.P b) x (base a.R y) := by
  refine ((s.ribbon.smooth b x y).andThen
    (Through.const (.of_forall fun _ => s.tail.smooth.contDiffAt))).congr ?_
  exact (continuous_snd.continuousAt.eventually (s.seam_germ y)).mono fun _ h => h b _

lemma seam_speed (b x y) : 0 < fderiv ℝ (s.P b x) (base a.R y) vertical 0 := by
  have hu := (s.ribbon.smooth b x y).cd.differentiableAt (by simp)
  rw [(s.seam_eq b x y).fderiv_eq, fderiv_comp _ (s.tail.smooth.differentiable (by simp) _) hu,
    ContinuousLinearMap.comp_apply, s.ribbon.base]
  obtain ⟨c, hc, h⟩ := s.tail.time y
  rw [h, ← ((HasTan.of_diff (v := vertical) hu).eval 0).eq]
  exact mul_pos hc (s.ribbon.speed b x y)

/-- First-order and pointwise control of the preliminary chart.
We'll arrange this on a whole collar; in particular the only face
points there will be far out in the static end. -/
structure Control (b : Bool) (x : X) (p : V 4) : Prop where
  smooth : Through (s.P b) x p
  test : Good ((a.cap b x).c.g p) (fderiv ℝ (s.P b x) p)
  fits : Fits (a.cap b x).c.Ω p (s.P b x p)
  seam : s.P b x p 0 = 0 → depth a.R p = 0
  face : (a.cap b x).c.Ω p = 0 → s.N < radius p

lemma far_control (hp : p ∈ (a.cap b x).area a.R) (hf : s.N < radius p) :
    s.Control b x p := by
  have hw := s.wedge_of_far hp hf
  have ht := s.tailAt hw hf
  have he := s.far_eq b x hf
  obtain ⟨hg, hΩ⟩ := ((s.sound b x).edge hw).self_of_nhds
  constructor
  · refine (Through.const ht.smooth).congr ?_
    exact (continuous_snd.continuousAt.eventually (s.far_germ hf)).mono fun _ h => h b _
  · rw [hg, he.fderiv_eq]
    exact ⟨ht.speed, ht.temporal, ht.slice⟩
  · rw [he.eq_of_nhds, Fits, hΩ]
    exact ⟨ht.fit, ht.face⟩
  · rw [he.eq_of_nhds]
    exact ht.base.mp
  · exact fun _ => hf

section

variable [Static.API] [Quiet.EdgeAPI]

lemma seam_test (b x y) :
    ∀ᶠ z in 𝓝 (x, base a.R y),
      Good ((a.cap b z.1).c.g z.2) (fderiv ℝ (s.P b z.1) z.2) := by
  rcases eq_or_ne y 0 with rfl | hy
  · -- The metric need not depend continuously here; our coordinates are flat.
    rw [base_origin s.hR]
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_eventually_nhds.mpr (s.core_germ b))] with z hz
    have he : s.P b z.1 =ᶠ[𝓝 z.2] stamp a.m⁻¹ true := hz.mono fun _ h => h _
    rw [he.fderiv_eq]
    refine Good.flat (inv_pos.mpr s.prep.ready.mass) fun h => ?_
    unfold stamp
    tangent_deriv
    simp [sign]
  -- Else apply persistence.
  have hw := s.sound b x
  have hp := (hw.base_mem y).1
  have hn := base_ne a.R hy
  have hs := (hw.vacuum hp hn).self_of_nhds.sliced.self_of_nhds
  have ht := s.seam_through b x y
  refine Good.persists (D := fderiv ℝ (s.P b x) (base a.R y)) ?_ hs
    ((s.prep.ready.sweep b).metric x _ hp hn).ten ?_
  · refine Good.atBase s.hR (ht.cd.differentiableAt (by simp))
      (s.tail.f_smooth.differentiable (by simp) _) (s.seam b x) (fun _ => s.tail.f_pos y)
      (s.seam_speed b x y) ?_
    exact fun h h0 hb => depth_positive hw hy (hs.causal_iff.mpr ⟨hb, h0.le⟩)
      (by rintro rfl; exact lt_irrefl (0:ℝ) h0)
  · rw [nhds_prod_eq]
    exact ht.tends.tendsto_fderiv (by simp)

lemma seam_control (b x y) :
    ∀ᶠ z in 𝓝 (x, base a.R y),
      z.2 ∈ (a.cap b z.1).area a.R → s.Control b z.1 z.2 := by
  have hp := (s.sound b x).base_mem y
  have hΩ := ((s.prep.ready.sweep b).scale x _ hp.1).ten
  have ht := s.seam_through b x y
  have hf : ∀ᶠ z in 𝓝 (x, base a.R y), s.P b z.1 z.2 0 + radius (s.P b z.1 z.2) < π := by
    refine ht.ten.eventually
      ((t_cd.continuous.add continuous_radius).continuousAt.eventually (gt_mem_nhds ?_))
    rw [seam, Pi.add_apply, tx_zero, zero_add, radius, sp_tx]
    exact s.tail.f_fit y
  filter_upwards [ht.eventually, s.seam_test b x y,
    positive_atBase s.hR ht (s.seam_zero b) (s.seam_speed b x y),
    hΩ.eventually (lt_mem_nhds hp.2), hf] with z ht hg hpos (hΩ : 0 < _) hf hz
  have hd := (s.sound ..).depth_nonneg hz
  have h0 : 0 ≤ s.P b z.1 z.2 0 := by
    rcases hd.lt_or_eq with hd | hd
    · exact (hpos hd).le
    calc
      0 ≤ s.P b z.1 (base a.R (sp z.2)) 0 := (s.seam_zero ..).ge
      _ = _ := by rw [depth_eq hd.symm]
  unfold radius at hf
  exact ⟨ht, hg, ⟨⟨h0, hf.le, by rarith [hf, h0]⟩, iff_of_false hf.ne hΩ.ne'⟩,
    fun e => le_antisymm (le_of_not_gt fun h => (hpos h).ne' e) hd, fun e => (hΩ.ne' e).elim⟩

end

/-! ## Choosing two uniform scales

A continuous marker picks out a collar of the seam and end. It's enough
for the preliminary chart to be defined near that collar. -/

def marker (p : V 4) := min (depth a.R p) (s.N + 1 - radius p)

lemma marker_cont [Static.API] : Continuous s.marker :=
  (depth_cd s.hR).continuous.min (continuous_const.sub continuous_radius)

lemma marker_le_depth (p) : s.marker p ≤ depth a.R p := min_le_left ..

def Collar (δ : ℝ) : Prop :=
  ∀ b x p, p ∈ (a.cap b x).area a.R → s.marker p ≤ δ → s.Control b x p

lemma collar [Static.API] [Quiet.EdgeAPI] [CompactSpace X] [MetrizableSpace X] :
    ∀ᶠ δ in 𝓝 0, s.Collar δ := by
  unfold Collar
  refine eventually_all.mpr fun b => ?_
  have hc := trunc s.prep b s.N
  -- Enough to check inside the compact truncation.
  let K := {z : X × V 4 | z.2 ∈ (a.cap b z.1).area a.R ∧ radius z.2 ≤ s.N}
  suffices ∀ᶠ δ in 𝓝 0, ∀ z ∈ K,
      z.2 ∈ (a.cap b z.1).area a.R → s.marker z.2 ≤ δ → s.Control b z.1 z.2 by
    filter_upwards [this] with δ hd x p hp hm
    rcases lt_or_ge s.N (radius p) with hf | hf
    · exact s.far_control hp hf
    exact hd (x, p) ⟨hp, hf⟩ hp hm
  refine eventually_forall_compact hc ?_
  rintro ⟨x, p⟩ ⟨hp, (hf : radius p ≤ _)⟩
  rcases ((s.sound b x).depth_nonneg hp).lt_or_eq with hd | hd
  · have hm : 0 < s.marker p := lt_min hd (by rarith [hf])
    filter_upwards [tendsto_fst.eventually_lt
      ((s.marker_cont.tendsto p).comp tendsto_snd.snd_nhds) hm]
      with _ ht _ he using (ht.not_ge he).elim
  have he := s.seam_control b x (sp p)
  rw [depth_eq hd.symm] at he
  exact (tendsto_snd.eventually he).mono fun _ hz hp _ => hz hp

/-- Width of collar and (much smaller) time scale at which the two charts
are blended. The preliminary time is bounded away from zero on the
compact frontier; and away from the collar, no inequalities for the
preliminary chart are needed. -/
structure Window where
  δ : ℝ
  posδ : 0 < δ
  collar : s.Collar δ
  e : ℝ
  pos : 0 < e
  frontier {b : Bool} {x : X} {p : V 4} :
    p ∈ (a.cap b x).area a.R → s.marker p = δ → 4 * e < s.P b x p 0
  bound {b : Bool} {x : X} {p : V 4} : p ∈ (a.cap b x).area a.R → 4 * e < H (a.cap b x).v p

omit s in
lemma small {Y : Type} [TopologicalSpace Y] {K : Set Y} (hc : IsCompact K)
    {f : Y → ℝ} (h : ∀ y ∈ K, ContinuousAt f y ∧ 0 < f y) :
    ∀ᶠ e in 𝓝 0, ∀ y ∈ K, 4 * e < f y := by
  refine eventually_forall_compact hc fun y hy => ?_
  exact (tendsto_const_nhds.mul tendsto_fst).eventually_lt
    ((h y hy).1.tendsto.comp tendsto_snd) (by rw [mul_zero]; exact (h y hy).2)

omit s in
lemma positive {P : ℝ → Prop} (h : ∀ᶠ e in 𝓝 0, P e) : ∃ e, 0 < e ∧ P e :=
  ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

lemma window [Static.API] [Quiet.EdgeAPI] [CompactSpace X] [MetrizableSpace X] :
    Nonempty s.Window := by
  obtain ⟨δ, hδ, hc⟩ := positive s.collar
  have hrate : ∀ᶠ e in 𝓝 0, ∀ b (x : X), 4 * e < rate (a.cap b x).v := by
    refine eventually_all.mpr fun b => ?_
    have h (x) (_ : x ∈ univ) : ContinuousAt (fun u => rate (a.cap b u).v) x ∧
        0 < rate (a.cap b x).v :=
      ⟨(s.tips b).rate_cont.continuousAt, rate_pos (s.sound ..)⟩
    exact (small isCompact_univ h).mono fun _ h x => h x trivial
  have hf : ∀ᶠ e in 𝓝 0, ∀ b x p, p ∈ (a.cap b x).area a.R → s.marker p = δ →
      4 * e < s.P b x p 0 := by
    refine eventually_all.mpr fun b => ?_
    have hk := (trunc s.prep b (s.N+1)).inter_right
      (isClosed_eq (s.marker_cont.comp continuous_snd) (continuous_const (y := δ)))
    refine (small hk (f := fun z => s.P b z.1 z.2 0) ?_).mono ?_
    · rintro ⟨x, p⟩ ⟨⟨hp, -⟩, (hm : s.marker p = δ)⟩
      have ht := hc b x p hp hm.le
      have hd : 0 < depth a.R p := hδ.trans_le (hm.ge.trans (s.marker_le_depth p))
      exact ⟨ht.smooth.ten.apply_nhds 0,
        ht.fits.1.1.lt_of_ne' (fun e => hd.ne' (ht.seam e))⟩
    · intro e he x p hp hm
      have h := show s.marker p ≤ s.N + 1 - radius p from min_le_right ..
      exact he (x, p) ⟨⟨hp, show radius p ≤ _ by rarith [h, hm, hδ]⟩, hm⟩
  obtain ⟨e, he, hf, hr⟩ := positive (hf.and hrate)
  exact ⟨δ, hδ, hc, e, he, hf _ _ _, fun hp =>
    (hr _ _).trans_le (rate_le_H (s.sound ..) hp)⟩

/-! ## The preliminary diamond chart (with final clock) -/

namespace Window

variable {s} (w : s.Window)

/-- Outside the collar switch to high, which the blend already equals
along the frontier. -/
def L : Charts X := fun b x p =>
  if s.marker p < w.δ then blend w.e (a.cap b x).v (s.P b x) p
  else high (a.cap b x).v p

lemma stay_low (hm : s.marker p < w.δ) (ht : s.P b x p 0 ≤ w.e) :
    w.L b x p = s.P b x p :=
  (ite_eq_left hm).trans (blend_low w.pos ht)

variable [Static.API]

lemma outside (b x) (hm : w.δ < s.marker p) :
    ∀ᶠ z in 𝓝 (x, p), w.L b z.1 z.2 = high (a.cap b z.1).v z.2 :=
  ((s.marker_cont.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hm)).mono
    fun _ hz => ite_eq_right (asymm hz)

/-- Smoothly through, and the two cases for pointwise analysis. -/
lemma charts (hp : p ∈ (a.cap b x).area a.R) :
    Through (w.L b) x p ∧
      ((w.L b x =ᶠ[𝓝 p] high (a.cap b x).v) ∨
        s.Control b x p ∧
        Blended w.e (a.cap b x).v (s.P b x) (w.L b x) p ((a.cap b x).c.g p)) := by
  have hv := s.tips b
  have ht : Tendsto (fun q => (x, q)) (𝓝 p) (𝓝 (x, p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  rcases lt_or_ge w.δ (s.marker p) with hm | hm
  · have he := w.outside b x hm
    exact ⟨hv.high_through.congr he, .inl (ht.eventually he)⟩
  have hc := w.collar b x p hp hm
  have hb := w.bound hp
  rcases lt_or_ge (s.P b x p 0) (4 * w.e) with h | h
  · have hlt := hm.lt_of_ne (fun e => h.not_ge (w.frontier hp e).le)
    have he : ∀ᶠ z in 𝓝 (x, p), w.L b z.1 z.2 =
        blend w.e (a.cap b z.1).v (s.P b z.1) z.2 :=
      ((s.marker_cont.comp continuous_snd).continuousAt.eventually
        (gt_mem_nhds hlt)).mono fun _ h => ite_eq_left h
    have hu := (hv.blend_through w.e hc.smooth).congr he
    exact ⟨hu, .inr ⟨hc, w.pos, rate_pos (s.sound ..), (h.trans hb).le,
      hc.smooth.cd.differentiableAt (by simp), hc.test, hu.cd.differentiableAt (by simp),
      ht.eventually he⟩⟩
  -- Here the blend is saturated, including at the frontier.
  have he : ∀ᶠ z in 𝓝 (x, p), w.L b z.1 z.2 = high (a.cap b z.1).v z.2 := by
    have h34 : 3*w.e < 4*w.e := by rarith [w.pos]
    filter_upwards [(hc.smooth.ten.apply_nhds 0).eventually (lt_mem_nhds (h34.trans_le h)),
      hv.H_through.ten.eventually (lt_mem_nhds (h34.trans hb))]
      with z (hz : _ < _) (hz' : _ < _)
    unfold L
    split
    · exact blend_high w.pos hz.le hz'.le
    · rfl
  exact ⟨hv.high_through.congr he, .inl (ht.eventually he)⟩

lemma test (hp : p ∈ (a.cap b x).area a.R) :
    Good ((a.cap b x).c.g p) (fderiv ℝ (w.L b x) p) := by
  rcases (w.charts hp).2 with he | ⟨_, hb⟩
  · rw [he.fderiv_eq]
    exact Good.flat (rate_pos (s.sound ..)) (dhigh _ _)
  exact hb.good

lemma low (hp : p ∈ (a.cap b x).area a.R) (ht : w.L b x p 0 < w.e) :
    Fits (a.cap b x).c.Ω p (w.L b x p) ∧
    (w.L b x p 0 = 0 → depth a.R p = 0) := by
  rcases (w.charts hp).2 with he | ⟨hc, hb⟩
  · rw [he.eq_of_nhds, high, tx_zero] at ht
    exfalso
    rarith [ht, w.bound hp, w.pos]
  rw [hb.germ.eq_of_nhds, blend_low w.pos (hb.lower.trans ht.le)]
  exact ⟨hc.fits, hc.seam⟩

lemma vertex_germ (b x) :
    ∀ᶠ z in 𝓝 (x, (a.cap b x).v), w.L b z.1 z.2 = high (a.cap b z.1).v z.2 := by
  apply w.outside
  have hv := (s.sound b x).shape
  refine lt_of_not_ge fun hm => ?_
  exact (s.far hv.vertex).not_gt
    ((w.collar b x _ (.inl hv.vertex) hm).face hv.Ω_zero)

lemma straight : Straight a w.L := by
  intro b x
  filter_upwards [w.vertex_germ b x] with z hz
  rw [hz, high, linear, H, rate, div_mul_eq_mul_div]

omit [Static.API] in
lemma marker_base (y) : s.marker (base a.R y) < w.δ :=
  (s.marker_le_depth _).trans_lt ((depth_base ..).trans_lt w.posδ)

lemma seam_germ (b x y) : w.L b x =ᶠ[𝓝 (base a.R y)] s.P b x := by
  have ht := (s.seam_zero b x y).trans_lt w.pos
  filter_upwards [s.marker_cont.continuousAt.eventually (gt_mem_nhds (w.marker_base y)),
    ((s.seam_through b x y).cd.continuousAt.tendsto.apply_nhds 0).eventually
      (gt_mem_nhds ht)] with p hm (ht : _ < _) using w.stay_low hm ht.le

lemma seam (b x y) : w.L b x (base a.R y) = tx 0 (s.tail.f y) :=
  (w.seam_germ b x y).eq_of_nhds.trans (s.seam ..)

lemma sync : Sync a w.L where
  core b := by
    have hu := (stamp_cd a.m⁻¹ true).continuous.tendsto 0
    rw [stamp_origin] at hu
    have hm := w.marker_base 0
    rw [base_origin s.hR] at hm
    filter_upwards [s.core_germ b, (hu.apply_nhds 0).eventually (gt_mem_nhds w.pos),
      s.marker_cont.continuousAt.eventually (gt_mem_nhds hm)]
      with p h (ht : _ < _) hm x
    exact (w.stay_low hm (by rw [h]; exact ht.le)).trans (h x)
  flip x y hy := by
    obtain ⟨f, hf, hb, he⟩ := s.ribbon.flip x y hy
    refine ⟨f, hf, hb, ?_⟩
    have hg (b) := (w.seam_germ b x y).trans (s.seam_eq b x y)
    have htf : Tendsto f (𝓝 (base a.R y)) (𝓝 (base a.R y)) := by simpa only [hb] using hf.tendsto
    filter_upwards [he, hg true, htf.eventually (hg false)] with p hp h₁ h₂
    refine ⟨hp.1, hp.2.1, ?_⟩
    rw [h₂, h₁, Function.comp_apply, hp.2.2, s.tail.flip]
    rfl

lemma time (hp : p ∈ (a.cap b x).area a.R) :
    w.L b x p 0 ∈ Icc 0 π ∧
    (w.L b x p 0 = 0 ↔ depth a.R p = 0) ∧
    (w.L b x p 0 = π ↔ p = (a.cap b x).v) := by
  have hn : 0 ≤ w.L b x p 0 := by
    rcases lt_or_ge (w.L b x p 0) w.e with h | h
    · exact (w.low hp h).1.1.1
    exact w.pos.le.trans h
  have hz : w.L b x p 0 = 0 ↔ depth a.R p = 0 := by
    refine ⟨fun h => (w.low hp (h.trans_lt w.pos)).2 h, fun hd => ?_⟩
    rw [← depth_eq hd, seam, tx_zero]
  rcases eq_or_ne p (a.cap b x).v with rfl | hne
  · have he : w.L b x (a.cap b x).v 0 = π := by
      have he := (w.vertex_germ b x).self_of_nhds
      rw [he, high, tx_zero, H_vertex (s.sound b x)]
    exact ⟨⟨hn, he.le⟩, hz, iff_of_true he rfl⟩
  have ht : w.L b x p 0 < π := by
    refine lt_of_le_of_lt ?_ (H_lt (s.sound ..) hp hne)
    rcases (w.charts hp).2 with he | ⟨_, hb⟩
    · rw [he.eq_of_nhds, high, tx_zero]
    exact hb.upper
  exact ⟨⟨hn, ht.le⟩, hz, iff_of_false ht.ne hne⟩

lemma onTail {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ b x p, p ∈ (a.cap b x).area a.R → M ≤ radius p →
      (w.L b x p 0 < ε ∧ π - ε < rad (sp (w.L b x p))) ∧
      (EndChart a.R p (w.L b x p) ∧ ∀ i, w.L b x =ᶠ[𝓝 p] w.L b i) := by
  obtain ⟨N, hN⟩ := s.tail.shrinks (lt_min hε w.pos)
  refine ⟨max N (s.N+1), fun b x p hp hr => ?_⟩
  obtain ⟨hN', hf'⟩ := max_le_iff.mp hr
  have hf : s.N < radius p := by rarith [hf']
  have hw := s.wedge_of_far hp hf
  have ht := s.tailAt hw hf
  have hz := hN p hw hN'
  have h0 : s.tail.L p 0 < min ε w.e := by rarith [ht.fit.2.1, hz]
  obtain ⟨h1, h2⟩ := lt_min_iff.mp h0
  have hm : s.marker p < w.δ :=
    (min_le_right ..).trans_lt ((sub_nonpos.mpr hf').trans_lt w.posδ)
  have he (i) : w.L b i =ᶠ[𝓝 p] s.tail.L := by
    filter_upwards [s.far_eq b i hf, s.marker_cont.continuousAt.eventually (gt_mem_nhds hm),
      (ht.smooth.self_of_nhds.continuousAt.tendsto.apply_nhds 0).eventually (gt_mem_nhds h2)]
      with q he hm (ht : _ < _)
    exact (w.stay_low hm (by rw [he]; exact ht.le)).trans he
  rw [(he x).eq_of_nhds]
  exact ⟨⟨h1, by rarith [hz, min_le_left ε w.e]⟩, ht.exact_end, fun i => (he x).trans (he i).symm⟩

/-! ## Radial test -/

/-- A vector mapping to the spatial radius must point strictly out.

* On K, this is the axis condition (the chart is high there on the face).
* Otherwise we're in the early part of the face, where such vectors must
  increase spatial radius in wing coordinates by the design of the blend.
  If they were tangent or pointed in, they'd have to strictly decrease
  time (both bent and cylinder time).
-/
lemma radial (hp : p ∈ (a.cap b x).face a.R) (hne : p ≠ (a.cap b x).v) :
    Radial (a.cap b x).c.Ω (w.L b x) p := by
  intro h hr
  refine lt_of_not_ge fun hΩ => ?_
  have hw := s.sound b x
  have axis := s.prep.axis b x
  have hz : fderiv ℝ (w.L b x) p h 0 = 0 := by rw [hr, tx_zero]
  have hy : sp (fderiv ℝ (w.L b x) p h) = sp (w.L b x p) := by rw [hr, sp_tx]
  have early (hg : p ∈ wedge a.R) :
      rad (sp (a.cap b x).v) < rad (sp p) ∧
      (0 < sp p ⬝ᵥ sp h → h 0 < 0 ∧
        (s.tail.M ≤ radius p → fderiv ℝ s.tail.L p h 0 < 0)) := by
    obtain ⟨hrp, ht⟩ := hw.early.mp ⟨hp, hg.2.1⟩
    have he : (a.cap b x).c.Ω =ᶠ[𝓝 p] (Quiet.edge 1 a.R).Ω :=
      (hw.edge hg).mono fun _ e => e.2
    exact ⟨by rarith [axis.range, hrp, s.hR], fun hout =>
      s.tail.early hrp ht hout (by rw [← he.fderiv_eq]; exact hΩ)⟩
  rcases (w.charts hp.1).2 with he | ⟨hc, hb⟩
  · rw [he.fderiv_eq, dhigh] at hy hz
    rw [he.eq_of_nhds, sp_tx, high, sp_tx] at hy
    rw [tx_zero] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_left (rate_pos hw).ne'
    rcases hp.1 with hk | hg
    · have eh : h = tx 0 (sp p - sp (a.cap b x).v) := by rw [← h0, ← hy, tx_sp]
      exact hΩ.not_gt (by rw [eh]; exact axis.radial hk hne hp.2)
    · obtain ⟨hm, hd⟩ := early hg
      exact (hd (by rw [hy]; exact outward_sub hm)).1.ne h0
  have hf := hc.face hp.2
  have hg := s.wedge_of_far hp.1 hf
  have he := s.far_eq b x hf
  obtain ⟨hm, hd⟩ := early hg
  obtain ⟨h0, ht⟩ := hd (hb.outward hm (by
    rw [he.eq_of_nhds]; exact (s.tailAt hg hf).radial) hz hy)
  exact (hb.decreasing h0 (by rw [he.fderiv_eq]; exact ht (s.large.trans hf.le))).ne hz

/-! ## Conclusion -/

lemma sketch : Sketch a w.L where
  toSync := w.sync
  smooth _ _ _ hp := (w.charts hp).1
  inj _ _ _ hp := (w.test hp).injective
  temporal _ _ _ hp hs _ hv hn :=
    (w.test hp).temporal (hs.causal_pos hv hn) (hs.causal_iff.mp hv).1
  speed _ _ _ hp := by
    rw [tx_single_zero]
    exact (w.test hp).speed
  radial _ _ _ := w.radial
  time _ _ _ := w.time
  seam := ⟨_, fun y => (s.tail.f_zero y).mp, w.seam⟩
  low := ⟨w.e, w.pos, fun _ _ _ hp ht => (w.low hp ht).1⟩
  small _ h := (w.onTail h).imp fun _ h b x p hp hf => (h b x p hp hf).1
  tail := (w.onTail w.pos).imp fun _ h b x p hp hf => (h b x p hp hf).2

end Window
end Setup

public section

theorem makeClockAPI [Cabinet.RibbonAPI] [TailAPI] [Static.API] [Quiet.EdgeAPI] :
    Gauge.ClockAPI where
  build _ ha := by
    obtain ⟨s⟩ := setup ha
    obtain ⟨w⟩ := s.window
    exact ⟨w.L, w.sketch, w.straight⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Gauge.Clock.makeClockAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Clock
