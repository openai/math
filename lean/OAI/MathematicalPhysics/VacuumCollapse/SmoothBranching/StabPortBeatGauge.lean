module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortBeatGridBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Gauges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wavefront
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Distributional gauges

Implements GaugeAPI for distributional gauge variations near probe
and arc (V.J3–4, SB Hj). Also develops the gauge choices used in the
analytic argument.

First half (through the Gauge contract):

* High: horizontal wave front restriction. Allows pulling transport
  onto a graph, including after changing gauge.
* Local calculus of shades and gauges.
* Vanishing on an optical graph forces double-null component zero.
* Vanishing in a sky patch forces the variation conformal.
* Around a central patch, remove the optical variation by a mild gauge
  on the whole grid. This uses Fiber.repr on the smooth representative;
  to recover the bounds on the gauge we shift the momentum around
  without needing bounds on restriction to slices.

Second half (from Turn):

* Moving the grid under gauges. Locality, agreement, blending.
* Solve on optical graphs (also simultaneous graphs with precise
  wave front control). Hit.focus is the initial gauge near interaction.
* Segment.extend: through a probe. Each such extension is separate;
  later we'll use these to improve the gauge near interaction.
* Hit.extend: extend through the arc.
* Hit.undo: the final resonance identity has no gauge in it.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace Stab.Port.Beat
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Topology
open Ultra Distr EAlg
open Generic (K K_poly poly step step_tiny)
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

open Bichar hiding Weak
open MeasureTheory
open scoped _root_.ContDiff

namespace FastMeasure

-- Shortcuts for domain volumes.

scoped instance : BorelSpace (V 4) := inferInstance
scoped instance : Measure.IsAddHaarMeasure (volume : Measure (V 4)) := inferInstance
scoped instance : BorelSpace Sky := inferInstance
scoped instance : Measure.IsAddHaarMeasure (volume : Measure Sky) := inferInstance
end FastMeasure

open scoped FastMeasure

/-! ## Distribution helpers -/

section

variable {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E}

lemma sm_id : Sm id x := Eventually.of_forall fun _ => contDiffAt_id

lemma sm_fst {x : E × F} : Sm Prod.fst x := Eventually.of_forall fun _ => contDiffAt_fst

lemma sm_snd {x : E × F} : Sm Prod.snd x := Eventually.of_forall fun _ => contDiffAt_snd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_cont {f : E → F} (h : Sm f x) : ContinuousAt f x :=
  h.cd.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_inv {f : E → ℝ} (h : Sm f x) (hn : f x ≠ 0) : Sm f⁻¹ x :=
  (h.eventually.and (h.beat_cont.eventually_ne hn)).mono fun _ h => h.1.cd.inv h.2

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E]
  {u v : Sq (E → F)} {a : E → ℝ} {L : E → F →L[ℝ] G} {w : E → E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Weak.beat_smul (h : Weak u x) (ha : Sm a x) : Weak (a • u) x :=
  h.clm_apply (ha.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Same.beat_smul (h : u =ᵈ[x] v) (ha : Sm a x) :
    a • u =ᵈ[x] (a • v) :=
  h.clm_apply (ha.clm (ContinuousLinearMap.lsmul ℝ ℝ))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Same.beat_zero (h : u =ᵈ[x] 0) (hL : Sm L x) :
    (fun y => L y (u y)) =ᵈ[x] 0 :=
  (h.clm_apply hL).trans (.of_eq (Eventually.of_forall fun _ _ => map_zero _))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Same.beat_dir (h : u =ᵈ[x] v) (hv : Reps v x) (hw : Sm w x) :
    (fun y => fderiv ℝ u y (w y)) =ᵈ[x] (fun y => fderiv ℝ v y (w y)) :=
  (h.fderiv hv).clm_apply (hw.clm (ContinuousLinearMap.apply ℝ F))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Same.beat_dir_zero (h : u =ᵈ[x] 0) (hw : Sm w x) :
    (fun y => fderiv ℝ u y (w y)) =ᵈ[x] 0 :=
  (h.beat_dir .zero hw).trans (.of_eq (Eventually.of_forall fun _ _ => by simp))

variable [FiniteDimensional ℝ F] {z : D} {f : D → E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Transverse.beat_clm (h : Transverse u f z) (hL : Sm L (f z)) :
    Transverse (fun y => L y (u y)) f z where
  sm := h.sm
  weak := h.weak.clm_apply hL
  vertical _ hn he := (h.vertical _ hn he).clm_apply hL

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Transverse.beat_dir (h : Transverse u f z) (hw : Sm w (f z)) :
    Transverse (fun y => fderiv ℝ u y (w y)) f z :=
  have hd : Transverse (fderiv ℝ u) f z :=
    ⟨h.sm, h.weak.fderiv, fun _ hn he => (h.vertical _ hn he).fderiv⟩
  hd.beat_clm (hw.clm (ContinuousLinearMap.apply ℝ F))

omit [FiniteDimensional ℝ F] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_trans {v : E → F}
    (hv : Sm v (f z)) (hf : Sm f z) : Transverse v f z :=
  ⟨hf,hv.weak,fun _ hn _ => hv.rf hn⟩

variable [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
  [FiniteDimensional ℝ D] [Calculus]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Same.beat_pull_zero (h : u =ᵈ[f z] 0) (ht : Transverse u f z) :
    (u ∘ f) =ᵈ[z] 0 :=
  ht.pull_same (Sm.zero.beat_trans ht.sm) h

end

section

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma surj_fst (x : E × D) : Function.Surjective (fderiv ℝ Prod.fst x) := by
  rw [fderiv_fst]
  exact fun y => ⟨(y,0), rfl⟩

lemma clm_zero_surj {ξ : E →L[ℝ] ℝ} {L : D →L[ℝ] E} (hL : Function.Surjective L)
    (he : ξ.comp L = 0) : ξ = 0 :=
  ContinuousLinearMap.ext fun y => by
    obtain ⟨z,rfl⟩ := hL y
    exact DFunLike.congr_fun he z

variable [MeasureSpace E] {u : Sq (E → F)}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Weak.beat_surj {z : D} {f : D → E}
    (hu : Weak u (f z)) (hf : Sm f z) (hs : Function.Surjective (fderiv ℝ f z)) :
    Transverse u f z :=
  ⟨hf,hu, fun _ hn he => (hn (clm_zero_surj hs he)).elim⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Weak.beat_fst {z : E × D} (hu : Weak u z.1) :
    Transverse u Prod.fst z :=
  hu.beat_surj sm_fst (surj_fst _)

end

/-! ## Horizontal wave front control -/

variable {a : Shade} {g : Met} {φ : V 4 → ℝ} {x : V 4} {z : Sky}
  {X : Sq (V 4 → V 4)}

/-- Horizontal covector at the sky. -/
def Horiz (ξ : Sky →L[ℝ] ℝ) : Prop :=
  ∃ η : V 4 →L[ℝ] ℝ, ξ = η.comp (.fst ..)

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u v : Sq (Sky → F)}

structure High (u : Sq (Sky → F)) (z : Sky) : Prop where
  weak : Weak u z
  rf {ξ : Sky →L[ℝ] ℝ} : ¬ Horiz ξ → RF u z ξ

lemma ne_of_not_horiz {ξ : Sky →L[ℝ] ℝ} (h : ¬ Horiz ξ) : ξ ≠ 0 :=
  fun e => h ⟨0,e⟩

lemma High.transverse {t : E} {f : E → Sky} (hu : High u (f t)) (hf : Sm f t)
    (hs : Function.Surjective (fderiv ℝ (Prod.fst ∘ f) t)) :
    Transverse u f t := by
  rw [(hasFDerivAt_fst.comp t hf.diff.hasFDerivAt).fderiv] at hs
  refine ⟨hf, hu.weak, fun ξ hn he => hu.rf ?_⟩
  rintro ⟨η,rfl⟩
  obtain rfl : η = 0 := clm_zero_surj hs he
  exact hn rfl

lemma High.section_trans {f : V 4 → Sky} (hu : High u (f x)) (hf : Sm f x)
    (hs : Prod.fst ∘ f = id) : Transverse u f x :=
  hu.transverse hf (by rw [hs, fderiv_id]; exact Function.surjective_id)

variable [FiniteDimensional ℝ F]

lemma High.sub (hu : High u z) (hv : High v z) : High (u - v) z where
  weak := hu.weak.sub hv.weak
  rf h := (hu.rf h).sub (hv.rf h)

lemma High.clm_apply (hu : High u z) {L : Sky → F →L[ℝ] G} (hL : Sm L z) :
    High (fun z => L z (u z)) z where
  weak := hu.weak.clm_apply hL
  rf h := (hu.rf h).clm_apply hL

lemma high_fst [Calculus] {v : Sq (V 4 → F)} (hv : Weak v z.1) :
    High (v ∘ Prod.fst) z where
  weak := hv.beat_fst.pull_weak
  rf h := hv.beat_fst.pull_rf (ne_of_not_horiz h) fun η he => by
    rw [fderiv_fst] at he
    exact (h ⟨η,he.symm⟩).elim

end

lemma Shade.Clear.high (h : a.Clear z) (hw : Weak a.y z) : High a.y z where
  weak := hw
  rf {ξ} hn := h.self_of_nhds ξ (ne_of_not_horiz hn) (by
    rintro ⟨k,-,he⟩
    exact hn ⟨dotDual k,ContinuousLinearMap.ext he⟩)

/-! ## Local calculus on shades -/

lemma sm_scale : Sm scale x := Eventually.of_forall fun _ => cd_scale.contDiffAt

lemma sm_phys (h : Sm g x) : Sm (phys g) x :=
  h.eventually.mono fun _ hy => cd_phys hy.cd

namespace Shade

lemma Vacuum.regular (h : a.Vacuum x) : Bichar.Regular a.g x :=
  ⟨h.sm.cd.of_le (by decide),h.sliced⟩

lemma Vacuum.slice (h : a.Vacuum x) : Sliced (a.g x) := h.regular.sliced

lemma Vacuum.eventually (h : a.Vacuum x) : ∀ᶠ t in 𝓝 x, a.Vacuum t := by
  filter_upwards [h.sm.eventually, h.sliced.eventually_nhds, h.zero.eventually_nhds,
    h.weak_w.eventually, h.linear.eventually]
    with t ha hb hc hd he using ⟨ha,hb,hc,hd,he⟩

lemma Vacuum.sm_phys (h : a.Vacuum x) : Sm (phys a.g) x := Beat.sm_phys h.sm

lemma Vacuum.det (h : a.Vacuum x) : (mat (phys a.g x)).det ≠ 0 := det_phys h.slice

namespace Good

variable (h : a.Good z)
include h

lemma eventually : ∀ᶠ t in 𝓝 z, a.Good t := by
  filter_upwards [continuousAt_fst.eventually h.vacuum.eventually,
    continuousAt_snd.eventually_ne h.ne, h.weak_y.eventually,
    h.euler.eventually, h.transport.eventually]
    with t ha hb hc hd he using ⟨ha,hb,hc,hd,he⟩

lemma regular : Bichar.Regular a.g z.1 := h.vacuum.regular

lemma slice : Sliced (a.g z.1) := h.regular.sliced

lemma sm_cov : Sm (Sky.cov a.g) z := Sky.sm_cov h.vacuum.sm h.vacuum.sliced h.ne

lemma sm_src : Sm (Sky.src a.g) z := Sky.sm_src h.vacuum.sm h.vacuum.sliced h.ne

lemma sm_gen : Sm (Sky.rayGen a.g) z := Sky.sm_rayGen h.vacuum.sm h.vacuum.sliced h.ne

lemma sm_null : Sm (Sky.nullVec a.g) z := Sky.sm_nullVec h.vacuum.sm h.vacuum.sliced h.ne

lemma high (hc : a.Clear z) : High a.y z := hc.high h.weak_y

lemma high_qdot [Calculus] (hw : Weak X z.1) : High (qdot a.g X) z :=
  (high_fst hw).clm_apply (h.sm_cov.clm dotDual.toContinuousLinearMap)

lemma high_sub [Calculus] (hc : a.Clear z) (hw : Weak X z.1) : High (subGauge a X).y z :=
  (h.high hc).sub (h.high_qdot hw)

lemma high_source [Calculus] : High (fun t => -(Sky.src a.g t ⬝ᵥ a.w t.1)) z :=
  (high_fst h.vacuum.weak_w).clm_apply (h.sm_src.clm (-dotDual.toContinuousLinearMap))

end Good

lemma Clear.eventually (h : a.Clear z) : ∀ᶠ t in 𝓝 z, a.Clear t :=
  Eventually.eventually_nhds h

lemma Dark.eventually (h : a.Dark z) : ∀ᶠ t in 𝓝 z, a.Dark t :=
  (h.smooth.eventually.and h.dark.eventually_nhds).mono fun _ ht => ⟨ht.1,ht.2⟩

end Shade

/-! ## Subtracting gauges -/

open WJ

def lieBL : Jet1 (Ten ℝ) →L[ℝ] Jet1 (V 4) →L[ℝ] Ten ℝ :=
  contBL (LinearMap.mk₂ ℝ lie
    (fun _ _ _ => by
      simp only [lie, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
        map_add, Matrix.add_mulVec, Matrix.mulVec_add, Finset.sum_add_distrib]
      rw [add_add_add_comm])
    lie_smul_left lie_add (fun c u v => lie_smul u c v))

lemma lieBL_apply (u v) : lieBL u v = lie u v := rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : V 4 → E}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_j1 (h : Sm u x) : Sm (j1 u) x :=
  h.prodMk (.pi fun i => h.pd i)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Weak.beat_j1 {v : Sq (V 4 → E)}
    (h : Weak v x) : Weak (j1 v) x :=
  h.prodMk (.pi fun i => h.pd i)

lemma j2_sub (hu : Sm u x) (hv : Sm v x) : j2 (u - v) x = j2 u x - j2 v x := by
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using
    j2_line (hu.cd.of_le (by decide)) (hv.cd.of_le (by decide)) (-1)
end

lemma gauge_weak (hg : Sm g x) (hX : Weak X x) : Weak (gauge g X) x :=
  (hX.beat_j1.clm_apply ((sm_phys hg).beat_j1.clm lieBL)).beat_smul
    (sm_scale.beat_inv (scale_pos x).ne')

lemma Shade.Vacuum.weak_scaled (h : a.Vacuum x) : Weak (scaled a.w) x :=
  h.weak_w.beat_smul sm_scale

lemma subGauge_g : (subGauge a X).g = a.g := rfl

lemma subGauge_w [RIdx] : (subGauge a X).w = a.w - gauge a.g X := rfl

lemma subGauge_y [RIdx] : (subGauge a X).y = a.y - qdot a.g X := rfl

lemma scaled_subGauge [RIdx] :
    scaled (subGauge a X).w = scaled a.w - scaled (gauge a.g X) :=
  funext fun _ => smul_sub ..

lemma vacuum_sub [GeometryAPI] (h : a.Vacuum x) (hX : Weak X x) :
    (subGauge a X).Vacuum x where
  sm := h.sm
  sliced := h.sliced
  zero := h.zero
  weak_w := h.weak_w.sub (gauge_weak h.sm hX)
  linear := by
    refine Same.trans (Same.of_eq ?_) h.linear
    filter_upwards [h.eventually, hX.eventually] with t ht hXt
    intro _
    have hg : Weak (scaled (gauge a.g X)) t :=
      (gauge_weak ht.sm hXt).beat_smul sm_scale
    rw [subGauge_g, scaled_subGauge, j2_sub ht.weak_scaled.reps.sm hg.reps.sm, map_sub,
      scaled_gauge, fderiv_ein_lie (ht.sm_phys.cd.of_le (by decide))
        (hXt.reps.cd.of_le (by decide)) ht.det ht.zero, sub_zero]

lemma good_sub [Calculus] [GeometryAPI] (h : a.Good z) (hX : Weak X z.1) :
    (subGauge a X).Good z where
  vacuum := vacuum_sub h.vacuum hX
  ne := h.ne
  weak_y := h.weak_y.sub (h.high_qdot hX).weak
  euler := by
    apply h.euler.congr_sub
    filter_upwards [h.eventually, continuousAt_fst.eventually hX.eventually] with t ht hv
    intro _
    rw [subGauge_y, euler, fderiv_sub ht.weak_y.reps.sm.diff (ht.high_qdot hv).weak.reps.sm.diff,
      sub_apply, ← euler, ← euler,
      euler_qdot ht.regular ht.ne hv.reps.sm.diff, Pi.sub_apply, sub_sub_sub_cancel_right]
  transport := by
    apply h.transport.congr_sub
    filter_upwards [h.eventually, continuousAt_fst.eventually hX.eventually] with t ht hv
    intro _
    rw [subGauge_y, subGauge_g, subGauge_w, along,
      fderiv_sub ht.weak_y.reps.sm.diff (ht.high_qdot hv).weak.reps.sm.diff,
      sub_apply, ← along, ← along, along_qdot ht.regular ht.ne hv.reps.sm.diff,
      Pi.sub_apply, dotProduct_sub]
    abel

/-! ## Killing the double-null component -/

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_grad (h : Sm φ x) : Sm (grad φ) x := .pi fun i => h.pd i

lemma sm_graph (h : Sm φ x) : Sm (graph φ) x :=
  sm_id.prodMk (h.beat_grad.clm (spCLM 3))

namespace Eik

variable (h : Eik g φ x)
include h

lemma eventually : ∀ᶠ t in 𝓝 x, Eik g φ t :=
  (h.sm.eventually.and h.wav.eventually_nhds).mono fun _ ht => ⟨ht.1,ht.2⟩

lemma here : Wav (g x) (grad φ x) := h.wav.self_of_nhds

lemma cov (hs : Sliced (g x)) : (graph φ x).cov g = grad φ x := (h.here.eq hs).symm

lemma fderiv_graph (hg : Bichar.Regular g x) :
    fderiv ℝ (graph φ) x ((graph φ x).rayGen g).1 = (graph φ x).rayGen g := by
  have hd : defect g φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.wav, hg.sliced_near] with t ht hs
    exact ((optical_iff hs).mp ⟨ht.null, ht.neg⟩).1
  have hz : grad (defect g φ) x = 0 :=
    funext fun _ => hd.pd_eq.trans pd_zero
  refine (DFunLike.congr_fun ((hasFDerivAt_id x).prodMk
    (h.sm.beat_grad.clm (spCLM 3)).diff.hasFDerivAt).fderiv _).trans (Prod.ext rfl ?_)
  rw [Sky.fst_rayGen, Sky.snd_rayGen]
  exact (force_defect hg (h.sm.cd.of_le (by decide)) (h.here.sp_ne hg.sliced)).trans
    (by rw [hz, sp_zero, add_zero]; rfl)

lemma along_graph (hg : Bichar.Regular g x) {y : Sky → ℝ} (hy : Sm y (graph φ x)) :
    along g y (graph φ x) =
      fderiv ℝ (y ∘ graph φ) x ((graph φ x).rayGen g).1 := by
  rw [fderiv_comp x hy.diff (sm_graph h.sm).diff, ContinuousLinearMap.comp_apply,
    h.fderiv_graph hg]; rfl

end Eik

lemma High.graph {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Sq (Sky → F)} (h : High u (graph φ x)) (hφ : Sm φ x) :
    Transverse u (graph φ) x :=
  h.section_trans (sm_graph hφ) rfl

lemma Shade.Good.kill [Calculus] (ha : a.Good (graph φ x)) (hw : High a.y (graph φ x))
    (he : Eik a.g φ x) (h : (a.y ∘ graph φ) =ᵈ[x] 0) :
    (fun t => let l := (a.g t)⁻¹ *ᵥ grad φ t
              bil (mat (a.w t)) l l) =ᵈ[x] 0 := by
  have pull := ((hw.graph he.sm).beat_dir ha.sm_gen).pull_same
    (ha.high_source.graph he.sm) ha.transport
  have van : ((along a.g a.y) ∘ graph φ) =ᵈ[x] 0 := by
    refine Same.trans (Same.of_eq ?_) (h.beat_dir_zero
      (sm_fst.comp (ha.sm_gen.comp (sm_graph he.sm))))
    filter_upwards [he.eventually,
      (sm_graph he.sm).beat_cont.eventually ha.eventually] with t het hat
    intro _
    exact het.along_graph hat.regular hat.weak_y.reps.sm
  have sm : Sm (fun t => -(2 * (graph φ t).nullVec a.g 0)) x :=
    ((Sm.const (2:ℝ)).smul
      ((ha.sm_null.comp (sm_graph he.sm)).clm (ContinuousLinearMap.proj 0))).neg
  apply ((pull.symm.trans van).beat_smul sm).congr_sub
  filter_upwards [he.eventually,
    (sm_graph he.sm).beat_cont.eventually ha.eventually] with t het hat
  intro _
  simp only [Pi.zero_apply, Pi.mul_apply, mul_zero, sub_zero, smul_eq_mul,
    Function.comp_apply, neg_mul_neg]
  rw [Sky.src_dot, mul_inv_cancel_left₀
    (mul_ne_zero two_ne_zero (Sky.nullVec_pos hat.slice hat.ne).ne'),
    Sky.nullVec, bil_neg_left, bil_neg_right, neg_neg, het.cov hat.slice]
  rfl

/-! ## Conformal conclusion -/

section
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [Fintype κ] {t : E}

lemma sm_rows {f : E → ι → κ → ℝ} (h : ∀ i, Sm (fun x => f x i) t) :
    Sm (fun x => Matrix.of (f x)) t :=
  Sm.pi h

variable [DecidableEq ι] {M : E → Matrix ι ι ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_det (h : Sm M t) (hn : (M t).det ≠ 0) :
    ∀ᶠ x in 𝓝 t, (M x).det ≠ 0 :=
  h.beat_cont.matrix_det.eventually_ne hn

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Sm.beat_matrix_inv (h : Sm M t) (hn : (M t).det ≠ 0) :
    Sm (fun x => (M x)⁻¹) t :=
  (h.eventually.and (h.beat_det hn)).mono fun _ hu => hu.1.cd.matrix_inv hu.2

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E]

lemma same_of_rows {u v : Sq (E → ι → ℝ)}
    (h : ∀ w, (∀ L : E → ι → ℝ, Sm L t →
      ((fun x => L x ⬝ᵥ u x) =ᵈ[t] (fun x => L x ⬝ᵥ v x)) → L t ⬝ᵥ w = 0) → w = 0) :
    u =ᵈ[t] v := by
  let S := {L : E → ι → ℝ | Sm L t ∧
    (fun x => L x ⬝ᵥ u x) =ᵈ[t] (fun x => L x ⬝ᵥ v x)}
  obtain ⟨L,hd⟩ := selecting (fun L : S => L.val t)
    (fun w hw => h w fun f hf he => hw ⟨f,hf,he⟩)
  let A (x) := Matrix.of (fun i => (L i).val x)
  have sm : Sm A t := sm_rows fun i => (L i).property.1
  have he : (fun x => A x *ᵥ u x) =ᵈ[t] (fun x => A x *ᵥ v x) :=
    Same.pi fun i => (L i).property.2
  apply (he.clm_apply ((sm.beat_matrix_inv hd).clm mulVecB)).congr_sub
  filter_upwards [sm.beat_det hd] with x hx
  intro _
  change _ = (A x)⁻¹ *ᵥ A x *ᵥ u x - (A x)⁻¹ *ᵥ A x *ᵥ v x
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),
    Matrix.one_mulVec, Matrix.one_mulVec]

end

lemma det_ten {G : Mat 4 4} (h : Sliced G) : (mat (ten G)).det ≠ 0 := by
  rw [mat_ten_of_isSymm h.isSymm]
  exact h.det_ne

lemma conformal [Calculus] (ha : a.Good z) (hy : a.y =ᵈ[z] 0) :
    a.w =ᵈ[z.1] (fun x => tracePart a.g a.w x • ten (a.g x)) := by
  have eq := ha.transport.symm.trans (hy.beat_dir_zero ha.sm_gen)
  refine same_of_rows fun w hw => detect_src ha.slice ha.ne ?_ ?_
  · filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (ha.eventually.and eq.eventually)] with p hp
    let f (t : V 4) : Sky := (t,p)
    have hf : Sm f z.1 := sm_id.prodMk (Sm.const p)
    change a.Good (f z.1) ∧ Same (f z.1) .. at hp
    refine hw _ (hp.1.sm_src.comp hf) ?_
    have e := hp.2.beat_pull_zero (hp.1.high_source.section_trans hf rfl)
    apply e.neg.congr_sub
    filter_upwards [hf.beat_cont.eventually hp.1.eventually] with t ht
    intro _
    rw [Pi.neg_apply, Pi.neg_apply, Function.comp_apply, Function.comp_apply, neg_neg,
      Pi.zero_apply, neg_zero, dotProduct_smul, src_metric ht.slice ht.ne, smul_zero]
  · have sm := (((ha.vacuum.sm.clm ten).clm mat).beat_matrix_inv
      (det_ten ha.slice)).clm dualTen
    refine hw _ sm (Same.of_eq ?_)
    filter_upwards [ha.vacuum.sliced] with t ht
    intro _
    rw [dotProduct_smul, ← tr, ← tr, tr_self (det_ten ht), tracePart, smul_eq_mul,
      div_mul_cancel₀ _ (by norm_num)]

/-! ## Grid bound tools -/

open Metric Grid

section

variable {D E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {t : E}

section Descent

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
  {p : D} [Calculus]

lemma db_of_fst {b} {u : Hy (Sq (E → F))} {r : Hy ℝ}
    (h : DB b (u ∘ Prod.fst) (t,p) r) : DB b u t r := by
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((continuousAt_const.prodMk continuousAt_id).eventually h.eventually)
  obtain ⟨δ,hδ,hlt⟩ := exists_between hε
  let χ : ContDiffBump p := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let f := χ.normed volume
  have supp : tsupport f ⊆ interior (closedBall p ε) := by
    unfold f
    rw [χ.tsupport_normed_eq]
    exact (closedBall_subset_ball hlt).trans ball_subset_interior_closedBall
  have bound (q) (hq : q ∈ closedBall p ε) :
      DB b (fun z : E × D => f z.2 • u z.1) (t,q) r := by
    have sm : Sm f q := Eventually.of_forall fun _ => χ.contDiff_normed.contDiffAt
    simpa only [one_mul] using! (he hq).smul
      ((sm.comp sm_snd).cb.mono_budget b.base_le)
  refine (avg_db_interior (isCompact_closedBall p ε) bound ?boundary).grid_eq fun y => ?_
  case boundary =>
    intro q hq
    have hn : q ∉ tsupport f := fun h => hq.2 (supp h)
    exact ⟨_, continuousAt_snd ((isClosed_tsupport f).isOpen_compl.mem_nhds hn),
      Ev.of_forall fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (show z.2 ∉ tsupport f from hz), zero_smul]⟩
  · rw [avg, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (χ.integral_normed_smul volume (u y)).symm
    · intro q hq
      have h0 := image_eq_zero_of_notMem_tsupport
        (show q ∉ tsupport f from fun h => hq (interior_subset (supp h)))
      rw [h0,zero_smul]

lemma Mild.of_fst {u : Hy (Grid (Sq (E → F)))}
    (h : Mild (fun i j => u i j ∘ Prod.fst) (t,p)) : Mild u t :=
  .of_point fun s hs b c => db_of_fst (p := p) (h.point s hs b c)

end Descent

variable {ι : Type} [Fintype ι]

omit [FiniteDimensional ℝ F] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CB.beat_pi {b} {r : Hy ℝ} {u : Hy (E → ι → F)}
    (h : ∀ i, CB b (fun t => u t i) t r) : CB b u t r := by
  classical
  let L : ι → F →L[ℝ] (ι → F) := ContinuousLinearMap.single ℝ (fun _ => F)
  refine (CB.sum (s := Finset.univ) (f := fun i t => L i (u t i))
    (fun i _ => (h i).clm _)).grid_eq fun t => ?_
  exact (Finset.univ_sum_single (u t)).symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.CNear.beat_pi {u : Hy (E → ι → F)} {v : E → ι → F}
    (h : ∀ i, CNear (fun t => u t i) (fun t => v t i) t) : CNear u v t :=
  .of_pointwise (.beat_pi fun i => (h i).cb)
    ((eventually_all.mpr fun i => (h i).eventually).mono fun y hy =>
      tendsto_pi_nhds.mpr fun i => (hy i).near (.const y))

omit [FiniteDimensional ℝ F] in
lemma Soft.pi {u : Hy (Grid (E → ι → F))}
    (h : ∀ i, Soft (fun k j t => u k j t i) t) : Soft u t :=
  of_point fun s hs b c => .beat_pi fun i =>
    ((h i).point s hs b c).grid_eq fun _ =>
      (coef_map _ _ _ (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F) _).symm

lemma Rooted.pi {u : Hy (Grid (E → ι → F))} {v : E → ι → F}
    (h : ∀ i, Rooted (fun k j t => u k j t i) (fun t => v t i) t) :
    Rooted u v t :=
  ⟨.pi (fun i => (h i).soft), .beat_pi fun i => (h i).limit⟩

lemma Rooted.vertex {u : Hy (Grid (E → F))} {v : E → F} (h : Rooted u v t) (i j) :
    CNear (u i j) v t :=
  h.soft.vertex_near h.limit _ _

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [FiniteDimensional ℝ F] in
lemma Mild.pi {u : Hy (Grid (Sq (E → ι → F)))}
    (h : ∀ i, Mild (fun k j => fun t => u k j t i) t) : Mild u t :=
  of_point fun s hs b c => .pi fun i =>
    ((h i).point s hs b c).grid_eq fun _ =>
      (coef_map _ _ _ (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F) _).symm

lemma Mild.of_rows {u : Hy (Grid (Sq (E → ι → ℝ)))}
    (h : ∀ w, (∀ (L : Hy (Grid (E → ι → ℝ))) (l : E → ι → ℝ),
      Rooted L l t → Mild (fun i j => fun t => L i j t ⬝ᵥ u i j t) t →
      l t ⬝ᵥ w = 0) → w = 0) :
    Mild u t := by
  classical
  let S := {l : E → ι → ℝ | ∃ L : Hy (Grid (E → ι → ℝ)),
    Rooted L l t ∧ Mild (fun i j => fun t => L i j t ⬝ᵥ u i j t) t}
  obtain ⟨l,hd⟩ := selecting (fun l : S => l.val t)
    (fun w hw => h w fun L l hr hm => hw ⟨l,L,hr,hm⟩)
  choose L hr hm using fun k => (l k).property
  let A : Hy (Grid (E → Matrix ι ι ℝ)) := fun i j t => Matrix.of (fun k => L k i j t)
  let M (t) := Matrix.of (fun k => (l k).val t)
  have ha : Rooted A M t := Rooted.pi hr
  have hb : Mild (fun i j => fun t => A i j t *ᵥ u i j t) t := Mild.pi hm
  apply (hb.bilinear (ha.map (sm_id.beat_matrix_inv hd)).soft mulVecB).congr
  intro y hy
  refine ev_all fun i => ev_all fun j => ?_
  refine ((ha.vertex i j).near hy |>.ev (sm_id.beat_det hd)).mono fun hn => ?_
  intro _
  change (A i j y).det ≠ 0 at hn
  change _ = (A i j y)⁻¹ *ᵥ A i j y *ᵥ u i j y
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]

end

/-! ## Grid shades -/

lemma sm_of_omega {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : E} {f : E → F} (h : ContDiffAt ℝ ω f t) : Sm f t :=
  (h.eventually (by decide)).mono fun _ hu => hu.of_le le_top

lemma sm_wav {G : Mat 4 4} {p : V 3} (h : Sliced G) (hp : p ≠ 0) :
    Sm (fun d => wav d.1 d.2) (G,p) :=
  sm_of_omega (cd_wav h hp)

variable {γ : Hy (Grid Shade)}

lemma Fine.eventually (h : Fine γ z) : ∀ᶠ t in 𝓝 z, Fine γ t := by
  filter_upwards [h.good.eventually, continuousAt_fst.eventually h.soft.eventually,
    continuousAt_fst.eventually h.mild_w.eventually, h.mild_y.eventually]
    with t ha hb hc hd using ⟨ha,hb,hc,hd⟩

lemma Black.eventually (h : Black γ z) : ∀ᶠ t in 𝓝 z, Black γ t :=
  Nearby.eventually h

lemma Fine.base (h : Fine γ z) (hb : Ev (Grid.base γ = a)) : a.Good z := by
  obtain ⟨_,e,he⟩ := (hb.and h.good.here).exists
  rw [← e]
  exact he _ _

lemma Fine.rooted (h : Fine γ z) (hb : Ev (Grid.base γ = a)) :
    Rooted (metrics γ) a.g z.1 :=
  h.soft.rooted (hb.mono fun e => congrArg Shade.g e) (h.base hb).vacuum.sm

lemma Fine.cov (h : Fine γ z) (hb : Ev (Grid.base γ = a)) :
    Rooted (fun i j => Sky.cov (γ i j).g) (Sky.cov a.g) z :=
  (((h.rooted hb).pull sm_fst.cnear).prodMk (.const sm_snd.cnear)).map
    (sm_wav (h.base hb).slice (h.base hb).ne)

/-- If a grid of vector fields kills optical variation, it's automatically mild.
Indeed q.X is mild, hence so is q(shifted).X for small shifts; invert a matrix,
then descend from the sky. -/
lemma mild_of_kill [Calculus] {Y : Hy (Grid (Sq (V 4 → V 4)))}
    (hb : Ev (Grid.base γ = a)) (h : Fine γ z)
    (he : Nearby z (fun t => ∀ i j, (subGauge (γ i j) (Y i j)).y =ᵈ[t] 0)) :
    Mild Y z.1 := by
  have hm : Mild (fun i j => qdot (γ i j).g (Y i j)) z := by
    apply h.mild_y.of_same
    intro i j
    refine .of_ev fun _ hy => (he.ev hy).mono fun h' => ?_
    exact ((h' i j).congr_sub
      (Eventually.of_forall fun _ _ => (sub_zero _).symm)).symm
  refine Mild.of_fst (p := z.2) (Mild.of_rows fun w hw =>
    wav_detect (h.base hb).slice (h.base hb).ne ?_)
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    (h.eventually.and hm.eventually)] with p hp
  let f (t : Sky) : Sky := (t.1, t.2 + (p - z.2))
  have hf : Sm f z := sm_fst.prodMk (sm_snd.add (Sm.const _))
  have hs : Function.Surjective (fderiv ℝ f z) := by
    rw [show f = fun t => t + (0,p-z.2) from funext fun t =>
      Prod.ext (add_zero _).symm rfl, fderiv_add_const, fderiv_fun_id]
    exact Function.surjective_id
  change Fine γ (z.1,p) ∧ Mild _ (z.1,p) at hp
  change Sky.cov a.g (z.1,p) ⬝ᵥ w = 0
  rw [show (z.1,p) = f z from Prod.ext rfl (add_sub_cancel ..).symm] at hp ⊢
  exact hw _ _ ((hp.1.cov hb).pull hf.cnear) (hp.2.pull hf.cnear hs)

/-! ## Central gauge -/

lemma shade_flat (ha : a.Good z) (hd : a.Dark z) :
    Fiber.Flat (a.g z.1) (fun p => value a.y (z.1,p)) z.2 := by
  have hy := hd.smooth
  refine dark_flat ha.regular ha.ne (hy.sm_value.cd.of_le (by decide))
    ?_ hd.dark.self_of_nhds
  exact Same.eq (((hy.same.beat_dir hy.sm_value.reps
    (Sm.zero.prodMk sm_snd)).symm.trans ha.euler).trans hy.same)

def centralVector (U : Set (V 3)) (a : Shade) (x : V 4) : V 4 :=
  Classical.epsilon fun v => ∀ p ∈ U, value a.y (x,p) = wav (a.g x) p ⬝ᵥ v

lemma central_repr {U : Set (V 3)} (ho : IsOpen U) (hc : IsConnected U)
    (h : ∀ p ∈ U, a.Good (x,p) ∧ a.Dark (x,p)) :
    ∀ p ∈ U, value a.y (x,p) = qdot a.g (centralVector U a) (x,p) := by
  obtain ⟨p,hp⟩ := hc.nonempty
  exact Classical.epsilon_spec (Fiber.repr (h p hp).1.slice ho hc
    (fun q hq => shade_flat (h q hq).1 (h q hq).2))

lemma central_patch {U : Set (V 3)} (ho : IsOpen U) (hc : IsConnected U)
    (h : ∀ᶠ x in 𝓝 z.1, ∀ p ∈ U, a.Good (x,p) ∧ a.Dark (x,p)) (hp : z.2 ∈ U) :
    (subGauge a (centralVector U a)).y =ᵈ[z] 0 := by
  apply (h.self_of_nhds _ hp).2.smooth.same.congr_sub
  filter_upwards [continuousAt_fst.eventually h,
    continuousAt_snd.eventually (ho.eventually_mem hp)] with ⟨x,p⟩ hx hp
  intro _
  rw [central_repr ho hc hx _ hp, Pi.zero_apply, sub_zero]
  rfl

lemma central [Calculus] (hb : Ev (Grid.base γ = a)) (h : Fine γ z) (hd : Black γ z) :
    ∃ Y : Hy (Grid (Sq (V 4 → V 4))), ∃ V : Sq (V 4 → V 4),
      Ev (∀ [RIdx], Grid.base Y = V) ∧ Mild Y z.1 ∧
      Nearby z (fun t => ∀ i j, (subGauge (γ i j) (Y i j)).y =ᵈ[t] 0) := by
  obtain ⟨s,hs,hg⟩ := h.good
  obtain ⟨t,ht,hd⟩ := hd
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ht)
  let U := ball z.2 ε
  have mem : z.2 ∈ U := mem_ball_self hε
  let Y : Hy (Grid (Sq (V 4 → V 4))) := fun i j => centralVector U (γ i j)
  have he : Nearby z (fun y => ∀ i j, (subGauge (γ i j) (Y i j)).y =ᵈ[y] 0) := by
    refine ⟨_,ball_mem_nhds z hε,(hg.and hd).mono fun hh y hy i j => ?_⟩
    rw [← ball_prod_same z.1 z.2] at hy hsub
    refine central_patch isOpen_ball ((convex_ball ..).isConnected ⟨_,mem⟩) ?_ hy.2
    refine (isOpen_ball.eventually_mem hy.1).mono fun x hx p hp => ?_
    have hh' : (x,p) ∈ s ∩ t := hsub ⟨hx,hp⟩
    exact ⟨hh.1 _ hh'.1 i j, hh.2 _ hh'.2 i j⟩
  exact ⟨Y,centralVector U a,hb.mono (by
      intro _ e _
      exact congrArg (centralVector U) e),
    mild_of_kill hb h he, he⟩

/-! ## Gauge contract -/

theorem makeGaugeAPI [Calculus] [GeometryAPI] : GaugeAPI where
  good_sub := good_sub
  conformal := conformal
  null_null ha hc he hX h := (good_sub ha hX).kill (ha.high_sub hc hX) he h
  central := central

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Port.Beat.makeGaugeAPI

/-! ## Varying the gauge

In the resonance proof we'll often gauge and re-gauge locally.
A `Turn` is such a choice of gauges, including a fixed one which
works at the grid base. Use:

* `T.apply a` to subtract the gauge at the base.
* `T.act γ` on the whole grid.
* `T.At x`: mild gauge (then also weak at base).
* `T.Graph a φ x` to zero the pullback y along the optical graph;
  `T.Exact` to do it representative by representative.
* `T.Center γ z` to zero y on the whole grid on a sky patch.
* `T.Agree S x F` to agree locally on some corners;
  `T.Like S x` for all.
-/

structure Turn where
  here : Sq (V 4 → V 4)
  disc : Hy (Grid (Sq (V 4 → V 4)))
  rule : Ev (∀ [RIdx], Grid.base disc = here)

namespace Turn

def apply (T : Turn) (a : Shade) := subGauge a T.here

def act (T : Turn) [UIdx] (γ : Grid Shade) : Grid Shade :=
  fun i j => subGauge (γ i j) (T.disc i j)

def At (T : Turn) (x : V 4) := Mild T.disc x

def Graph (T : Turn) (a : Shade) (φ : V 4 → ℝ) (x : V 4) : Prop :=
  (T.apply a).y ∘ graph φ =ᵈ[x] 0

def Exact (T : Turn) (a : Shade) (φ : V 4 → ℝ) (x : V 4) : Prop :=
  ∀ᶠ t in 𝓝 x, ∀ [RIdx], (T.apply a).y (graph φ t) = 0

def Center (T : Turn) (γ : Hy (Grid Shade)) (z : Sky) : Prop :=
  Nearby z (fun y => ∀ i j, (T.act γ i j).y =ᵈ[y] 0)

def Agree (T S : Turn) (x : V 4) (F : Option Bool → Option Bool → Prop) : Prop :=
  ∀ᶠ t in 𝓝 x, ∀ i j, F i j → ∀ [UIdx] [RIdx], T.disc i j t = S.disc i j t

def all (_ _ : Option Bool) : Prop := True

abbrev Like (T S : Turn) (x : V 4) := Agree T S x all

variable {T S R : Turn} {F G : Option Bool → Option Bool → Prop}

lemma base (T : Turn) (hb : Ev (Grid.base γ = a)) :
    Ev (Grid.base (T.act γ) = T.apply a) := by
  filter_upwards [hb,T.rule] with _ h e
  change subGauge (Grid.base γ) (fun t => Grid.base T.disc t) = subGauge a T.here
  exact congrArg₂ subGauge h (funext @e)

lemma At.eventually (h : T.At x) : ∀ᶠ y in 𝓝 x, T.At y :=
  Mild.eventually h

lemma At.mild (h : T.At x) : Mild T.disc x := h

lemma At.weak (h : T.At x) : Weak T.here x := by
  obtain ⟨_,e,hw⟩ := (T.rule.and (h.mild.ev_weak (.const x))).exists
  exact (Same.of_eq (Eventually.of_forall fun t _ =>
    congrFun e.symm t)).weak (hw _ _)

lemma At.good [GaugeAPI] (h : T.At z.1) (ha : a.Good z) :
    (T.apply a).Good z :=
  GaugeAPI.good_sub ha h.weak

lemma At.high [Calculus] (h : T.At z.1) (ha : a.Good z) (hc : a.Clear z) :
    High (T.apply a).y z :=
  ha.high_sub hc h.weak

lemma Graph.eventually (h : T.Graph a φ x) : ∀ᶠ y in 𝓝 x, T.Graph a φ y :=
  Same.eventually h

lemma Exact.graph (h : T.Exact a φ x) : T.Graph a φ x :=
  Same.of_eq h

lemma Graph.kill [GaugeAPI] (h : T.Graph a φ x) (ha : a.Good (graph φ x))
    (hc : a.Clear (graph φ x)) (he : Eik a.g φ x) (ht : T.At x) :
    (fun t => let l := (a.g t)⁻¹ *ᵥ grad φ t
              bil (mat ((T.apply a).w t)) l l) =ᵈ[x] 0 :=
  GaugeAPI.null_null ha hc he ht.weak h

lemma center [GaugeAPI] (hb : Ev (Grid.base γ = a)) (hf : Fine γ z) (hd : Black γ z) :
    ∃ T : Turn, T.At z.1 ∧ T.Center γ z :=
  let ⟨_,_,r,m,c⟩ := GaugeAPI.central hb hf hd
  ⟨⟨_,_,r⟩,m,c⟩

lemma Center.base (h : T.Center γ z) (hb : Ev (Grid.base γ = a)) :
    (T.apply a).y =ᵈ[z] 0 := by
  obtain ⟨_,he,hc⟩ := ((T.base hb).and (Nearby.here h)).exists
  rw [← he]
  exact hc _ _

lemma Center.graph [Calculus] (h : T.Center γ (graph φ x)) (hb : Ev (Grid.base γ = a))
    (ha : a.Good (graph φ x)) (hc : a.Clear (graph φ x)) (he : Sm φ x) (ht : T.At x) :
    T.Graph a φ x :=
  (h.base hb).beat_pull_zero ((ht.high ha hc).graph he)

end Turn

/-! ## Preserving grid bounds -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Rooted.pd {u : Hy (Grid (V 4 → F))} {v : V 4 → F} (h : Rooted u v x) (i : Fin 4) :
    Rooted (fun j k => pd i (u j k)) (pd i v) x :=
  h.fderiv.clm ((ContinuousLinearMap.apply ℝ F) (Pi.single i 1))

lemma Rooted.j1 {u : Hy (Grid (V 4 → F))} {v : V 4 → F} (h : Rooted u v x) :
    Rooted (fun j k => j1 (u j k)) (j1 v) x :=
  h.prodMk (.pi h.pd)

lemma Mild.pd {u : Hy (Grid (Sq (V 4 → F)))} (h : Mild u x) (i : Fin 4) :
    Mild (fun j k => pd i (u j k)) x :=
  h.fderiv.clm ((ContinuousLinearMap.apply ℝ F) (Pi.single i 1))

lemma Mild.j1 {u : Hy (Grid (Sq (V 4 → F)))} (h : Mild u x) :
    Mild (fun j k => j1 (u j k)) x :=
  h.prodMk (.pi h.pd)

lemma Rooted.smul {t : E} {u : Hy (Grid (E → F))} {v : E → F} (h : Rooted u v t)
    {f : E → ℝ} (hf : Sm f t) :
    Rooted (fun i j => f • u i j) (f • v) t :=
  ((Rooted.const hf.cnear).prodMk h).map (sm_fst.smul sm_snd)

omit [FiniteDimensional ℝ F] in
lemma Mild.smul [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {t : E} {u : Hy (Grid (Sq (E → F)))} (h : Mild u t)
    {f : E → ℝ} (hf : Sm f t) :
    Mild (fun i j => f • u i j) t :=
  h.bilinear (Rooted.const hf.cnear).soft (ContinuousLinearMap.lsmul ℝ ℝ)

end

lemma Fine.phys (h : Fine γ z) (hb : Ev (Grid.base γ = a)) :
    Rooted (fun i j => phys (γ i j).g) (phys a.g) z.1 :=
  ((h.rooted hb).clm ten).smul sm_scale

namespace Turn

variable {T S R : Turn} {F G : Option Bool → Option Bool → Prop}
  {f : V 4 → ℝ}

lemma At.fine [Calculus] [GaugeAPI] (ht : T.At z.1)
    (hb : Ev (Grid.base γ = a)) (h : Fine γ z) :
    Fine (T.act γ) z where
  good := by
    refine Nearby.of_ev fun _ hy => ?_
    filter_upwards [h.good.ev hy, ht.mild.ev_weak hy.fst] with _ hg hw
    exact fun i j => GaugeAPI.good_sub (hg i j) (hw i j)
  soft := h.soft
  mild_w := h.mild_w.sub ((ht.mild.j1.bilinear ((h.phys hb).j1.soft) lieBL).smul
    (sm_scale.beat_inv (scale_pos _).ne'))
  mild_y := h.mild_y.sub ((ht.mild.pull sm_fst.cnear (surj_fst z)).bilinear
    (h.cov hb).soft dotProductB)

/-! ## Locality -/

lemma Agree.refl : T.Agree T x F :=
  Eventually.of_forall fun _ _ _ _ => rfl

lemma Agree.symm (h : T.Agree S x F) : S.Agree T x F :=
  Eventually.mono h fun _ hy i j hf => (hy i j hf).symm

lemma Agree.trans (h : T.Agree S x F) (k : S.Agree R x F) : T.Agree R x F :=
  (Eventually.and h k).mono fun _ hy i j hf => (hy.1 i j hf).trans (hy.2 i j hf)

lemma Agree.mono (h : T.Agree S x F) (k : ∀ i j, G i j → F i j) : T.Agree S x G :=
  Eventually.mono h fun _ hy i j hg => hy i j (k _ _ hg)

lemma Agree.weaken (h : T.Like S x) : T.Agree S x F := h.mono fun _ _ _ => trivial

lemma Agree.here (h : T.Agree S x F) (hf : F none none) :
    ∀ᶠ t in 𝓝 x, ∀ [RIdx], T.here t = S.here t := by
  obtain ⟨_,ht,hs⟩ := (T.rule.and S.rule).exists
  filter_upwards [h] with t he
  intro _
  rw [← ht, ← hs]
  exact he _ _ hf

lemma Agree.ev (h : T.Agree S x F) {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    Ev (∀ i j, F i j → ∀ [RIdx], T.disc i j y = S.disc i j y) :=
  (hy.ev h).mono fun he i j hf => he i j hf

lemma At.congr (ht : T.At x) (e : T.Like S x) : S.At x :=
  ht.mild.congr fun _ hy => (e.symm.ev hy).mono fun he i j => he i j trivial

lemma sub_y_congr {X Y : Sq (V 4 → V 4)} [RIdx] (he : X z.1 = Y z.1) :
    (subGauge a X).y z = (subGauge a Y).y z := by
  rw [subGauge_y, subGauge_y, Pi.sub_apply, Pi.sub_apply, qdot, qdot, he]

lemma Agree.y (e : T.Agree S z.1 F) (hf : F none none) :
    ∀ᶠ y in 𝓝 z, ∀ [RIdx], (T.apply a).y y = (S.apply a).y y :=
  (continuousAt_fst.eventually (e.here hf)).mono fun _ he => sub_y_congr he

lemma Graph.congr (h : T.Graph a φ x) (e : T.Agree S x F) (hf : F none none) :
    S.Graph a φ x :=
  Same.trans (Same.of_eq ((e.symm.here hf).mono fun t he =>
    sub_y_congr (z:=graph φ t) he)) h

lemma Exact.congr (h : T.Exact a φ x) (e : T.Agree S x F) (hf : F none none) :
    S.Exact a φ x :=
  (Eventually.and h (e.symm.here hf)).mono fun t p =>
    (sub_y_congr (z:=Beat.graph φ t) p.2).trans p.1

lemma Agree.clear (e : T.Agree S z.1 F) (hf : F none none) (h : (T.apply a).Clear z) :
    (S.apply a).Clear z :=
  (Eventually.and h (e.symm.y (a:=a) hf).eventually_nhds).mono fun _ p ξ hn hp =>
    (p.1 ξ hn hp).congr p.2

lemma Center.congr (h : T.Center γ z) (e : T.Like S z.1) :
    S.Center γ z := by
  apply Nearby.of_ev
  intro t ht
  filter_upwards [Nearby.ev h ht,
    ht.ev (continuousAt_fst.eventually e.symm).eventually_nhds] with _ hy he
  exact fun i j => Same.trans (.of_eq (he.mono fun _ he' =>
    sub_y_congr (he' i j trivial))) (hy i j)

lemma Agree.w (e : T.Agree S x F) {t : Hy (V 4)} (ht : Near (𝓝 x) t) :
    Ev (∀ i j, F i j → ∀ [RIdx], (T.act γ i j).w t = (S.act γ i j).w t) := by
  filter_upwards [ht.ev (Eventually.eventually_nhds e)] with _ he
  intro i j hf _
  rw [act, act, subGauge_w, subGauge_w, Pi.sub_apply, Pi.sub_apply, gauge, gauge,
    j1_congr (he.mono fun _ hh => hh i j hf)]

/-! ## Linear operations -/

instance : Add Turn where
  add T S := {
    here := T.here + S.here
    disc := fun i j => T.disc i j + S.disc i j
    rule := (T.rule.and S.rule).mono fun p => congrArg₂ (· + ·) p.1 p.2
  }

instance : Sub Turn where
  sub T S := {
    here := T.here - S.here
    disc := fun i j => T.disc i j - S.disc i j
    rule := (T.rule.and S.rule).mono fun p => congrArg₂ (· - ·) p.1 p.2
  }

instance : SMul (V 4 → ℝ) Turn where
  smul f T := {
    here := f • T.here
    disc := fun i j => f • T.disc i j
    rule := T.rule.mono fun p => congrArg (f • ·) p
  }

lemma At.add (ht : T.At x) (hs : S.At x) : (T + S).At x := ht.mild.add hs.mild

lemma At.sub (ht : T.At x) (hs : S.At x) : (T - S).At x := ht.mild.sub hs.mild

lemma At.smul (ht : T.At x) (hf : Sm f x) : (f • T).At x := ht.mild.smul hf

def fixed (X : Sq (V 4 → V 4)) : Turn :=
  ⟨X, fun _ _ => X, Ev.of_forall rfl⟩

instance : Zero Turn := ⟨fixed 0⟩

lemma fixed_at (hw : Weak X x) : (fixed X).At x :=
  Mild.const (hw.db.mono_budget poly.base_le)

lemma At.zero : At 0 x := fixed_at Weak.zero

lemma zero_y [UIdx] [RIdx] (g : Grid Shade) (i j) (z : Sky) :
    (act 0 g i j).y z = (g i j).y z := by
  change (g i j).y z - _ ⬝ᵥ (0 : V 4) = _
  rw [dotProduct_zero, sub_zero]

lemma Agree.add_left (e : T.Agree 0 x F) : (S + T).Agree S x F :=
  Eventually.mono e fun _ he i j hf => add_eq_left.mpr (he i j hf)

lemma Agree.right (e : T.Agree S x F) : (T - S + R).Agree R x F :=
  Eventually.mono e fun _ he i j hf => add_eq_right.mpr (sub_eq_zero.mpr (he i j hf))

lemma Agree.left (e : S.Agree R x F) : (T - S + R).Agree T x F :=
  Eventually.mono e fun _ he i j hf => sub_add_eq_add_sub .. |>.trans
    (sub_eq_iff_eq_add.mpr (congrArg (_ + ·) (he i j hf).symm))

/-! ## Blending local gauges -/

def blend (f : V 4 → ℝ) (T S : Turn) : Turn := T + f • (S - T)

lemma blend_zero (hf : f =ᶠ[𝓝 x] 0) : (blend f T S).Like T x :=
  Eventually.mono hf fun t e i j _ => add_eq_left.mpr
    (show f t • (S - T).disc i j t = 0 by rw [e, Pi.zero_apply, zero_smul])

lemma blend_one (hf : f =ᶠ[𝓝 x] 1) : (blend f T S).Like S x :=
  Eventually.mono hf fun t e i j _ =>
    show T.disc i j t + f t • (S.disc i j t - T.disc i j t) = _
      by rw [e, Pi.one_apply, one_smul, add_sub_cancel]

lemma Graph.blend (ht : T.Graph a φ x) (hs : S.Graph a φ x) (hf : Sm f x) :
    (blend f T S).Graph a φ x := by
  apply (Same.add ht ((Same.sub hs ht).beat_smul hf)).congr_sub
  refine Eventually.of_forall fun t _ => ?_
  let z := graph φ t
  let q := z.cov a.g
  change (a.y z - q ⬝ᵥ (T.here t + f t • (S.here t - T.here t))) - 0 =
    ((a.y z - q ⬝ᵥ T.here t) + f t * ((a.y z - q ⬝ᵥ S.here t) - (a.y z - q ⬝ᵥ T.here t))) -
      (0 + f t * (0 - 0))
  rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  ring

/-- A condition stable under smooth pasting. -/
structure Paste (P : Turn → V 4 → Prop) : Prop where
  eventually {T : Turn} {x : V 4} : P T x → ∀ᶠ t in 𝓝 x, P T t
  congr {T S : Turn} {x : V 4} : P T x → T.Like S x → P S x
  blend {T S : Turn} {x : V 4} {f : V 4 → ℝ} : P T x → P S x → Sm f x → P (blend f T S) x

lemma paste_at : Paste At :=
  ⟨At.eventually, At.congr, fun ht hs hf => ht.add ((hs.sub ht).smul hf)⟩

lemma paste_graph : Paste (fun T x => T.Graph a φ x) :=
  ⟨Graph.eventually, fun ht e => ht.congr e trivial, Graph.blend⟩

variable {P Q : Turn → V 4 → Prop}

lemma Paste.and (h : Paste P) (k : Paste Q) : Paste (fun t x => P t x ∧ Q t x) :=
  ⟨fun p => (h.eventually p.1).and (k.eventually p.2),
    fun p e => ⟨h.congr p.1 e, k.congr p.2 e⟩,
    fun p q hf => ⟨h.blend p.1 q.1 hf, k.blend p.2 q.2 hf⟩⟩

lemma Paste.override (h : Paste P) (p : P S x) (T : Turn)
    {D : Set (V 4)} (hd : D.Finite) (hx : x ∉ D) :
    ∃ R : Turn, (∀ t, P T t → P R t) ∧ R.Like S x ∧ ∀ t ∈ D, R.Like T t := by
  obtain ⟨f,hf,he⟩ := exists_bump
    ((h.eventually p).and (hd.isClosed.isOpen_compl.eventually_mem hx))
  have out {t} (ht : t ∉ tsupport f) : (Turn.blend f T S).Like T t :=
    blend_zero (notMem_tsupport_iff_eventuallyEq.mp ht)
  refine ⟨_,fun t pt => ?_,blend_one he,fun t ht => out fun hc => ?_⟩
  · by_cases ht : t ∈ tsupport f
    · exact h.blend pt (hf.support ht).1 hf.sm
    exact h.congr pt (out ht).symm
  · exact (hf.support hc).2 ht

lemma Paste.pair (h : Paste P) {y : V 4} (p : P S x) (q : P R y) (hne : y ≠ x) (T : Turn)
    {D : Set (V 4)} (hd : D.Finite) (hx : x ∉ D) (hy : y ∉ D) :
    ∃ U : Turn, (∀ t, P T t → P U t) ∧ U.Like S x ∧ U.Like R y ∧ ∀ t ∈ D, U.Like T t := by
  obtain ⟨A,hA,eA,dA⟩ := h.override p T hd hx
  obtain ⟨B,hB,eB,dB⟩ := h.override q A (hd.insert x) (by simp [hne,hy])
  exact ⟨B, fun t ht => hB _ (hA t ht), (dB x (mem_insert ..)).trans eA, eB,
    fun t ht => (dB t (mem_insert_of_mem x ht)).trans (dA t ht)⟩

end Turn

/-! ## Solving at the optical graphs -/

def Characteristic (g : Met) (z : Sky) (ξ : Sky →L[ℝ] ℝ) : Prop :=
  ∃ k : V 4, bil (g z.1)⁻¹ k k = 0 ∧ ∀ s : Sky, ξ s = k ⬝ᵥ s.1

lemma Characteristic.zero : Characteristic g z 0 :=
  ⟨0,by simp [bil],fun _ => (zero_dotProduct _).symm⟩

lemma ne_of_not_characteristic {ξ} (h : ¬ Characteristic g z ξ) : ξ ≠ 0 :=
  fun e => h (e ▸ Characteristic.zero)

lemma Shade.Clear.rf (hc : a.Clear z) {ξ} (h : ¬ Characteristic a.g z ξ) :
    RF a.y z ξ :=
  hc.self_of_nhds ξ (ne_of_not_characteristic h) h

lemma Shade.Clear.rf_pull [Calculus] {f : Sky → Sky}
    (hc : a.Clear (f z)) (ha : a.Good (f z)) (hf : Sm f z) (he : Prod.fst ∘ f = Prod.fst)
    {ξ} (h : ¬ Characteristic a.g z ξ) :
    RF (a.y ∘ f) z ξ := by
  apply ((ha.high hc).transverse hf (he.symm ▸ surj_fst z)).pull_rf
    (ne_of_not_characteristic h)
  rintro η rfl
  apply hc.rf
  rintro ⟨k,hk,e⟩
  have hz : (f z).1 = z.1 := congrFun he z
  rw [hz] at hk
  have hd := (hasFDerivAt_fst.comp z hf.diff.hasFDerivAt).fderiv
  rw [he, fderiv_fst] at hd
  exact h ⟨k,hk, fun s => (e _).trans (congrArg _ (DFunLike.congr_fun hd.symm s))⟩

structure Station (a : Shade) (φ : V 4 → ℝ) (x : V 4) : Prop where
  good : a.Good (graph φ x)
  clear : a.Clear (graph φ x)
  eik : Eik a.g φ x

def beam (a : Shade) (φ : V 4 → ℝ) (v : V 4 → V 4) : Turn :=
  .fixed (fun t => a.y (graph φ t) • v t)

def needle (k : V 4) : V 4 := (k ⬝ᵥ k)⁻¹ • k

def aim (a : Shade) (φ : V 4 → ℝ) : Turn :=
  beam a φ (needle ∘ grad φ)

namespace Station

variable {v : V 4 → V 4}

lemma sm_graph (h : Station a φ x) : Sm (graph φ) x := Beat.sm_graph h.eik.sm

lemma slice (h : Station a φ x) : Sliced (a.g x) := h.good.slice

lemma cov (h : Station a φ x) : (graph φ x).cov a.g = grad φ x := h.eik.cov h.slice

lemma eventually (h : Station a φ x) : ∀ᶠ t in 𝓝 x, Station a φ t := by
  filter_upwards [h.sm_graph.beat_cont.eventually (h.good.eventually.and h.clear.eventually),
    h.eik.eventually] with _ p e using ⟨p.1,p.2,e⟩

lemma beam_at [Calculus] (h : Station a φ x) (hv : Sm v x) : (beam a φ v).At x :=
  Turn.fixed_at (((h.good.high h.clear).graph h.eik.sm).pull_weak.clm_apply
    (hv.clm (ContinuousLinearMap.lsmul ℝ ℝ).flip))

lemma beam_rf [Calculus] (h : Station a φ z.1) (hv : Sm v z.1)
    {ξ} (hc : ¬ Characteristic a.g z ξ) :
    RF ((beam a φ v).here ∘ Prod.fst) z ξ :=
  (h.clear.rf_pull (f := graph φ ∘ Prod.fst) h.good (h.sm_graph.comp sm_fst) rfl hc).clm_apply
    ((hv.comp sm_fst).clm (ContinuousLinearMap.lsmul ℝ ℝ).flip)

lemma square (h : Station a φ x) : grad φ x ⬝ᵥ grad φ x ≠ 0 :=
  mt dotProduct_self_eq_zero.mp h.eik.here.ne

lemma aim_at [Calculus] (h : Station a φ x) : (aim a φ).At x :=
  let k := h.eik.sm.beat_grad
  h.beam_at ((((k.clm dotProductB).clm_apply k).beat_inv h.square).smul k)

lemma aim_exact (h : Station a φ x) : (aim a φ).Exact a φ x :=
  h.eventually.mono fun t ht => by
    intro _
    change a.y _ - _ ⬝ᵥ (a.y (graph φ t) • needle (grad φ t)) = 0
    rw [ht.cov, dotProduct_smul, needle, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ ht.square, mul_one, sub_self]

end Station

@[simp] lemma flow_zero : flow g 0 z = z := Sky.advance_zero

lemma flow_t (g : Met) (b : ℝ) (z : Sky) : (flow g b z).t = z.t + b := rfl

lemma flow_ne {b c : ℝ} (h : b ≠ c) : (flow g b z).1 ≠ (flow g c z).1 :=
  fun e => h (add_left_cancel (a := z.t) (congrFun e 0))

lemma flow_diff {b : ℝ} (h : b ≠ 0) : (flow g b z).1 ≠ z.1 := by
  simpa using flow_ne (g:=g) (z:=z) h

variable {ψ : Phases} {b c r : ℝ} {i : Bool}

/-- Spacetime point on a probe. -/
def road (g : Met) (φ : V 4 → ℝ) (x : V 4) (s : ℝ) : V 4 :=
  (flow g s (graph φ x)).1

@[simp] lemma road_zero : road g φ x 0 = x := by rw [road, flow_zero]; rfl

lemma Segment.station (h : Segment a γ ψ x i b) {s} (hs : s ∈ uIcc 0 b) :
    Station a (ψ i) (road a.g (ψ i) x s) := by
  obtain ⟨h,e,q,-⟩ := h.during s hs
  refine ⟨?_,?_,e⟩
  · rw [road,q]; exact h.good
  · rw [road,q]; exact h.clear

lemma Segment.start (h : Segment a γ ψ x i b) : Station a (ψ i) x := by
  simpa using h.station left_mem_uIcc

lemma grad_diff (h : ∀ i, Sm (ψ i) x) :
    grad (diff ψ) x = grad (ψ false) x - grad (ψ true) x :=
  funext fun _ => pd_sub (h false).diff (h true).diff

namespace Hit

variable (h : Hit a γ ψ z c r)
include h

lemma zero : 0 ∈ uIcc c r := uIoo_subset_uIcc_self h.between

lemma lit : Lit a γ z := by simpa using (h.during 0 h.zero).2

lemma station (i) : Station a (ψ i) z.1 :=
  let ⟨_,hs⟩ := h.probe i
  hs.start

lemma phases (i) : Sm (ψ i) z.1 := (h.station i).eik.sm

lemma sm_diff : Sm (diff ψ) z.1 := (h.phases false).sub (h.phases true)

lemma slice : Sliced (a.g z.1) := h.lit.good.slice

lemma paired_ne : bil (a.g z.1)⁻¹ (grad (ψ false) z.1) (grad (ψ true) z.1) ≠ 0 := by
  intro he
  have hp := h.spacelike
  rw [grad_diff h.phases,
    bil_sub_left, bil_sub_right, bil_sub_right,
    (h.station false).eik.here.null, (h.station true).eik.here.null, he,
    bil_comm h.slice.isSymm.inv, he, sub_self] at hp
  exact (lt_irrefl _ hp)

end Hit

structure Focus (a : Shade) (ψ : Phases) (z : Sky) (T : Turn) : Prop where
  here : T.At z.1
  exact' (i : Bool) : T.Exact a (ψ i) z.1
  clear : (T.apply a).Clear z

lemma Focus.graph {T : Turn} (h : Focus a ψ z T) (i) : T.Graph a (ψ i) z.1 :=
  (h.exact' i).graph

lemma Focus.congr {T S : Turn} {F}
    (h : Focus a ψ z T) (hs : S.At z.1) (e : T.Agree S z.1 F) (hf : F none none) :
    Focus a ψ z S :=
  ⟨hs, fun i => (h.exact' i).congr e hf, e.clear hf h.clear⟩

lemma Hit.dual (h : Hit a γ ψ z c r) :
    ∃ v : Bool → V 4 → V 4, (∀ i, Sm (v i) z.1) ∧
      ∀ᶠ t in 𝓝 z.1, ∀ i j,
        (graph (ψ i) t).cov a.g ⬝ᵥ v j t = if i = j then 1 else 0 := by
  let l i t := (a.g t)⁻¹ *ᵥ grad (ψ i) t
  let d t := grad (ψ false) t ⬝ᵥ l true t
  have sm (i) : Sm (l i) z.1 :=
    (((h.lit.good.vacuum.sm.beat_matrix_inv h.slice.det_ne).clm mulVecB).clm_apply
      (h.phases i).beat_grad)
  have sd : Sm d z.1 :=
    ((h.phases false).beat_grad.clm dotProductB).clm_apply (sm true)
  refine ⟨fun j t => (d t)⁻¹ • l (!j) t, fun j => (sd.beat_inv h.paired_ne).smul (sm _), ?_⟩
  filter_upwards [sd.beat_cont.eventually_ne h.paired_ne,
    eventually_all.mpr fun i => (h.station i).eventually] with t ht hs i j
  rw [(hs i).cov, dotProduct_smul, smul_eq_mul]
  change (d t)⁻¹ * bil (a.g t)⁻¹ (grad (ψ i) t) (grad (ψ (!j)) t) = _
  cases i <;> cases j <;> simp only [Bool.not_false, Bool.not_true]
  · exact inv_mul_cancel₀ ht
  · rw [(hs false).eik.here.null, mul_zero]; rfl
  · rw [(hs true).eik.here.null, mul_zero]; rfl
  · rw [bil_comm (hs false).slice.isSymm.inv]
    exact inv_mul_cancel₀ ht

lemma Hit.focus [Calculus] (h : Hit a γ ψ z c r) : ∃ T, Focus a ψ z T := by
  obtain ⟨v,sm,e⟩ := h.dual
  refine ⟨beam a (ψ false) (v false) + beam a (ψ true) (v true), ?_, ?_, ?_⟩
  · exact ((h.station false).beam_at (sm false)).add ((h.station true).beam_at (sm true))
  · intro i
    filter_upwards [e] with t ht
    intro _
    let u j := a.y (graph (ψ j) t)
    change u i - (graph (ψ i) t).cov a.g ⬝ᵥ
      (u false • v false t + u true • v true t) = 0
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, ht, ht]
    cases i <;> simp
  · filter_upwards [h.lit.clear, h.lit.good.sm_cov.eventually,
      continuousAt_fst.eventually (eventually_all.mpr fun i =>
        (h.station i).eventually.and (sm i).eventually)] with t hc hg hp ξ hn hh
    exact (hc ξ hn hh).sub ((((hp false).1.beam_rf (hp false).2 hh).add
      ((hp true).1.beam_rf (hp true).2 hh)).clm_apply (hg.clm dotProductB))

/-! ## Extending through probes -/

open Turn

def Guides (a : Shade) (φ : V 4 → ℝ) (x : V 4) (b : ℝ) (T : Turn) : Prop :=
  ∀ s ∈ uIcc 0 b, T.At (road a.g φ x s) ∧ T.Graph a φ (road a.g φ x s)

lemma Guides.start {T : Turn} (h : Guides a φ x b T) : T.At x ∧ T.Graph a φ x := by
  simpa using h 0 left_mem_uIcc

/-- Given a good gauge around the interaction point, produce one through
the chosen probe. It extends the given gauge locally; kills on the probe's
optical graph; kills on sky near the central endpoint. -/
lemma Segment.extend [Calculus] [GaugeAPI]
    (h : Segment a γ ψ x i b) (hb : Ev (Grid.base γ = a))
    {T : Turn} (ht : T.At x) (hg : T.Graph a (ψ i) x) :
    ∃ S, Guides a (ψ i) x b S ∧ S.Like T x ∧ S.Center γ (flow a.g b (graph (ψ i) x)) := by
  obtain ⟨⟨-,-,hf⟩,he,q,-⟩ := h.during b right_mem_uIcc
  obtain ⟨U,u,c⟩ := center hb hf h.central
  -- endpoint lies on the graph
  let y := road a.g (ψ i) x b
  have cs : U.Center γ (graph (ψ i) y) := by rwa [show graph (ψ i) y = _ from q]
  have st := h.station right_mem_uIcc
  obtain ⟨S,hS,e,d,-⟩ := (paste_at.and paste_graph).pair
    ⟨ht,hg⟩ ⟨u,cs.graph hb st.good st.clear he.sm u⟩
    (flow_diff h.nz) (aim a (ψ i)) finite_empty (notMem_empty _) (notMem_empty _)
  exact ⟨S, fun s hs => hS _ ⟨(h.station hs).aim_at,(h.station hs).aim_exact.graph⟩,
    e,c.congr d.symm⟩

lemma Hit.extend [GaugeAPI] (h : Hit a γ ψ z c r) {T : Turn} (ht : T.At z.1) :
    ∃ S : Turn, (∀ x, S.At x) ∧ S.Like T z.1 ∧ S.Center γ (flow a.g c z) ∧
      S.Like 0 (flow a.g r z).1 := by
  obtain ⟨U,u,g⟩ := center h.base (h.during c left_mem_uIcc).2.fine h.central
  have hn : c ≠ 0 ∧ r ≠ 0 ∧ c ≠ r := by
    refine ⟨?_,?_,nonempty_uIoo.mp ⟨_,h.between⟩⟩
    · rintro rfl; exact left_notMem_uIoo h.between
    · rintro rfl; exact right_notMem_uIoo h.between
  obtain ⟨S,hS,e,d,n⟩ := paste_at.pair ht u (flow_diff hn.1) 0
    (finite_singleton (flow a.g r z).1)
    ((mt mem_singleton_iff.mp) (flow_diff hn.2.1).symm)
    ((mt mem_singleton_iff.mp) (flow_ne hn.2.2))
  exact ⟨S,fun x => hS x .zero,e,g.congr d.symm,n _ rfl⟩

/-! ## Undoing the gauge -/

lemma vdiff_qdot {V : V 4 → V 4} (hr : Bichar.Regular g z.1) (hn : z.2 ≠ 0)
    (hs : speed g φ z = 0) (hv : Sm V z.1) :
    vdiff φ (qdot g V) z = grad φ z.1 ⬝ᵥ V z.1 := by
  rcases z with ⟨x,p⟩
  rw [vdiff, verticalOf, ← fderiv_fiber (diff_qdot hr hn hv.diff), ← grad_dot]
  change grad (fun q => wav (g x) q ⬝ᵥ V x) p ⬝ᵥ sp (grad φ x) = grad φ x ⬝ᵥ V x
  rw [speed, Sky.fst_rayGen, ← grad_dot, tang, dot_tx, mul_one] at hs
  rw [Fiber.grad_wav hr.sliced hn, Fiber.grad_lift hr.sliced hn,
    add_dotProduct, smul_dotProduct, neg_dotProduct, dotProduct_comm (Bichar.vel (g x) p),
    ← eq_neg_of_add_eq_zero_left hs]
  rw [smul_eq_mul, dotProduct_comm (grad φ x)]
  exact (dot_tx ..).symm.trans (by rw [tx_sp])

lemma Hit.undo [Calculus] (h : Hit a γ ψ z c r) {T : Turn} (hf : Focus a ψ z T)
    (hv : ∀ (f : ℝ → Sky) (s : ℝ), f s = z → Sm f s →
      (∀ᶠ t in 𝓝 s, speed a.g (diff ψ) (f t) = 0) →
      (∀ k : V 4, bil (a.g z.1)⁻¹ k k = 0 → k ⬝ᵥ (fderiv ℝ f s 1).1 = 0 → k = 0) →
      (fun t => vdiff (diff ψ) (T.apply a).y (f t)) =ᵈ[s] 0) :
    OnPath a ψ z := by
  intro f s e sm hs hn
  apply (hv f s e sm hs hn).congr_sub
  subst z
  filter_upwards [sm.beat_cont.eventually h.lit.good.eventually, hs,
    sm.beat_cont.fst.eventually hf.here.eventually,
    sm.beat_cont.fst.eventually (eventually_all.mpr fun i =>
      (h.station i).eventually.and (hf.exact' i))] with t ha hc ht hp
  intro _
  have eq (i) : a.y (graph (ψ i) (f t).1) = grad (ψ i) (f t).1 ⬝ᵥ T.here (f t).1 := by
    rw [← (hp i).1.cov]
    exact sub_eq_zero.mp (hp i).2
  rw [eq, eq, ← sub_dotProduct, ← grad_diff (fun i => (hp i).1.eik.sm),
    ← vdiff_qdot ha.regular ha.ne hc ht.weak.reps.sm]
  rw [Pi.zero_apply, sub_zero, Turn.apply, subGauge_y, vdiff, vdiff, vdiff,
    fderiv_sub ha.weak_y.reps.sm.diff (ha.high_qdot ht.weak).weak.reps.sm.diff]
  rfl

end Stab.Port.Beat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
