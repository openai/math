module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Envelope
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice

/-!
# Regularizing the Lyapunov metric

The usual local smoothing principle for a Lipschitz function with a
continuous derivative along a Lipschitz flow applies here (compare
the weights in ADS ysetup). We need quantitative control both of
jets and of the approximation error. Prove this by considering two
sizes of smoothing at once: the smoothing radius we plan to use
(can afford inverse powers), and arbitrarily finer smoothing.

In this file: local smoothing, and its application to differentiation
along the flow in section variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open Ultra RM Action Years Matrix WGeo.Ray
open Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget} {A B : Hy ℝ}

open MeasureTheory

namespace Powder

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E]

open Measure (addHaar)

def ball : Set E := Metric.closedBall 0 2

omit [MeasurableSpace E] [BorelSpace E] in
lemma compact : IsCompact (ball (E := E)) := isCompact_closedBall ..

def bump : ContDiffBump (0 : E) := ⟨1/2,1,by norm_num,by norm_num⟩

def flour (u : E) := bump.normed addHaar u

lemma smooth_flour : ContDiff ℝ ∞ (flour (E := E)) := bump.contDiff_normed

lemma flour_support {u : E} (h : flour u ≠ 0) : ‖u‖ < 1 := by
  change u ∈ Function.support (bump.normed addHaar) at h
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at h
  exact h

def mean (g : E → F) := ∫ u in ball, flour u • g u ∂addHaar

omit [FiniteDimensional ℝ F] in
lemma mean_whole (g : E → F) : mean g = ∫ u, flour u • g u ∂addHaar := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u h => ?_
  rw [show flour u = 0 from by
    by_contra e
    exact h (by simpa [ball] using (flour_support e).le.trans (by norm_num : (1:ℝ) ≤ 2)),
    zero_smul]

lemma mean_const (v : F) : mean (fun _ : E => v) = v := by
  rw [mean_whole]
  exact ContDiffBump.integral_normed_smul ..

def blur (g : E → F) (δ : ℝ) (x : E) := mean fun u => g (x + δ • u)

/-- Joint smoothness on the parameter graph. -/
lemma graph_integral {f : E → E → ℝ} {g : E → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContinuousOn g ball) (x : E) :
    let h := fun z => ∫ u in ball, f z u • g u ∂addHaar
    ContDiffAt ℝ ∞ h x ∧
      ∀ (k : ℕ) (C : ℝ), (∀ u ∈ ball, jnorm k (fun z => f z u • g u) x ≤ C) →
        jnorm k h x ≤ C * (addHaar.real (ball (E := E))) := by
  intro h
  borelize F
  let p := fun u => (u,g u)
  have c : ContinuousOn p ball := continuousOn_id.prodMk hg
  let K := p '' ball
  have hk : IsCompact K := compact.image_of_continuousOn c
  let ν := (addHaar.restrict ball).map p
  have hp : AEMeasurable p (addHaar.restrict ball) :=
    c.aestronglyMeasurable compact.measurableSet |>.aemeasurable
  have : IsFiniteMeasure (addHaar.restrict (ball (E := E))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact.measure_lt_top⟩
  have e : ν.restrict K = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (ae_map_iff hp hk.measurableSet).mpr
      ((ae_restrict_mem compact.measurableSet).mono fun u hu => ⟨_,hu,rfl⟩)
  have a : ν.real K = addHaar.real (ball (E := E)) := by
    unfold Measure.real
    rw [← Measure.restrict_apply_univ,e]
    simp [ν,Measure.map_apply_of_aemeasurable hp]
  let G := fun z (r : E × F) => f z r.1 • r.2
  have d : ContDiff ℝ ∞ (Function.uncurry G) :=
    (hf.comp (contDiff_fst.prodMk contDiff_snd.fst)).smul contDiff_snd.snd
  have eq : h = fun z => ∫ r in K, G z r ∂ν := by
    funext z
    have c : Continuous (G z) := d.continuous.comp (continuous_const.prodMk continuous_id)
    rw [e]
    exact (integral_map hp c.aestronglyMeasurable).symm
  rw [eq,← a]
  refine ⟨contDiffAt_setIntegral_compact hk (fun _ _ => d.contDiffAt) (by simp),
    fun k C b => jnorm_setIntegral_compact hk
      (fun _ _ => (d.of_le ((WithTop.coe_le_coe.mpr le_top) : (k : ℕ∞ω) ≤ ∞)).contDiffAt) ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact b u hu

def shift (δ : ℝ) (x z u : E) := flour (-(δ⁻¹ • (z-x))+u)

lemma shift_smooth (δ : ℝ) (x : E) : ContDiff ℝ ∞ (Function.uncurry (shift δ x)) :=
  smooth_flour.comp (by fun_prop)

omit [FiniteDimensional ℝ F] in
lemma blur_shift {δ : ℝ} (hd : 0 < δ) (g : E → F) (x : E) :
    blur g δ =ᶠ[𝓝 x] (fun z => ∫ u in ball, shift δ x z u • g (x+δ • u) ∂addHaar) := by
  filter_upwards [Metric.ball_mem_nhds x hd] with z hz
  rw [Metric.mem_ball,dist_eq_norm] at hz
  rw [blur, mean_whole,
    ← integral_add_left_eq_self (fun u => flour u • g (z+δ • u)) (-(δ⁻¹ • (z-x)))]
  have e (u : E) : z+δ • (-(δ⁻¹ • (z-x))+u) = x+δ • u := by
    rw [smul_add,smul_neg,smul_inv_smul₀ hd.ne']; abel
  simp only [e]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  suffices shift δ x z u = 0 by rw [this,zero_smul]
  by_contra ne
  have a := flour_support ne
  have b : ‖δ⁻¹ • (z-x)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le,
      inv_mul_lt_iff₀ hd,mul_one]; exact hz
  have c := norm_add_le (δ⁻¹ • (z-x)) (-(δ⁻¹ • (z-x))+u)
  rw [add_neg_cancel_left] at c
  exact hu (by rw [ball,Metric.mem_closedBall,dist_zero_right]; linarith only [a,b,c])

lemma blur_smooth {δ : ℝ} (hd : 0 < δ) {g : E → F} {x : E}
    (c : ContinuousOn (fun u => g (x+δ • u)) ball) : ContDiffAt ℝ ∞ (blur g δ) x :=
  (graph_integral (shift_smooth δ x) c x).1.congr_of_eventuallyEq (blur_shift hd ..)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ball_small {u : Hy E} (hu : Ev (u ∈ ball)) : ‖u‖ ≲ 1 := by
  simp only [ball, Metric.mem_closedBall,dist_zero_right] at hu
  ugrow [hu]

lemma blur_jet {δ : Hy ℝ} (hd : Ev (0 < δ)) (lo : 1 ≲[b] δ) {g : Hy (E → F)} {x : Hy E}
    (c : Ev (ContinuousOn (fun u => g (x+δ • u)) ball))
    (hb : ∀ u : Hy E, Ev (u ∈ ball) → ‖g (x+δ • u)‖ ≲[b] 1) :
    AllJetAt b 1 (blur g δ) x := by
  intro k
  let p : Hy (E → E → F) := fun u z => shift δ x z u • g (x+δ • u)
  obtain ⟨C,hC,hpos,e⟩ := jetAt_uniform b (· ∈ ball) (fun _ => k) (fun _ => 1) p (fun _ => x)
    (by
      intro u hu
      have z : AllJetAt b 1 (fun z => δ⁻¹ • (z-x)) x :=
        ((AllJetAt.const (A := 1) (by ugrow [lo])).smul (Division.jet_center x)).mono
          (by ugrow [])
      have j := z.neg.add (AllJetAt.const (c := u) (by ugrow [ball_small hu]))
      have jf : AllJetAt b 1 (fun w => shift δ x w u) x :=
        j.comp_left (.of_compact compact (fun _ _ => smooth_flour.contDiffAt)
          (by simpa using hu))
      exact ((jf.smul (.const (hb u hu))).mono (by ugrow []) k))
  refine JetAt.congr ?_ (hd.mono fun hd => blur_shift hd g x)
  apply JetAt.of_bound (B := C * addHaar.real (ball (E := E))) (by ugrow [hC])
  filter_upwards [c,e] with _ c e
  obtain ⟨a,f⟩ := graph_integral (shift_smooth δ x) c x
  exact ⟨a.of_le (WithTop.coe_le_coe.mpr le_top),f k C
    (fun y hy => by simpa only [abs_one,mul_one] using (e y hy).2)⟩

omit [FiniteDimensional ℝ F] in
lemma integrable {g : E → F} (h : ContinuousOn g ball) :
    IntegrableOn (fun u => flour u • g u) ball addHaar :=
  (smooth_flour.continuous.continuousOn.smul h).integrableOn_compact compact

lemma fixed (L : F →L[ℝ] F) {g : E → F} (c : ContinuousOn g ball)
    (h : ∀ u ∈ ball, L (g u) = g u) :
    L (mean g) = mean g := by
  rw [mean,← L.integral_comp_comm (integrable c)]
  exact setIntegral_congr_fun compact.measurableSet (fun u hu => by rw [map_smul,h u hu])

lemma mean_delta {f g : E → F} (cf : ContinuousOn f ball) (cg : ContinuousOn g ball)
    (d : F) : ∃ u ∈ ball, ‖mean f - mean g - d‖ ≤ ‖f u - g u - d‖ := by
  let h := fun u => f u - g u - d
  have c : ContinuousOn h ball := (cf.sub cg).sub continuousOn_const
  obtain ⟨u,hu,m⟩ := compact.exists_isMaxOn (by exact ⟨0,by simp [ball]⟩) c.norm
  refine ⟨u,hu,?_⟩
  have a := integrable cf
  have b := integrable cg
  conv_lhs => rw [← mean_const (E := E) d]
  unfold mean
  rw [← integral_sub a b]
  simp only [← smul_sub]
  rw [← integral_sub (integrable (g := fun x => f x - g x) (cf.sub cg)) (integrable continuousOn_const)]
  simp only [← smul_sub]
  change ‖mean h‖ ≤ ‖h u‖
  rw [← mean_const (E := E) ‖h u‖]
  exact norm_integral_le_of_norm_le (integrable continuousOn_const)
    ((ae_restrict_mem compact.measurableSet).mono fun v hv => by
      have n : 0 ≤ flour v := bump.nonneg_normed _
      rw [norm_smul, Real.norm_of_nonneg n, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (m hv) n)

lemma mean_near {f g : Hy (E → F)} (cf : Ev (ContinuousOn f ball))
    (cg : Ev (ContinuousOn g ball)) {d : Hy F}
    (h : ∀ u : Hy E, Ev (u ∈ ball) → ‖f u-g u-d‖ ≺[b] A) :
    ‖mean f - mean g - d‖ ≺[b] A := by
  obtain ⟨u,e⟩ := ev_exists.mp ((cf.and cg).mono fun p => mean_delta p.1 p.2 d)
  ugrow [h u e.left,e.right]

lemma mean_approx {f : Hy (E → F)} (cf : Ev (ContinuousOn f ball)) {d : Hy F}
    (h : ∀ u : Hy E, Ev (u ∈ ball) → ‖f u-d‖ ≺[b] A) :
    ‖mean f - d‖ ≺[b] A := by
  simpa only [mean_const, sub_zero] using
    (mean_near cf (.of_forall continuousOn_const) (g := fun _ => d) (d := 0)
      (by simpa only [sub_zero] using h))

end Powder

lemma tiny_secant {f : Hy (ℝ → E)} {v : Hy E} {t : Hy ℝ}
    (hd : ∀ u : Hy ℝ, u ≺[b] 1 → ∃ w : Hy E,
        Ev (HasDerivAt f w u) ∧ ‖w-v‖ ≺[b] 1)
    (ht : Ev (t ≠ 0)) (tiny : t ≺[b] 1) :
    ‖f t - f 0 - t • v‖ ≺[b] t := by
  have e (u : Hy ℝ) (hu : Ev (u ∈ uIcc 0 t)) :
      Ev (HasDerivAt f (deriv f u) u) ∧ ‖deriv f u - v‖ ≺[b] 1 := by
    have a : Ev (|u| ≤ |t|) := by
      simpa using hu.mono (fun h => abs_sub_left_of_mem_uIcc h)
    obtain ⟨w,d,h⟩ := hd u (by ugrow [a,tiny])
    have eq : Ev (deriv f u - v = w-v) := d.mono fun d => by rw [d.deriv]
    exact ⟨d.mono fun d => by rw [d.deriv]; exact d, by vgrow [eq,h]⟩
  obtain ⟨C,hC,_,bc⟩ := b.uniform_little (· ∈ uIcc 0 t) (fun u => ‖deriv f u - v‖) (fun _ => 1)
    (fun u hu => (e u hu).2.little)
  have d : Ev (∀ u ∈ uIcc 0 t, HasDerivAt f (deriv f u) u) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (e u hu).1
  have a : Ev (‖f t - f 0 - t • v‖ ≤ C * |t|) := by
    filter_upwards [d,bc] with _ d bc
    have g (u) (hu : u ∈ uIcc 0 t) :
        HasDerivAt (fun y => f y - y • v) (deriv f u - v) u := by
      simpa using! (d u hu).sub ((hasDerivAt_id' u).smul_const v)
    simpa only [sub_zero,Real.norm_eq_abs,zero_smul,sub_right_comm _ (t • v) (f 0)] using!
      (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (g u hu).hasDerivWithinAt)
        (C := C) (by simpa using bc)
        left_mem_uIcc right_mem_uIcc
  ugrow [a,hC,ht]

lemma derivative_approx {f : Hy (ℝ → E)} {v w : Hy E}
    (hd : Ev (HasDerivAt f w 0))
    (h : ∀ t : Hy ℝ, Ev (t ≠ 0) → t ≺[b] 1 → ‖f t - f 0 - t • v‖ ≺[b] t) :
    ‖w-v‖ ≺[b] 1 := by
  obtain ⟨δ,a,p⟩ := b.exists_eps
  have e : Ev (∃ t, t ≠ 0 ∧ |t| < δ ∧ ‖w - t⁻¹ • (f t - f 0)‖ < δ) := by
    filter_upwards [hd,p] with _ hd p
    have c := (hasDerivAt_iff_tendsto_slope.mp hd) (Metric.ball_mem_nhds w p)
    obtain ⟨t,ne,ht,s⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin)
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 p)) c)).exists
    refine ⟨t,ne, by simpa [Metric.mem_ball] using ht, ?_⟩
    rw [← dist_eq_norm,dist_comm]
    have u : _root_.slope f 0 t ∈ Metric.ball w δ := s
    simpa only [Metric.mem_ball,slope_def_module,sub_zero] using u
  obtain ⟨t,d⟩ := ev_exists.mp e
  obtain ⟨ne,ht,s⟩ := (show _ ∧ _ ∧ _ from ⟨d.left,d.right.left,d.right.right⟩)
  have eq : Ev ((w - t⁻¹ • (f t - f 0))+t⁻¹ • (f t - f 0 - t • v) = w-v) :=
    ne.mono fun ne => by rw [smul_sub _ _ (t • v),inv_smul_smul₀ ne]; abel
  vgrow [eq,h t ne (by ugrow [a,ht]),s,ne,a]

/-! ## A lifted short ray -/

lemma read_cont {y : Loft} (hy : y.2.1 ≠ 0) : ContinuousAt read y :=
  chart_isometry.isEmbedding.isInducing.continuousAt_iff.mpr
    (continuousAt_fst.prodMk
      ((cd_normalize (k := 1) (p := y.2) hy).continuousAt.comp continuousAt_snd))

namespace Lift

def sound (y : Loft) : Prop := y.2 ∈ valid
def extent (y : Loft) : ℝ := rad y.2.1

def airMap (G : Rate) (y : Loft) : Square := G (read y)

section

variable [StagePt]

def shift (s : Sense) (y : Loft) (u : ℝ) : Stop := go s (y.1+u) (read y)

/-- Ambient path; retains both radii. -/
def air (s : Sense) (y : Loft) (u : ℝ) : Loft :=
  let z := shift s y u
  (z.1, extent y • z.2.1.1, (heft (read y) / heft z) • z.2.2)

def speed (s : Sense) (y : Loft) (u : ℝ) : Loft :=
  let z := shift s y u
  (1, extent y • (wide s z).1,
    (heft (read y) / heft z) • ((wide s z).2 - gain s z • z.2.2))

variable [FlowTheory] (g : Good bothMetric) (s : Sense) {y : Loft} (hy : sound y)
include g hy

lemma shift_valid (u : ℝ) : Valid (shift s y u) := go_valid g s _ hy.2

lemma air_deriv (u : ℝ) : HasDerivAt (air s y) (speed s y u) u := by
  let x := read y
  have hx : Valid x := hy.2
  have dt := (hasDerivAt_id' u).const_add y.1
  let z := shift s y u
  have dq : HasDerivAt (fun v => (shift s y v).2.1.1) (wide s z).1 u := by
    simpa only [one_smul] using! (g.flow_fst_deriv s y.1 _ hx).scomp u dt
  have dp : HasDerivAt (fun v => (shift s y v).2.2) (wide s z).2 u := by
    simpa only [one_smul] using! (g.flow_snd_deriv s y.1 _ hx).scomp u dt
  have dh : HasDerivAt (fun v => heft (shift s y v)) (gain s z * heft z) u := by
    simpa only [one_smul] using! (heft_deriv g s hx _).scomp u dt
  have p : 0 < heft z := (shift_valid g s hy _).pos
  have dk : HasDerivAt (fun v => heft x / heft (shift s y v))
      (-(heft x / heft z * gain s z)) u := by
    convert! (hasDerivAt_const u (heft x)).div dh p.ne' using 1
    change _ = (0 * heft z - _) / (heft z)^2
    field_simp
    ring
  change HasDerivAt _ (1, extent y • (wide s z).1,
    (heft x / heft z) • ((wide s z).2 - gain s z • z.2.2)) u
  rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
  exact dt.prodMk ((dq.const_smul (extent y)).prodMk (dk.smul dp))

lemma shift_zero : shift s y 0 = read y := by rw [shift,add_zero]; exact go_self g s (x := read y) hy.2

lemma air_zero : air s y 0 = y := by
  simp only [air,shift_zero g s hy,
    div_self (Valid.pos (x := read y) hy.2).ne',one_smul]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change rad y.2.1 • (unit y.2.1).1 = y.2.1
  rw [unit_val hy.1,dir,smul_inv_smul₀ (rad_pos_iff.mpr hy.1).ne']

lemma airMap_air {G : Rate} (l : Level G) (u : ℝ) :
    airMap G (air s y u) = G (shift s y u) := by
  let z := shift s y u
  have hz := shift_valid g s hy u
  convert! l z hz (heft (read y) / heft z) (div_pos (Valid.pos (x := read y) hy.2) hz.pos)
    using 1
  unfold airMap
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change unit (extent y • z.2.1.1) = z.2.1
  rw [extent,unit_smul (rad_pos_iff.mpr hy.1),unit_of_sphere]

omit g hy [FlowTheory] in
lemma air_chart (x : Stop) (hx : heft x = 1) (u : ℝ) :
    air s (chart x) u = chart (slim (go s (x.1+u) x)) := by
  have e : extent (chart x) = 1 := rad_eq_one.mpr x.2.1.2
  simp only [air,shift,read_chart,hx,e,one_div,one_smul]
  rfl

end

structure Cloud (y : Hy Loft) : Prop where
  base : Fat y.2.1
  loaded : Loaded (read y)

variable {y z : Hy Loft}

lemma Cloud.valid (h : Cloud y) : Ev (sound y) := h.base.nz.and h.loaded.nz

lemma Cloud.near (h : Cloud y) (e : ‖y-z‖ ≺ 1) : Cloud z :=
  ⟨h.base.near (by change ‖(y-z).2.1‖ ≺ _; vgrow [e]),
    h.loaded.near (by change ‖(y-z).2.2‖ ≺ _; vgrow [e])⟩

lemma cloud_chart {x : Hy Stop} (h : Loaded x) : Cloud (chart x) :=
  ⟨fat_unit (.of_forall (rad_eq_one.mpr x.2.1.2)),h⟩

lemma base_pair (h : Cloud y) (k : Cloud z) (e : ‖y-z‖ ≲[b] A) :
    Couple b A y.2.1 z.2.1 :=
  ⟨by ugrow [h.base.size],by ugrow [k.base.size],
    by change ‖(y-z).2.1‖ ≲[b] _; vgrow [e]⟩

lemma cloud_read (h : Cloud y) (k : Cloud z) (e : ‖y-z‖ ≲[b] A) :
    Cord b A (read y) (read z) := by
  have q := ((base_pair h k e).dir h.base k.base).congr
    (h.base.nz.mono fun h => (unit_val h).symm) (k.base.nz.mono fun k => (unit_val k).symm)
  have p : Couple b A y.2.2 z.2.2 :=
    ⟨by change ‖(read y).2.2‖ ≲[b] _; ugrow [h.loaded.size],
     by change ‖(read z).2.2‖ ≲[b] _; ugrow [k.loaded.size],
     by change ‖(y-z).2.2‖ ≲[b] _; vgrow [e]⟩
  exact .mk' h.loaded k.loaded
    (by change (y-z).1 ≲[b] _; vgrow [e])
    (q.prod p).delta

lemma airMap_delta {G : Hy Rate} (g : Cordal b G) (h : Cloud y) (k : Cloud z)
    (e : ‖y-z‖ ≺[b] A) :
    ‖airMap G y - airMap G z‖ ≺[b] A := by
  unfold airMap
  ugrow [e,(g (cloud_read h k (.refl _))).delta]

section
variable [Stage] [FlowTheory] [Cabin] {t u : Hy ℝ}

lemma shift_pair (s : Sense) (h : Cloud y) (k : Cloud z)
    (e : ‖y-z‖ ≲[b] A) (ht : t ≲ 1) (hu : u ≲ 1) (d : t-u ≲[b] A) :
    Cord b A (shift s y t) (shift s z u) := by
  change Cord b A (go s ((read y).1+t) _) (go s ((read z).1+u) _)
  have c := cloud_read h k e
  refine c.cruise s (by simpa using ht) (by simpa using hu) ?_
  have a : Ev ((read y).1+t-((read z).1+u) = (read y).1-(read z).1+(t-u)) :=
    .of_forall (add_sub_add_comm ..)
  ugrow [c.temporal,d,a]

lemma speed_pair (s : Sense) (h : Cloud y) (k : Cloud z)
    (e : ‖y-z‖ ≲[b] A) (ht : t ≲ 1) (hu : u ≲ 1) (d : t-u ≲[b] A) :
    Couple b A (speed s y t) (speed s z u) := by
  have c := shift_pair s h k e ht hu d
  have p := c.spatial.snd
  have a := c.heft.inv (b.of_bound c.left.rad.2) (b.of_bound c.right.rad.2)
  have v := c.velocity s
  have g := (p.bil v.snd dotProductB).mul (a.mul a)
  simp only [speed,div_eq_mul_inv]
  exact (Couple.const 1).prod
    (((base_pair h k e).rad.smul v.fst).prod
      (((cloud_read h k e).heft.mul a).smul (v.snd.sub (g.smul p))))

lemma speed_bound (s : Sense) (h : Cloud y) : ‖speed s y 0‖ ≲[b] 1 :=
  (speed_pair (b := b) s h h (.refl _) (by ugrow []) (u := 0) (by ugrow [])
    (by ugrow [])).left

lemma air_secant (s : Sense) (h : Cloud y) (k : Cloud z) (e : ‖y-z‖ ≺[b] 1)
    (ht : Ev (t ≠ 0)) (tiny : t ≺[b] 1) :
    ‖(z+t • speed s y 0) - air s z t‖ ≺[b] t := by
  have eq : Ev (‖(z+t • speed s y 0) - air s z t‖ =
      ‖air s z t - air s z 0 - t • speed s y 0‖) := by
    filter_upwards [k.valid,Cabin.good] with _ k g
    rw [air_zero g s k, norm_sub_rev, sub_add_eq_sub_sub]
  have a : ‖air s z t - air s z 0 - t • speed s y 0‖ ≺[b] t := by
    refine tiny_secant (fun u hu => ⟨speed s z u,
      (Cabin.good.and k.valid).mono (fun p => air_deriv p.1 s p.2 u),?_⟩) ht tiny
    have d := speed_pair (b := b) (A := ‖y-z‖ + |u|) s h k (by ugrow [])
      (t := 0) (by ugrow []) (u := u) (by ugrow [hu]) (by ugrow [])
    ugrow [d.symm.delta,e,hu]
  ugrow [eq,a]

lemma speed_cloud (s : Sense) (h : Cloud y) (tiny : t ≺[b] 1) :
    Cloud (y+t • speed s y 0) :=
  h.near (by
    simp only [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
    vgrow [tiny,speed_bound (b := b) s h])

lemma metric_secant {s : Sense} {κ : Hy ℝ} {G D R : Hy Rate} {active : Hy (Stop → Prop)}
    (f : Crisp b s κ R active G D) (h : Cloud y) (e : ‖y-z‖ ≺[b] 1)
    (ht : Ev (t ≠ 0)) (tiny : t ≺[b] 1) :
    ‖airMap G (z+t • speed s y 0) - airMap G z - t • airMap D y‖ ≺[b] t := by
  have k := h.near e.strict
  have hz : Cloud (z+t • speed s y 0) :=
    (speed_cloud s h tiny).near (by simpa using e.strict)
  have a := air_secant s h k e ht tiny
  have c := airMap_delta f.metric.cord hz (hz.near (by ugrow [a,tiny])) a
  have d : ‖airMap G (air s z t) - airMap G (air s z 0) - t • airMap D y‖ ≺[b] t := by
    refine tiny_secant (f := fun t => airMap G (air s z t))
      (fun u hu => ⟨D (shift s z u), ?_,?_⟩) ht tiny
    · filter_upwards [Cabin.good,k.valid,f.ode,f.metric.level] with _ g k l p
      simp only [airMap_air g s k p]
      simpa only [one_smul] using!
        (l (read z) k.2).1 (z.1+u) |>.scomp u ((hasDerivAt_id' u).const_add z.1)
    · have l := f.deriv (shift_pair (b := b) (A := ‖y-z‖ + |u|) s h k (by ugrow [])
        (t := 0) (by ugrow []) (u := u) (by ugrow [hu]) (by ugrow []))
      have eq : Ev (‖D (shift s z u)-D (shift s y 0)‖ =
          ‖D (shift s z u)-airMap D y‖) :=
        (Cabin.good.and h.valid).mono fun h => by rw [shift_zero h.1 s h.2,airMap]
      ugrow [l.symm.delta,e,hu,eq]
  have q : Ev (airMap G (z+t • speed s y 0) - airMap G z - t • airMap D y =
      (airMap G (z+t • speed s y 0) - airMap G (air s z t)) +
      (airMap G (air s z t) - airMap G (air s z 0) - t • airMap D y)) :=
    (Cabin.good.and k.valid).mono fun k => by rw [air_zero k.1 s k.2]; abel
  vgrow [q,d,c]

end
end Lift

/-! ## Removing the Lipschitz nonsmoothness -/

lemma Q_nonpos {M : Square} (h : ∀ v, ‖v‖ = 1 → Q M v ≤ 0) (v : V 3) :
    Q M v ≤ 0 := by
  by_cases e : v = 0
  · simp [e,Q]
  have hp := norm_pos_iff.mpr e
  specialize h (‖v‖⁻¹ • v) (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp.ne'])
  rw [Q_scale] at h
  exact nonpos_of_mul_nonpos_right h (by positivity)

lemma residual_tolerance {κ r : Hy ℝ} {R G D G' D' : Hy Square}
    (h : Ev (∀ v, Q (residual κ R G D) v ≤ 0))
    (p : Strong b G) (g : Heavy b (r-κ))
    (cr : r ≲[b] 1) (cR : ‖R‖ ≲[b] 1)
    (e : ‖G'-G‖ ≺[b] 1) (d : ‖D'-D‖ ≺[b] 1) :
    Ev (∀ v, Q (residual r R G' D') v ≤ 0) := by
  have ct : ‖Rᵀ‖ ≲[b] 1 := (Couple.refl (A := 1) cR).tr.left
  let M : Hy Square := residual r R (G'-G) (D'-D)
  have a : ‖M‖ ≺[b] 1 := by
    have l : ‖(G'-G)*R‖ ≺[b] 1 := by ugrow [mm_bound (G'-G) R,e,cR]
    have t : ‖Rᵀ*(G'-G)‖ ≺[b] 1 := by ugrow [mm_bound Rᵀ (G'-G),e,ct]
    unfold M residual; vgrow [l,t,e,d,cr]
  suffices Ev (∀ v, ‖v‖ = 1 → Q (residual r R G' D') v ≤ 0) from this.mono fun h => Q_nonpos h
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have hv' := ((Heavy.const zero_lt_two).mul g).mul (p.bound (v := v) (by ugrow [hv]))
  have n : Ev (Q M v ≤ 2*(r-κ)*Q G v) := by
    ugrow [Q_bound M v,a,hv,hv'.pos,hv'.low]
  filter_upwards [n,h] with _ n h
  specialize h v
  have eq : residual r R G' D' =
      residual κ R G D + M - (2*(r-κ)) • G := by
    simp only [M,residual,Matrix.mul_sub,Matrix.sub_mul]
    module
  rw [eq,Q_sub,Q_add,Q_smul]
  linarith only [n,h]

open Powder
open Lift

abbrev LoftMap := Loft → Square

def ticketVal (f : LoftMap) (x : Stop) : Square := f (chart (slim x))

/-- Inequality on a normalized section point. -/
def RayInequality [StagePt] (s : Sense) (r : ℝ) (R : Rate) (f : LoftMap) (x : Stop) : Prop :=
  ∃ D, HasDerivAt (fun u => ticketVal f (go s (x.1+u) x)) D 0 ∧
    ∀ v, Q (residual r (R x) (ticketVal f x) D) v ≤ 0

structure Clean [Stage] (b : Budget) (s : Sense) (r : Hy ℝ) (R : Hy Rate)
    (active : Hy (Stop → Prop)) (f : Hy LoftMap) : Prop where
  jet (x : Hy Stop) : Ev (heft x = 1) → AllJetAt b 1 f (chart x)
  strong (x : Hy Stop) : Ev (heft x = 1) → Strong b (f (chart x))
  law : Ev (∀ x, heft x = 1 → active x → RayInequality s r R f x)

lemma slim_eq {x : Stop} (hx : heft x = 1) : slim x = x := by simp [slim,hx,resize]

namespace Crisp

variable [Stage] {s : Sense} {κ : Hy ℝ} {R G D : Hy Rate} {active : Hy (Stop → Prop)}
  {δ : Hy ℝ} {y : Hy Loft}

omit [Stage] in
lemma endpoint (hd : δ ≺[b] 1) (h : Cloud y) {u : Hy Loft} (hu : Ev (u ∈ ball)) :
    Cloud (y+δ • u) ∧ ‖y-(y+δ • u)‖ ≺[b] 1 := by
  have e : ‖y-(y+δ • u)‖ ≺[b] 1 := by
    simp only [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
    vgrow [hd,ball_small hu]
  exact ⟨h.near e.strict,e⟩

variable (f : Crisp b s κ R active G D) (hd : δ ≺[b] 1)
include f hd

lemma cont (h : Cloud y) :
    Ev (ContinuousOn (fun u => airMap G (y+δ • u)) ball) := by
  unfold ContinuousOn
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  filter_upwards [f.metric.cord.cont f.metric.level,(endpoint hd h hu).1.valid] with _ c v
  exact ((c _ v.2).comp ((read_cont v.1).comp (f := fun u => y+δ • u)
    (by fun_prop))).continuousWithinAt

lemma symm (h : Cloud y) : Ev ((blur (airMap G) δ y).IsSymm) := by
  have v : Ev (∀ u ∈ ball, Valid (read (y+δ • u))) :=
    ev_forall.mpr fun u => ev_imp.mpr fun hu => (endpoint hd h hu).1.loaded.nz
  filter_upwards [f.cont hd h,f.metric.symm,v] with _ c e v
  exact Powder.fixed (transposeL : Square →L[ℝ] Square) c (fun u hu => e _ (v u hu))

lemma approx (h : Cloud y) : ‖blur (airMap G) δ y-airMap G y‖ ≺[b] 1 :=
  mean_approx (f.cont hd h) fun _ hu => by
    simpa only [norm_sub_rev] using airMap_delta f.metric.cord h
      (endpoint hd h hu).1 (endpoint hd h hu).2

variable (p : Ev (0 < δ))
include p

lemma diff (h : Cloud y) : Ev (DifferentiableAt ℝ (blur (airMap G) δ) y) :=
  (p.and (f.cont hd h)).mono fun h => (blur_smooth h.1 h.2).differentiableAt (by simp)

variable [FlowTheory] [Cabin]

lemma approx_deriv (h : Cloud y) :
    ‖fderiv ℝ (blur (airMap G) δ) y (speed s y 0) - airMap D y‖ ≺[b] 1 := by
  refine derivative_approx (f := fun t => blur (airMap G) δ (y+t • speed s y 0))
    ?_ (fun t ht tiny => ?_)
  · filter_upwards [f.diff hd p h] with _ h
    let v := speed s y 0
    have e : y+(0:ℝ) • v = y := by simp
    have d := (show DifferentiableAt ℝ _ (y+(0:ℝ) • v) by rw [e]; exact h)
    simpa only [one_smul,e] using! d.hasFDerivAt.comp_hasDerivAt
      (f := fun t => y+t • v) 0 (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  · simp only [zero_smul,add_zero]
    refine mean_near (f.cont hd (speed_cloud s h tiny)) (f.cont hd h) (fun u hu => ?_)
    have eq : Ev (y+t • speed s y 0+δ • u = (y+δ • u)+t • speed s y 0) :=
      .of_forall (add_right_comm ..)
    have e : Ev (airMap G (y+t • speed s y 0+δ • u)-airMap G (y+δ • u)-t • airMap D y =
        airMap G ((y+δ • u)+t • speed s y 0)-airMap G (y+δ • u)-t • airMap D y) :=
      eq.mono fun e => by rw [e]
    vgrow [e,metric_secant f h (endpoint hd h hu).2 ht tiny]

variable {x : Hy Stop} {r : Hy ℝ}
  (gap : Heavy b (r-κ)) (size : r ≲[b] 1) (m : Motor R)
include gap size m

lemma inequality (hx : Ev (heft x = 1)) (a : Ev (active x)) :
    Ev (RayInequality s r R (blur (airMap G) δ) x) := by
  have hx' : Loaded x := fat_unit hx
  have h := cloud_chart hx'
  have e := f.approx hd h
  have d := f.approx_deriv hd p h
  simp only [airMap, read_chart] at e d
  have neg := residual_tolerance
    (by
      filter_upwards [f.ode,hx'.nz,a] with _ l hx a
      exact (l _ hx).2 a)
    (f.metric.strong hx') gap size (m.cordal.lift.val hx') e d
  filter_upwards [neg,Cabin.good,h.valid,f.diff hd p h,hx] with _ n g v diff eq
  have dc := air_deriv g s v 0
  have db := (show DifferentiableAt ℝ (blur (airMap G) δ) (air s (chart x) 0)
      by rw [air_zero g s v]; exact diff)
    |>.hasFDerivAt.comp_hasDerivAt 0 dc
  rw [air_zero g s v] at db
  refine ⟨_,db.congr_of_eventuallyEq (.of_forall fun u => ?_), ?_⟩
  · rw [Function.comp_apply,air_chart s x eq]
    rfl
  · rw [ticketVal,slim_eq eq]; exact n

omit hd p

theorem clean : ∃ g : Hy LoftMap, Clean b s r R active g := by
  let ok : Hy (ℝ → Prop) := fun δ => ∀ x, heft x = 1 →
    ContinuousOn (fun u => airMap G (chart x+δ • u)) ball ∧
    (∀ u ∈ ball, ‖airMap G (chart x+δ • u)‖ ≤ δ⁻¹) ∧
    Lower δ (blur (airMap G) δ (chart x)) ∧
    (active x → RayInequality s r R (blur (airMap G) δ) x)
  obtain ⟨δ,hp,a,e⟩ := finite_threshold (b := b) ok (by
    intro δ hp hd
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hx' : Loaded x := fat_unit hx
    have h := cloud_chart hx'
    refine (f.cont hd h).and ((ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_).and
      (Ev.and ?_ (ev_imp.mpr (f.inequality hd hp gap size m hx))))
    · unfold airMap
      ugrow [hd,hp, f.metric.cord.val (endpoint hd h hu).1.loaded]
    · have near := f.approx hd h
      simp only [airMap,read_chart] at near
      exact ((f.metric.strong hx').near (f.symm hd h)
        (by simpa only [norm_sub_rev] using near)).lower hd)
  have o : Ev (ok δ) := (e.and hp).mono fun h => h.1 _ h.2 le_rfl
  unfold ok at o
  refine ⟨blur (airMap G) δ, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · refine blur_jet hp a.2 ((o.and hx).mono fun h => (h.1 _ h.2).1) (fun u hu => ?_)
    have cost : Ev (‖airMap G (chart x+δ • u)‖ ≤ δ⁻¹) := by
      filter_upwards [o,hx,hu] with _ o hx hu
      exact (o _ hx).2.1 _ hu
    ugrow [cost,a]
  · exact Strong.of_lower ((o.and hx).mono fun h => (h.1 _ h.2).2.2.1) ⟨hp,a.2⟩
  · exact o.mono fun o x hx => (o x hx).2.2.2

end Crisp

end

/-!
# Lyapunov weights for the long reversal

From clean metrics for the ray flow, construct smooth Lyapunov symbols.
-/

open scoped RealArith

open Ultra RM Action Years Matrix WGeo.Ray
open Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget} {A B : Hy ℝ}

open scoped Real

/-! ## Parameters

Quiet rates are much smaller than the allowed angular growth rate.
Rapid rate is more negative than `-σ`.
We relax the rates a little going to smooth weights; we still retain
room.
-/

section
variable [Request] [Design]

def hushed [Tempo] : ℝ := iota / 10 * sigma
def fast [Tempo] : ℝ := -1.0005 * sigma

section
open scoped Ultra.Auction
variable [Scene]
open scoped Years.TimePrice

lemma soft_size [s : Sparse] : M⁻¹ ≲[faint] 1 := by
  apply BudgetPrice.huge.bound_subpow_iff.mpr
  intro r hr h
  obtain ⟨a,e⟩ := std_zero_iff.mp hr
  price [e,h]

attribute [local price_rule faint] soft_size

variable [Pace]

lemma speed_small [Timing] : sigma ≲ 1 := by price [Timing.rates]

lemma speed_heavy [Timing] [Sparse] : Heavy faint sigma := by
  constructor <;> price [Timing.rates]

lemma hush_gap [Timing] [Sparse] : Heavy faint (hushed-quiet) := by
  unfold hushed quiet
  constructor <;> price [Timing.rates]

lemma fast_gap [Timing] [Sparse] : Heavy faint (fast-rapid) := by
  refine ((Heavy.const (a := 0.0005) (by norm_num)).mul speed_heavy).congr ?_
  exact .of_forall (by intro; unfold fast rapid; ring)

lemma slow_cost [Timing] [Sparse] [Span] [GoodSpan] (t : Hy ℝ) : slow t ≲[faint] 1 := by
  price [Timing.slow_bound t,Timing.rates,Timing.tT_bounds]

open WGeo in
lemma tickets [Stage] [Sparse] [Timing] [Yard] [YardOptics] [Soft.Geo.Match] :
    ∃ L : Hy ℝ, Ticket faint Yard.span L := by
  obtain ⟨a,pa,h⟩ := YardOptics.circ.rates
  refine ⟨d ^ (-a), speed_small, ?_, ?_, ?_⟩
  · filter_upwards [both_eq_dome,h] with _ e h; rwa [e]
  · price []
  · price []

lemma active_in [Timing] [Span] [GoodSpan] :
    Ev (∀ t ∈ hearth, |t|+2*π ≤ WGeo.Yard.span) := by
  unfold hearth WGeo.Yard.span
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  change Ev (-4*L ≤ t ∧ t ≤ tT+3*L) at ht
  price [ht,Timing.tT_bounds,Real.pi_le_four]

lemma slow_iter [Timing] [Sparse] [Span] [GoodSpan] (k : ℕ) (t : Hy ℝ) :
    ‖iteratedFDeriv ℝ k slow t‖ ≲[faint] 1 := by
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rcases eq_or_ne k 0 with rfl|h
  · simpa using (show ‖slow t‖ ≲[faint] 1 by ugrow [slow_cost t])
  · have e : Ev (|iteratedDeriv k slow t| ≤ d ^ 6) :=
      (Timing.derivatives k h).mono fun g => (g t).1
    price [e]

lemma slow_jet [Timing] [Sparse] [Span] [GoodSpan] (t : Hy ℝ) :
    AllJetAt faint 1 slow t := by
  intro k
  refine JetAt.of_iter (Timing.smooth.mono fun h =>
    (h.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (fun i hi => ?_)
  let j : Hy (Fin (k+1)) := ⟨min i k, Nat.lt_succ_of_le (min_le_right ..)⟩
  obtain ⟨n,e⟩ := pin j
  have a : Ev (‖iteratedFDeriv ℝ i slow t‖ = ‖iteratedFDeriv ℝ n.val slow t‖) := by
    filter_upwards [e,hi] with _ e hi
    rw [← e, show j.val = i from min_eq_left hi]
  ugrow [a,slow_iter n.val t]

end
end

/-! ## A conic cutoff -/

def ratio (x : Spot) : ℝ :=
  space x.view.ζ ⬝ᵥ space x.view.ζ

def mask (x : Spot) : ℝ :=
  Real.smoothTransition (20 * ratio x - 1)

lemma ratio_eq (x : Spot) :
    ratio x = (rad (space x.ζ) / rad x.ζ)^2 := by
  rw [ratio,← rad_sq]
  change rad (space ((rad x.ζ)⁻¹ • x.ζ)) ^ 2 = _
  rw [space_smul,rad_smul,abs_of_nonneg (inv_nonneg.mpr (rad_nonneg _)),div_eq_inv_mul]

lemma ink_ratio [HPeriod] : Ink b 1 0 ratio :=
  (Ink.covector.view.map getSpace).dot (Ink.covector.view.map getSpace)

lemma ink_mask [HPeriod] : Ink b 1 0 mask :=
  (((Ink.fixed 20).mul ink_ratio).sub (.fixed 1)).transition

lemma mask_bounds (x : Spot) : mask x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma mask_off {x : Spot} (h : ratio x < 1/20) : mask x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rarith [h])

lemma Lit.mask {s : Sense} {x : Spot} (h : Lit s x.ζ) (hx : x.valid) :
    mask x = 1 := by
  have e : rad x.ζ ^ 2 = (x.ζ 0)^2 + rad (space x.ζ)^2 := by
    rw [rad_sq,rad_sq,dotProduct,Fin.sum_univ_succ,pow_two]
    rfl
  have d : |x.ζ 0| ≤ 2 * rad (space x.ζ) := by
    have p := rad_pos_iff.mpr h.nz
    obtain ⟨a,b⟩ := abs_lt.mp h
    simpa using show |s.val * (-x.ζ 0)| ≤ _ from abs_le.mpr
      ⟨by rarith [a,p],by rarith [b,p]⟩
  have a : 1/10 ≤ ratio x := by
    rw [ratio_eq,div_pow,le_div_iff₀ (pow_pos (rad_pos_iff.mpr hx) _),e]
    have z := pow_le_pow_left₀ (abs_nonneg _) d 2
    rw [sq_abs] at z
    rarith [z,sq_nonneg (rad (space x.ζ))]
  exact Real.smoothTransition.one_of_one_le (by rarith [a])

lemma open_region {x : Spot} (h : 1/20 ≤ ratio x) : space x.ζ ≠ 0 := by
  intro e
  rw [ratio_eq,e,rad_zero,zero_div] at h
  norm_num at h

lemma region_fat {x : Hy Spot} (hx : Ev x.unit) (h : Ev (1/20 ≤ ratio x)) :
    Fat (space x.ζ) := by
  have d : Ev (1/20 ≤ rad (space x.ζ)^2) := by
    filter_upwards [hx,h] with _ hx h
    rwa [ratio_eq,hx,div_one] at h
  change ‖getSpace x.ζ‖ ≐ 1
  change Ev (1/20 ≤ rad (getSpace x.ζ)^2) at d
  vgrow [d,rad_size (getSpace x.ζ),(fat_unit hx).size]

lemma World.path [StagePt] [Period] [DispersionAPI] [FlowTheory]
    {s : Sense} (w : World s) {f : Panel E} (hc : Clear f) (r : Regular f)
    {x : Stop} (hx : Valid x) :
    HasDerivAt (fun u => f (cover s (go s u x))) (H s f (cover s x)) x.1 := by
  have v : (roof _ _ _).valid := (go_valid w.good s x.1 hx).cover s
  have h := w.transport hc x.1 x.1 hx (r _ v)
  change HasDerivAt (fun u => f (cover s (go s u x)))
    (H s f (cover s (go s x.1 x))) x.1 at h
  rwa [go_self w.good s hx] at h

lemma ticket_level (g : LoftMap) : Level (ticketVal g) := by
  intro x hx r hr
  have e : slim (resize x r) = slim x := by
    rw [slim,resize_heft x hr,_root_.mul_inv_rev]
    simp only [slim,resize,smul_smul,inv_mul_cancel_right₀ hr.ne']
  rw [ticketVal,e]; rfl

/-! ## A periodic extension -/

section
variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

def stairs (x : Spot) : Stop :=
  ((sigma)⁻¹ * slow x.p.1, x.p.2, dir (space x.ζ))

lemma stairs_link {x y : Spot} {r : ℝ} (h : x.Link y r) : stairs y = stairs x := by
  cases h with
  | dil r hr =>
    simp only [stairs,Spot.dil,space_smul,dir_smul hr]
  | shift =>
    change ((sigma)⁻¹ * slow (x.p.1 + Yperiod),x.p.2,_) = stairs x
    rw [slow_periodic]; rfl
  | seam => rfl

lemma stairs_heft {x : Spot} (h : 1/20 ≤ ratio x) : heft (stairs x) = 1 :=
  rad_dir (open_region h)

/-- Periodize in time, pull back in space using just direction,
and blend with the identity off cone. -/
def matte (g : LoftMap) (x : Spot) : Square :=
  (1-mask x) • 1 + mask x • g (chart (stairs x))

lemma matte_low (g : LoftMap) {x : Spot} (h : ratio x < 1/20) :
    matte g x = 1 := by simp [matte,mask_off h]

end

section
variable [Scene] [Pace] [Span]

lemma ink_slow [Timing] [Sparse] [GoodSpan] :
    Ink faint 1 0 (fun x => slow x.p.1) where
  law := .of_forall (by
    intro _ x y r _ h
    rw [zpow_zero,one_smul]
    cases h with
    | shift => exact slow_periodic _
    | _ => rfl)
  jet x _ := ((slow_jet x.p.1).pull_fst x.p.2.1).pull_fst x.ζ

lemma stairs_jet [Timing] [Sparse] [GoodSpan] {x : Hy Spot}
    (hx : Ev x.unit) (h : Ev (1/20 ≤ ratio x)) :
    AllJetAt faint 1 (look x.side (fun y => chart (stairs y))) (place x) := by
  have t : Ink faint 1 0 (fun y => (sigma)⁻¹ * slow y.p.1) :=
    .mul (.scalar (by ugrow [speed_heavy.low])) ink_slow
  have z : AllJetAt faint 1 (fun z : Deck => (unit z.1.2).1) (place x) :=
    dial_jet
      (fun z hz => (unit_cd (dial_ne hz).1).comp (f := fun z : Deck => z.1.2) z (by fun_prop))
      (fun _ _ _ => by rw [rise_add]; rfl) hx
  refine (t.jet x hx).prodMk (z.prodMk
    (((Ink.covector.map getSpace).jet x hx).comp_left (g := dir) ?_))
  obtain ⟨r,R,p,_,_,a⟩ := (region_fat hx h).bounds
  exact .of_compact (compact_annulus r R)
    (fun _ h => contDiffAt_dir (rad_pos_iff.mp (p.trans_le h.1))) a

namespace Clean
variable [Stage] {s : Sense} {r : Hy ℝ} {R : Hy Rate} {active : Hy (Stop → Prop)}
  {g : Hy LoftMap} (f : Clean faint s r R active g)
include f

lemma ink [Timing] [Sparse] [GoodSpan] : Ink faint 1 0 (matte g) where
  law := by
    filter_upwards [(ink_mask (b := faint)).law] with _ l
    intro x y a hx h
    rw [zpow_zero,one_smul,matte,matte,l.same hx h,stairs_link h]
  jet x hx := by
    rcases ev_or.mp (show Ev (ratio x < 1/20 ∨ 1/20 ≤ ratio x) from
      .of_forall (lt_or_ge ..)) with h|h
    · refine (AllJetAt.const (c := 1) (.const _)).congr ?_
      filter_upwards [hx,h,(ink_ratio (b := faint)).reg] with _ hx h r
      have t : look x.side ratio (place x) < 1/20 := by simpa using h
      filter_upwards [(r _ hx.valid).has.continuousAt.eventually (gt_mem_nhds t)] with z hz
      exact matte_low _ hz
    have m := (ink_mask (b := faint)).jet x hx
    have t := (stairs_jet hx h).comp_left (g := g) (by
      simp only [look_place]
      exact f.jet _ (h.mono fun h => stairs_heft h))
    exact ((((AllJetAt.const (c := 1) (.const _)).sub m).smul
      (.const (.const _))).add (m.smul t)).mono (by ugrow [])

lemma matte_strong (x : Hy Spot) : Strong faint (matte g x) := by
  rcases ev_or.mp (show Ev (ratio x < 1/20 ∨ 1/20 ≤ ratio x) from
    .of_forall (lt_or_ge ..)) with h|h
  · exact Strong.one.congr (h.mono fun h => (matte_low _ h).symm)
  · exact Strong.one.mix (f.strong _ (h.mono fun h => stairs_heft h))
      (.of_forall (mask_bounds _))

end Clean
end

section
variable [Moment] [Tempo] [Horizon] [StagePt] {s : Sense}

def Scope (s : Sense) (radial : Bool) (x : Stop) : Prop :=
  Valid x ∧ x.1 ∈ hearth ∧ (radial = true → badge (cover s x) = 0)

lemma World.matte_on (w : World s) (hr : Room) (hs : 0 < sigma)
    (g : LoftMap) {x : Stop} (hx : Valid x) (ht : x.1 ∈ hearth) :
    matte g (cover s x) = ticketVal g x := by
  have e : stairs (cover s x) = slim x := by
    change ((sigma)⁻¹ * slow x.1,x.2.1,dir (space (roof s x.1 x.2).ζ)) = _
    rw [hr.slow_eq ht,inv_mul_cancel_left₀ hs.ne',roof_μ]
    rfl
  have m : Lit s (cover s x).ζ := w.roof_lit _ hx
  simp [matte,m.mask (hx.cover s),e,ticketVal]

end

section
variable [Moment] [Horizon]

lemma hearth_deriv (hr : Room) {t : ℝ} (ht : t ∈ hearth)
    {f g : ℝ → E} {d e : E} (hf : HasDerivAt f d t) (hg : HasDerivAt g e t)
    (h : ∀ u ∈ hearth, f u = g u) : d = e := by
  have hu : UniqueDiffOn ℝ hearth := uniqueDiffOn_Icc (by rarith [L_pos,hr.1])
  exact (hu _ ht).eq_deriv hearth hf.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr h (h _ ht))

lemma World.metric [Tempo] [StagePt] [FlowTheory] [DispersionAPI]
    {s : Sense} (w : World s) (hr : Room) (hs : 0 < sigma)
    {g : LoftMap} {R : Rate} {r : ℝ} (l : Level R) (a : Regular (matte g))
    {x : Stop} (hx : Valid x) (ht : x.1 ∈ hearth)
    (h : RayInequality s r R g (slim x)) (v : V 3) :
    Q (residual r (R x) (matte g (cover s x)) (H s (matte g) (cover s x))) v ≤ 0 := by
  obtain ⟨D,d,n⟩ := h
  have p := w.path (fun _ _ => rfl) a hx
  rw [← sub_self x.1] at d
  have e := hearth_deriv hr ht p (d.comp_sub_const x.1 x.1) (by
    intro u hu
    have vu := go_valid w.good s u hx
    change _ = ticketVal g (go s (x.1+(u-x.1)) (slim x))
    rw [w.matte_on hr hs _ vu hu,add_sub_cancel,slim,
      go_resize w.good s _ hx (inv_pos.mpr hx.pos)]
    exact (ticket_level g _ vu _ (inv_pos.mpr hx.pos)).symm)
  rw [e,w.matte_on hr hs _ hx ht,← l.slim hx,← (ticket_level g).slim hx]
  exact n v

end

section
variable [Scene] [Pace] [Span] [Stage]

structure FrameMetric (s : Sense) (r : Hy ℝ) (R : Hy Rate) (radial : Bool)
    (B : Hy (Panel Square)) : Prop where
  ink : Ink faint 1 0 B
  clear : Ev (Clear B)
  strong (x : Hy Spot) : Strong faint (B x)
  decay : Ev (∀ x : Stop, Scope s radial x → ∀ v,
    Q (residual r (R x) (B (cover s x)) (H s B (cover s x))) v ≤ 0)

lemma Clean.framed [FlowTheory] [DispersionAPI] [Studio] [Timing] [Sparse] [GoodSpan]
    {s : Sense} {r : Hy ℝ} {R : Hy Rate} {radial : Bool} {g : Hy LoftMap}
    (f : Clean faint s r R (Lane s WGeo.Yard.span radial) g)
    (m : Motor R) : FrameMetric s r R radial (matte g) where
  ink := f.ink
  clear := .of_forall (fun _ _ => rfl)
  strong := f.matte_strong
  decay := by
    filter_upwards [world s,Timing.room,speed_heavy.pos,m.line,f.ink.reg,f.law,active_in]
      with _ w hr hs l a h active
    rintro x ⟨hx,ht,hb⟩
    refine w.metric hr hs l.level a hx ht (h _ hx.slim_heft ⟨active _ ht,fun hw => ?_⟩)
    rw [slim,cover_resize s _ (inv_pos.mpr hx.pos),badge_dil,hb hw,smul_zero]

lemma Crisp.framed [FlowTheory] [Cabin] [DispersionAPI] [Studio] [Timing] [Sparse] [GoodSpan]
    {s : Sense} {κ r : Hy ℝ} {R G D : Hy Rate} {radial : Bool}
    (f : Crisp faint s κ R (Lane s WGeo.Yard.span radial) G D)
    (gap : Heavy faint (r-κ)) (size : r ≲[faint] 1) (m : Motor R) :
    ∃ B : Hy (Panel Square), FrameMetric s r R radial B := by
  obtain ⟨g,h⟩ := f.clean gap size m
  exact ⟨_,h.framed m⟩

end
end

/-! ## Scalar speed weights -/

/-- Patched ratio of squares; true ratio near cone. -/
def trim (x : Spot) : ℝ := 1-mask x + mask x * ratio x

lemma trim_lower (x : Spot) : 1/20 ≤ trim x := by
  unfold trim
  rcases lt_or_ge (ratio x) (1/20) with h|h
  · rw [mask_off h]; norm_num
  obtain ⟨l,u⟩ := mask_bounds x
  rarith [l*h,u]

lemma ink_trim [HPeriod] : Ink b 1 0 trim :=
  ((Ink.fixed 1).sub ink_mask).add (ink_mask.mul ink_ratio)

lemma Q_head (M : Square) : Q M (Pi.single 0 1) = M 0 0 := by
  simp [Q]

lemma Strong.head {M : Hy Square} (h : Strong b M) : Heavy b (M 0 0) := by
  have a : (Pi.single 0 1 : V 3) ≠ 0 := by simp
  simpa only [Q_head] using h.bound (v := Pi.single 0 1) (by ugrow [norm_pos_iff.mpr a])

lemma Heavy.sqrt (h : Heavy b A) : Heavy b (Real.sqrt A) :=
  ⟨h.pos.mono fun h => Real.sqrt_pos.mpr h,by ugrow [h.pos,h.low]⟩

def liftScalar (B : Panel Square) (x : Spot) : ℝ :=
  rad x.ζ * Real.sqrt (trim x * B x 0 0)

lemma World.scalar_on [StagePt] [Period] {s : Sense} (w : World s)
    (B : Panel Square) {x : Stop} (hx : Valid x) :
    liftScalar B (cover s x) = heft x * Real.sqrt (B (cover s x) 0 0) := by
  have e : space (cover s x).ζ = x.2.2 := roof_μ ..
  have h : Lit s (cover s x).ζ := w.roof_lit _ hx
  have a := rad_pos_iff.mpr (hx.cover s)
  rw [liftScalar,trim,h.mask (hx.cover s),sub_self,one_mul,zero_add,ratio_eq,e,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg (rad_nonneg _) a.le),
    ← mul_assoc,mul_div_cancel₀ _ a.ne']
  rfl

lemma HasDerivAt_head {B : ℝ → Square} {d : Square} {t : ℝ} (h : HasDerivAt B d t) :
    HasDerivAt (fun u => B u 0 0) (d 0 0) t :=
  let p : (Fin 3 → V 3) →L[ℝ] V 3 := .proj 0
  let q : V 3 →L[ℝ] ℝ := .proj 0
  let e : Square →L[ℝ] ℝ := q.comp p
  e.hasFDerivAt.comp_hasDerivAt t h

lemma World.scalar_decay [StagePt] [Period] [DispersionAPI] [FlowTheory] {s : Sense}
    (w : World s) {B : Panel Square} (b : Regular B) (f : Regular (liftScalar B))
    (c : Clear B) {x : Stop} (hx : Valid x) {r : ℝ}
    (hp : 0 < B (cover s x) 0 0)
    (h : ∀ v, Q (residual r (zoom s x) (B (cover s x)) (H s B (cover s x))) v ≤ 0) :
    H s (liftScalar B) (cover s x) ≤ r * liftScalar B (cover s x) := by
  have l : Clear (liftScalar B) := by intro x u; unfold liftScalar; rw [c]; rfl
  have d := w.path l f hx
  have e := (heft_deriv w.good s hx x.1).mul
    ((HasDerivAt_head (w.path c b hx)).sqrt (by rw [go_self w.good s hx]; exact hp.ne'))
  simp only [go_self w.good s hx] at e
  rw [d.unique (e.congr_of_eventuallyEq (.of_forall fun t =>
      w.scalar_on B (go_valid w.good s t hx))),w.scalar_on B hx]
  specialize h (Pi.single 0 1)
  rw [Q_head,residual,zoom] at h
  simp at h
  rw [← Real.sq_sqrt hp.le] at h
  rw [← mul_div_assoc,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  rarith [hx.pos * h]

section
variable [Request] [Design] [Scene] [Pace] [Span] [Stage]

structure Speed (s : Sense) (r : Hy ℝ) (radial : Bool) (f : Hy (Panel ℝ)) : Prop where
  ink : Ink faint 1 1 f
  clear : Ev (Clear f)
  heavy {x : Hy Spot} : Fat x.ζ → Heavy faint (f x)
  decay : Ev (∀ x : Stop, Scope s radial x → H s f (cover s x) ≤ r * f (cover s x))

omit [Pace] in
lemma FrameMetric.speed [Studio] [DispersionAPI] [FlowTheory] {s : Sense} {r : Hy ℝ}
    {radial : Bool} {B : Hy (Panel Square)} (h : FrameMetric s r (zoom s) radial B) :
    Speed s r radial (liftScalar B) := by
  have hv (x : Hy Spot) : Heavy faint (trim x * B x 0 0) :=
    ((Heavy.const (by norm_num)).mono (.of_forall (trim_lower _))).mul (h.strong x).head
  have hf : Ink faint 1 1 (liftScalar B) :=
    Ink.radius.mul ((ink_trim.mul (h.ink.entry 0 0)).sqrt (m := 0)
      (fun x _ => ⟨(hv x).low,(hv x).pos⟩))
  refine ⟨hf, h.clear.mono (by intro _ c x u; unfold liftScalar; rw [c]; rfl),
    fun hx => Heavy.mul ⟨hx.pos,by ugrow [hx.rad]⟩ (hv _).sqrt,
    ev_forall.mpr fun x => ?_⟩
  filter_upwards [world s,h.ink.reg,hf.reg,h.clear,(h.strong (cover s x)).head.pos,h.decay]
    with _ w b f c p d a
  exact w.scalar_decay b f c a.1 p (d x a)

variable [Studio] [Cabin] [DispersionAPI] [FlowTheory] [Timing] [Sparse] [GoodSpan]

namespace Ticket
variable {L : Hy ℝ} (t : Ticket faint WGeo.Yard.span L)
include t

lemma angular {s : Sense} {F : Hy (Panel Square)}
    (hf : Ink .base 1 0 F) (e : Ev (Leads s F)) :
    ∃ B : Hy (Panel Square), FrameMetric s hushed (covered s F) true B := by
  obtain ⟨_,_,h⟩ := t.boost hf e
  exact h.framed hush_gap (by unfold hushed; ugrow [t.speed]) (hf.motor s)

lemma global (s : Sense) : ∃ f : Hy (Panel ℝ), Speed s hushed false f := by
  obtain ⟨_,_,h⟩ := t.global_zoom s
  obtain ⟨_,b⟩ := h.framed hush_gap (by unfold hushed; ugrow [t.speed]) (zoom_motor s)
  exact ⟨_,b.speed⟩

lemma radial (s : Sense) : ∃ f : Hy (Panel ℝ), Speed s fast true f := by
  obtain ⟨_,_,h⟩ := t.radial_zoom s
  obtain ⟨_,b⟩ := h.framed fast_gap (by unfold fast; ugrow [t.speed]) (zoom_motor s)
  exact ⟨_,b.speed⟩

end Ticket
end

/-! ## Symmetrization of the global weight -/

def Spot.glass (x : Spot) : Spot :=
  ⟨x.side, ESU.mirror x.p, ESU.mirrorRot x.p *ᵥ x.ζ⟩

lemma Spot.double_glass (x : Spot) : x.glass.glass = x := by
  simp only [glass,ESU.mirror_mirror,ESU.mirrorRot_mirror,mulVec_mulVec,
    ESU.mirrorRot_transpose_mul,one_mulVec]

lemma Spot.glass_rad (x : Spot) : rad x.glass.ζ = rad x.ζ := by
  change rad (ESU.mirrorRot x.p *ᵥ x.ζ) = _
  unfold rad
  nth_rw 1 [← vecMul_transpose]
  rw [← dotProduct_mulVec,mulVec_mulVec,
    ESU.mirrorRot_transpose_mul,one_mulVec]

lemma Spot.glass_valid {x : Spot} (hx : x.valid) : x.glass.valid := by
  apply rad_pos_iff.mp; rw [glass_rad]; exact rad_pos_iff.mpr hx

lemma glass_fat {x : Hy Spot} (hx : Fat x.ζ) : Fat x.glass.ζ := by
  have : Ev (rad x.glass.ζ = rad x.ζ) := .of_forall (Spot.glass_rad _)
  unfold Fat; ugrow [hx.rad,this,rad_size x.glass.ζ]

lemma Ink.glass [Request] [Design] [Scene] {f : Hy (Panel E)} {m : ℤ}
    (hf : Ink b A m f) (hc : Ev (Clear f)) :
    Ink b A m (fun x => f x.glass) where
  law := by
    filter_upwards [hf.law,hc] with _ l c
    intro x y r hx h
    cases h with
    | dil r hr =>
      rw [← l.dil (Spot.glass_valid hx) hr]; simp [Spot.glass,Spot.dil,mulVec_smul]
    | shift => exact l (Spot.glass_valid hx) .shift
    | seam u _ =>
      rw [_root_.one_zpow,one_smul]
      exact c x.glass u
  jet x hx := by
    have y : SmoothTwo ESU.mirrorRot := ⟨ESU.cm_mirrorRot,fun _ => rfl⟩
    have q : SmoothTwo (fun p : ESU => (ESU.mirror p).2.1) :=
      ⟨(ESU.cm_incl.comp ESU.cd_mirror).snd,fun _ => rfl⟩
    let u : Hy (Deck → Deck) := look x.side (fun p => place p.glass)
    have d : AllJetAt b 1 (fun z => u z - u (place x)) (place x) := by
      have a := q.ink (b := b) |>.jet x hx
      have c := (y.ink (b := b) |>.mulVec .covector).jet x hx
      exact (((Division.jet_center _).fst.fst).prodMk (a.sub (.const a.val))).prodMk
        (c.sub (.const c.val))
    have z : AllJetAt b A (look x.side f) (u (place x)) := by
      simp only [u,look_place]
      exact hf.jet x.glass (hx.mono fun h => (Spot.glass_rad _).trans h)
    exact (z.comp_centered d).congr (.of_forall (Eventually.of_forall fun z =>
      (look_place (readSpot x.side z).glass f).symm))

def EvenStage [StagePt] : Prop :=
  ∀ p, (ESU.mirrorRot p)ᵀ * bothMetric (ESU.mirror p) * ESU.mirrorRot p = bothMetric p

lemma even_stage [Request] [Design] [Scene] [Stage] [StageCost] [Studio] :
    Ev EvenStage := by
  filter_upwards [StageCost.metric_map,Studio.loom] with _ h w
  intro p
  have e : splitMetric (!(present p)) (ESU.mirror p) = bothMetric (ESU.mirror p) := by
    rw [← metric_present]
    rcases lt_trichotomy (ESU.z p) 0 with a|a|a
    · simp [present,ESU.z_mirror,not_le.mpr a,a.le]
    · simp [present,ESU.z_mirror,a,w.wall _ (show ESU.z (ESU.mirror p) = 0 by
        rw [ESU.z_mirror,a,neg_zero])]
    · simp [present,ESU.z_mirror,a.le,not_le.mpr a]
  have z : bothMetric (ESU.mirror p) =
      ESU.mirrorRot p * bothMetric p * (ESU.mirrorRot p)ᵀ := by
    rw [← e,← metric_present p]
    exact h .wall (present p) p
  rw [z,← mul_assoc,← mul_assoc,ESU.mirrorRot_transpose_mul,one_mul,mul_assoc,
    ESU.mirrorRot_transpose_mul,mul_one]

def twinStop (x : Stop) : Stop := (x.1,mirror x.2)

namespace EvenStage
variable [StagePt] [GaugeTheory] (e : EvenStage) (g : Good bothMetric)
  (s : Sense) {x : Stop} (hx : Valid x)
include e g hx

lemma cover_twin :
    Valid (twinStop x) ∧
    (cover s x).glass = (cover s (twinStop x)).along (cover s x).side := by
  let p : ESU := (x.1,x.2.1)
  have c : WGeo.Ray.Change (bothMetric p) (bothMetric (ESU.mirror p)) (ESU.mirrorRot p) 1 :=
    ⟨g.reg _,g.reg _,zero_lt_one,by rw [one_smul,e]⟩
  have a : (mirror x.2).2 = cot (bothMetric p) (ESU.mirrorRot p) s x.2.2 :=
    congrArg Prod.snd (mirrorSym.action_cot (bothMetric p) s x.1 x.2)
  constructor
  · change (mirror x.2).2 ≠ 0
    rw [a]
    exact c.cot_ne s hx
  · refine congrArg (Spot.mk _ _) ?_
    change ESU.mirrorRot p *ᵥ rootCov (bothMetric p) s x.2.2 =
      rootCov (bothMetric (ESU.mirror p)) s (mirror x.2).2
    rw [a,c.cov hx,mirrorSym.cotCov_eq]
    rw [mirrorSym.rate_eq (g.reg _) _ _ hx,← sq,val_sq]
    positivity

lemma go_twin [FlowTheory] (u : ℝ) : go s u (twinStop x) = twinStop (go s u x) :=
  Prod.ext rfl (g.flow_mirror g e _ _ _ hx)

end EvenStage

def doubleSpeed (f : Panel ℝ) (x : Spot) : ℝ := f x + f x.glass

lemma Clear.doubleSpeed {f : Panel ℝ} (c : Clear f) : Clear (doubleSpeed f) :=
  fun x u => congrArg₂ (· + ·) (c x u) (c x.glass u)

lemma Speed.double [Request] [Design] [Scene] [Span] [Stage] [Studio] [StageCost]
    [DispersionAPI] [FlowTheory] [GaugeTheory]
    {s : Sense} {r : Hy ℝ} {f : Hy (Panel ℝ)}
    (h : Speed s r false f) : Speed s r false (doubleSpeed f) := by
  have i := h.ink.add (h.ink.glass h.clear)
  refine ⟨i,h.clear.mono fun c => c.doubleSpeed,fun hx =>
    (h.heavy hx).mono ((h.heavy (glass_fat hx)).pos.mono fun p =>
      le_add_of_nonneg_right p.le),?_⟩
  filter_upwards [world s,even_stage,h.clear,h.ink.reg,i.reg,h.decay] with _ w e c a b d
  intro x hx
  have q : Scope s false (twinStop x) :=
    ⟨(e.cover_twin w.good s hx.1).1,hx.2.1,by simp⟩
  have v := w.path c.doubleSpeed b hx.1
  have k := (w.path c a hx.1).add (w.path (x := twinStop x) c a q.1)
  rw [v.unique (k.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [Pi.add_apply]
    rw [e.go_twin w.good s hx.1,doubleSpeed,
      (e.cover_twin w.good s (go_valid w.good s t hx.1)).2,c])),
    doubleSpeed,(e.cover_twin w.good s hx.1).2,c,mul_add]
  exact add_le_add (d x hx) (d _ q)

lemma Spot.present {x : Spot} (h : x.lives) : present x.p = x.side := by
  rcases x with ⟨_|_,p,ζ⟩
  · simp [Rays.present,(show ESU.z p < 0 from h).not_ge]
  · simp [Rays.present,(show 0 ≤ ESU.z p from h)]

def stop (x : Spot) : Stop := (x.p.1,x.p.2,space x.ζ)

lemma World.shell [StagePt] [Period] {s : Sense} (w : World s) {x : Spot}
    (hx : x.valid) (hl : x.lives) (hs : paint s x = 0) :
    Valid (stop x) ∧ cover s (stop x) = x := by
  rw [paint,splitMetric_eq hl] at hs
  have h := ((w.dispersion_both _).zero ..).mp hs
  constructor
  · intro e
    change space x.ζ = 0 at e
    rw [e,rootCov,hroot_zero,mul_zero,neg_zero,vecT_zero_zero] at h
    exact hx h
  · change (⟨present x.p,x.p,rootCov (bothMetric x.p) s (space x.ζ)⟩ : Spot) = x
    rw [Spot.present hl,← h]

section
variable [Request] [Design] [Moment]

def Spot.fold (x : Spot) : Spot := { x with p := (foldTime x.p.1,x.p.2) }

lemma Law.fold {m : ℤ} {f : Panel E} (l : Law m f) {x : Spot} (hx : x.valid) :
    f x.fold = f x := by
  let g := fun t => f { x with p := (t,x.p.2) }
  have p : Function.Periodic g Yperiod := fun t => l.shift
    (x := { x with p := (t,x.p.2) }) hx
  change g (foldTime x.p.1) = g x.p.1
  unfold foldTime toIcoMod
  rw [sub_eq_add_neg,← neg_smul,p.zsmul]

end

lemma Clear.spread {α : Type} {f : Panel α} (h : Clear f) (s u : Bool) :
    spread f s = spread f u := by
  funext p ζ
  exact h ⟨u,p,ζ⟩ s

lemma World.drift [StagePt] [Period] {s : Sense} (w : World s) {x : Spot}
    (hx : x.valid) {f : Panel E} (h : C1 f x) (c : Clear f) (u : Bool) :
    drift s x.side (spread f u) x.p x.ζ = H s f x := by
  rw [c.spread u x.side]
  exact congrArg ((-s.val) • ·) (poisson_eq (w.regular x hx) h)

section
variable [Request] [Design] [Scene] [Span] [Stage]
  {s : Sense} {r : Hy ℝ} {radial : Bool} {f : Hy (Panel ℝ)}

lemma Speed.lower (h : Speed s r radial f) :
    ∃ a : Hy ℝ, Heavy faint a ∧ Ev (∀ x : Spot, x.valid → a * ‖x.ζ‖ ≤ f x) := by
  obtain ⟨a,p,z,l⟩ := finite_threshold (b := faint)
    (fun a => ∀ x : Spot, x.unit → a ≤ f x) (by
      intro b _ d
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      have k := h.heavy (fat_unit hx)
      ugrow [k.pos,k.low,d])
  refine ⟨a,⟨p,z.2⟩,?_⟩
  filter_upwards [p,l,h.ink.law] with _ p l hf
  intro x hx
  rw [← hf.view hx,zpow_one,smul_eq_mul,mul_comm a]
  exact mul_le_mul (norm_le_rad _) (l _ p le_rfl _ (Spot.view_unit hx)) p.le (rad_nonneg _)

lemma Speed.pos (h : Speed s r radial f) : Ev (∀ x : Spot, x.valid → 0 < f x) := by
  obtain ⟨a,p,e⟩ := h.lower
  filter_upwards [p.pos,e] with _ p e x hx
  exact (mul_pos p (norm_pos_iff.mpr hx)).trans_le (e _ hx)

lemma Speed.h_ink [Studio] [DispersionAPI] (h : Speed s r radial f) :
    Ink faint 1 1 (H s f) :=
  h.ink.trans s h.clear

lemma Speed.fold_decay [Studio] [DispersionAPI] (h : Speed s r false f) :
    Ev (∀ x : Spot, x.valid → x.lives → foldTime x.p.1 ∈ hearth → paint s x = 0 →
      drift s x.side (spread f true) x.p x.ζ ≤ r * f x) := by
  filter_upwards [world s,h.decay,h.h_ink.law,h.ink.law,h.ink.reg,h.clear]
    with _ w d law l reg c x hx hl ht hs
  have a : paint s x.fold = 0 := by rw [(w.law s).fold hx,hs]
  obtain ⟨n,e⟩ := w.shell (x := x.fold) hx hl a
  rw [w.drift hx (reg _ hx) c,← law.fold hx,← l.fold hx,← e]
  exact d _ ⟨n,ht,by simp⟩

end

open WGeo

theorem makeGlobal [Request] [Design] [Scene] [Stage] [Pace] [StageCost] [SymbolAlg]
    [DispersionAPI] [FlowTheory] [GaugeTheory] [Studio] [Cabin] [Timing] [Sparse]
    [Yard] [YardOptics] [Soft.Geo.Match] :
    Global where
  bound ht s := by
    let : GoodSpan := ⟨ht⟩
    obtain ⟨_,t⟩ := tickets
    obtain ⟨f,hf⟩ := t.global s
    have g := hf.double
    obtain ⟨r,p,l⟩ := g.lower
    refine ⟨spread (doubleSpeed f) true,r,?_,?_,p.low,p.pos,?_⟩
    · simpa using g.ink.symbol true
    · simpa using g.ink.homog true
    filter_upwards [l,g.fold_decay,g.clear] with _ l d c a ζ hn
    let x : Spot := ⟨true,a,ζ⟩
    refine ⟨l x hn,?_,fun side hl ht hs => ?_⟩
    · change doubleSpeed f x.glass = doubleSpeed f x
      rw [doubleSpeed,x.double_glass,add_comm,doubleSpeed]
    · specialize d (x.along side) hn hl ht hs
      rw [c] at d
      exact d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeGlobal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
