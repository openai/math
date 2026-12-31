module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral tools for passage

This file supplies integral estimates in two directions:
* all-order control of averaging by a moving kernel from L¹-slice data;
* pointwise bounds from weak bounds via all-order control.

Both are applied after the geometric changes of variables in `Shutter`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Auction

section

open Bill Ax Cal Ultra _root_.Filter Topology MeasureTheory ZoomCalc
open scoped _root_.ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ}
variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem volume_sp (n : ℕ) :
    MeasurePreserving (txCLE n).symm volume (volume.prod volume) := by
  have e : ⇑(txCLE n).symm =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
    funext x
    refine Prod.ext rfl (funext fun i => ?_)
    change x i.succ = x (Fin.succAbove 0 i)
    simp
  rw [e]
  exact volume_preserving_piFinSuccAbove _ _

def rect (I : Set ℝ) (s : Set (V n)) : Set (V (n+1)) :=
  {x | x 0 ∈ I ∧ sp x ∈ s}

theorem integral_rect {I : Set ℝ} {s : Set (V n)} {f : V (n+1) → E}
    (hf : IntegrableOn f (rect I s)) :
    IntegrableOn (fun t => ∫ y in s, f (tx t y)) I ∧
    ∫ x in rect I s, f x = ∫ t in I, ∫ y in s, f (tx t y) := by
  let g := f ∘ txCLE n
  have e : f = g ∘ (txCLE n).symm := by ext; simp [g]
  have m := (txCLE n).symm.toHomeomorph.measurableEmbedding
  rw [e] at hf
  have i := ((volume_sp n).integrableOn_comp_preimage m (s := I ×ˢ s)).mp hf
  constructor
  · rw [IntegrableOn, ← Measure.prod_restrict] at i
    exact i.integral_prod_left
  conv_lhs => rw [e]
  exact ((volume_sp n).setIntegral_preimage_emb m g (I ×ˢ s)).trans (setIntegral_prod g i)

theorem lo_nat (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ## Cube estimate -/

section

variable [CompleteSpace E] {f : X → E} (hf : ContDiff ℝ ∞ f)
include hf

theorem integrate_line {g : ℝ → X} (hg : ContDiff ℝ ∞ g) (hb : Isometry g)
    (hz : f =ᶠ[𝓝 (g (-2))] 0) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-2) 2) :
    jnorm k f (g t) ≤ ∫ s in Set.Icc (-2) 2, jnorm (k+1) f (g s) := by
  refine jnorm_le_iff.mpr fun j hj => ?_
  have hp : ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) := hf.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
  have hd := (hp.comp hg).continuous_deriv (by simp)
  have hc := (hf.of_le (lo_nat (k+1))).continuous_jnorm.comp hg.continuous
  have he : ∫ s in (-2)..t, deriv (iteratedFDeriv ℝ j f ∘ g) s =
      iteratedFDeriv ℝ j f (g t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((hp.comp hg).differentiable (by simp) x).hasDerivAt)
      (hd.intervalIntegrable _ _)]
    simp [(hz.iteratedFDeriv ℝ j).eq_of_nhds]
  rw [← he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall fun _ => jnorm_nonneg ..) (hc.intervalIntegrable _ _))
  refine intervalIntegral.integral_mono_on ht.1 (hd.norm.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun s _ => ?_
  rw [fderiv_comp_deriv _ (hp.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  refine (ContinuousLinearMap.le_opNorm ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_deriv_le_of_lipschitz hb.lipschitzWith)).trans ?_)
  rw [norm_fderiv_iteratedFDeriv]
  exact iteratedFDeriv_le_jnorm (by omega)

theorem integrate_cube {g : V n → X} (hg : ContDiff ℝ ∞ g) (hb : Isometry g)
    (hz : ∀ x, ‖x‖ = 2 → f =ᶠ[𝓝 (g x)] 0) (k : ℕ) {x : V n}
    (hx : x ∈ Metric.closedBall (0 : V n) 2) :
    jnorm k f (g x) ≤ ∫ v in Metric.closedBall (0 : V n) 2, jnorm (k+n) f (g v) := by
  induction n generalizing k with
  | zero =>
    have : Metric.closedBall (0 : V 0) 2 = Set.univ :=
      Set.eq_univ_of_forall (fun v => Subsingleton.elim x v ▸ hx)
    rw [this,setIntegral_univ,
      show (fun v => jnorm (k+0) f (g v)) = fun _ => jnorm k f (g x) from
        funext fun v => by rw [Subsingleton.elim v x,Nat.add_zero], integral_const]
    simp [V, Measure.real, volume_pi]
  | succ n ih =>
    let I := Set.Icc (-2 : ℝ) 2
    have rr : Metric.closedBall (0 : V (n+1)) 2 = rect I (Metric.closedBall 0 2) := by
      ext v
      conv_lhs => rw [← tx_sp v]
      simp [-tx_sp, norm_tx, rect, I, abs_le, and_assoc]
    have hc := (hf.of_le (lo_nat (k+1+n))).continuous_jnorm.comp hg.continuous
    have hi := hc.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall 0 2)
    rw [rr] at hi hx ⊢
    rw [show k+(n+1) = k+1+n by omega]
    obtain ⟨h1,h2⟩ := integral_rect hi
    have ix : ‖sp x‖ ≤ 2 := by simpa using hx.2
    have r : ContDiff ℝ ∞ (fun t => g (tx t (sp x))) := hg.comp (contDiff_id.tx contDiff_const)
    have ir : Isometry (fun t => g (tx t (sp x))) := hb.comp (isometry_iff_dist_eq.mpr
      fun _ _ => by simp [dist_eq_norm_sub, ← tx_sub, norm_tx])
    have iz : f =ᶠ[𝓝 (g (tx (-2) (sp x)))] 0 := hz _ (by simp [norm_tx,ix])
    have hl := integrate_line hf r ir iz k hx.1
    rw [tx_sp] at hl
    refine hl.trans (le_trans ?_ h2.ge)
    have cj := (hf.of_le (lo_nat (k+1))).continuous_jnorm.comp r.continuous
    refine setIntegral_mono_on (cj.continuousOn.integrableOn_compact isCompact_Icc)
      h1 measurableSet_Icc (fun t ht => ?_)
    exact ih (g := g ∘ tx t) (hg.comp (contDiff_const.tx contDiff_id))
      (hb.comp (isometry_iff_dist_eq.mpr fun _ _ => by
        simp [dist_eq_norm_sub, ← tx_sub, norm_tx]))
      (fun _ he => hz _ (by rw [norm_tx, he, Real.norm_eq_abs, max_eq_right (abs_le.mpr ht)]))
      (k+1) hx.2

end

/-! ## Compact integration -/

theorem continuousAt_fee {f : X → Y → E} {p : X × Y}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) p) (n : ℕ) :
    ContinuousAt (fun t => jnorm n (fun x => f x t.2) t.1) p := by
  induction n generalizing E with
  | zero => simp only [jnorm_zero]; exact hf.continuousAt.norm
  | succ n ih =>
    simp only [jnorm_succ']
    refine hf.continuousAt.norm.max (ih (f := fun x y => fderiv ℝ (fun z => f z y) x) ?_)
    exact ContDiffAt.fderiv (f := fun t : X × Y => fun z => f z t.2)
      (hf.comp (p,p.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst
      (WithTop.coe_le_coe.mpr le_top)

structure Pocket (f : X → X4 → E) (x : X) (s : Set X4) : Prop where
  compact : IsCompact s
  smooth : ∀ y ∈ s, SmoothNear (Function.uncurry f) (x,y)

namespace Pocket

variable {f : X → X4 → E} {x : X} {s : Set X4} (p : Pocket f x s)
include p

theorem integrable : IntegrableOn (f x) s :=
  ContinuousOn.integrableOn_compact p.compact fun y hy =>
    ((p.smooth y hy).contDiffAt.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem fee (n : ℕ) :
    IntegrableOn (fun y => jnorm n (fun v => f v y) x) s :=
  ContinuousOn.integrableOn_compact p.compact fun y hy =>
    ((continuousAt_fee (p.smooth y hy).contDiffAt n).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem nhds : ∀ᶠ v in 𝓝 x, Pocket f v s :=
  (p.compact.eventually_forall_of_forall_eventually
    (P := fun v y => SmoothNear (Function.uncurry f) (v,y))
    (fun y hy => (p.smooth y hy).eventually)).mono fun _ h => ⟨p.compact,h⟩

theorem integral : SmoothNear (fun v => ∫ y in s, f v y) x :=
  p.nhds.mono fun _ g => contDiffAt_setIntegral_compact g.compact
    (fun y hy => (g.smooth y hy).contDiffAt) (by simp)

theorem bound (n : ℕ) :
    jnorm n (fun v => ∫ y in s, f v y) x ≤
      ∫ y in s, jnorm n (fun v => f v y) x := by
  refine jnorm_le_iff.mpr fun i hi => ?_
  rw [iteratedFDeriv_setIntegral_compact p.compact
    (fun y hy => (p.smooth y hy).contDiffAt.of_le (lo_nat i))]
  exact norm_integral_le_of_norm_le (p.fee n) (.of_forall fun _ => iteratedFDeriv_le_jnorm hi)

end Pocket

theorem compact_swap {s t : Set X4} (hs : IsCompact s) (ht : IsCompact t)
    {f : X4 → X4 → E} (hf : ContinuousOn (Function.uncurry f) (s ×ˢ t)) :
    IntegrableOn (fun x => ∫ y in t, f x y) s ∧
    IntegrableOn (fun y => ∫ x in s, f x y) t ∧
    ∫ x in s, ∫ y in t, f x y = ∫ y in t, ∫ x in s, f x y := by
  have h := hf.integrableOn_compact (μ := volume.prod volume) (hs.prod ht)
  rw [IntegrableOn, ← Measure.prod_restrict] at h
  exact ⟨h.integral_prod_left,h.integral_prod_right,integral_integral_swap h⟩

section

variable [Zoom] {A : Hy ℝ} {α : Type} [Nonempty α] [MeasureSpace α]
  {s : Hy (Set α)} {f g : Hy (α → ℝ)}

theorem charge (hs : Ev (MeasurableSet s)) (hi : Ev (IntegrableOn g s))
    (hg : Ev (∀ x ∈ s, 0 ≤ g x))
    (h : ∀ x : Hy α, Ev (x ∈ s) → f x ≲[thin] A * g x) :
    (∫ x in s, f x) ≲[thin] A * (∫ x in s, g x) := by
  obtain ⟨C,hb,hp,he⟩ := thin.uniform (· ∈ s) f (fun x => A * g x) h
  refine ⟨C,hb,hp,?_⟩
  filter_upwards [hs,hi,hg,he] with _ m i n e
  rw [abs_mul, abs_of_nonneg (setIntegral_nonneg m n), ← mul_assoc,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := f) ((show Integrable _ _ from i).const_mul _) ?_
  exact (ae_restrict_mem m).mono fun x hx => by
    simpa [abs_mul,abs_of_nonneg (n x hx),mul_assoc] using e x hx

theorem charge_flat (hs : Ev (volume s ≠ ⊤))
    (h : ∀ x : Hy α, Ev (x ∈ s) → f x ≲[thin] A) :
    (∫ x in s, f x) ≲[thin] A * volume.real s := by
  obtain ⟨C,hb,hp,he⟩ := thin.uniform (· ∈ s) f (fun _ => A) h
  refine ⟨C,hb,hp,?_⟩
  filter_upwards [hs,he] with _ m e
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, ← mul_assoc]
  exact norm_setIntegral_le_of_norm_le_const (f := f) (lt_top_iff_ne_top.mpr m) e

theorem charge_mono (hs : Ev (MeasurableSet s)) (hi : Ev (IntegrableOn g s))
    (hg : Ev (∀ x ∈ s, 0 ≤ g x))
    (hb : (∫ x in s, g x) ≲[thin] A)
    (h : ∀ x : Hy α, Ev (x ∈ s) → f x ≲[thin] g x) :
    (∫ x in s, f x) ≲[thin] A :=
  (charge (A := 1) hs hi hg (by simpa using h)).trans (by simpa)

theorem charge_pupil {f : Hy (X4 → ℝ)}
    (h : ∀ x : Hy X4, Ev (x ∈ pupil) → f x ≲[thin] A) :
    (∫ x in pupil, f x) ≲[thin] A :=
  (charge_flat (.of_forall compact_pupil.measure_lt_top.ne) h).trans (by aprice [])

end

/-! ## Estimate for moving integrals -/

/-- `v` in disc, `θ` in pupil; smooth, vanishes away from smaller pupil. -/
structure Movie (f : X4 → X4 → E) : Prop where
  smooth : ∀ v ∈ disc, ∀ θ, SmoothNear (Function.uncurry f) (v,θ)
  vanish : ∀ θ : X4, 1 < ‖θ‖ → ∀ v, f v θ = 0

namespace Movie

variable {f : X4 → X4 → E} (m : Movie f) {v : X4}
include m

theorem cd (hv : v ∈ disc) : ContDiff ℝ ∞ (f v) :=
  contDiff_iff_contDiffAt.mpr fun θ => (m.smooth v hv θ).contDiffAt.comp θ
    (contDiffAt_const.prodMk contDiffAt_id)

theorem zero {θ : X4} (hθ : 1 < ‖θ‖) (v : X4) : f v =ᶠ[𝓝 θ] 0 :=
  (continuous_norm.continuousAt.eventually (lt_mem_nhds hθ)).mono fun _ he => m.vanish _ he v

theorem sobolev [CompleteSpace E] (hv : v ∈ disc) (k : ℕ) (θ : X4) :
    jnorm k (f v) θ ≤ ∫ w in pupil, jnorm (k+4) (f v) w := by
  by_cases h : θ ∈ pupil
  · exact integrate_cube (m.cd hv) (g := fun w => w) contDiff_id isometry_id
      (fun w e => m.zero (by rw [e]; norm_num) v) k h
  · rw [mem_pupil, not_le] at h
    rw [jnorm_congr (m.zero (show 1 < ‖θ‖ by linarith) v)]
    refine le_trans (jnorm_le_iff.mpr ?_) (integral_nonneg fun _ => jnorm_nonneg ..)
    intro i _
    simp

theorem fee_swap (k : ℕ) :
    IntegrableOn (fun v => ∫ θ in pupil, jnorm k (f v) θ) disc ∧
    ∫ v in disc, ∫ θ in pupil, jnorm k (f v) θ =
      ∫ θ in pupil, ∫ v in disc, jnorm k (f v) θ := by
  have c : ContinuousOn (Function.uncurry fun θ v => jnorm k (f v) θ) (pupil ×ˢ disc) :=
    fun p hp => (continuousAt_fee (f := fun θ v => f v θ)
      ((m.smooth _ hp.2 _).contDiffAt.comp p (contDiffAt_snd.prodMk contDiffAt_fst)) k
      ).continuousWithinAt
  obtain ⟨_,i,e⟩ := compact_swap compact_pupil compact_disc c
  exact ⟨i,e.symm⟩

open Shutter

theorem pocket {b : Shutter.Box} {u : X4} (w : SmoothNear (fun v => (b.W v)⁻¹) u) :
    Pocket (fun y v => f v (b.S y v)) u disc := by
  refine ⟨compact_disc,fun v hv => (m.smooth v hv _).comp (x := (u,v))
    (f := Function.uncurry f)
    (g := fun p : Pair => (p.2,b.S p.1 p.2)) ?_⟩
  filter_upwards [continuousAt_fst.eventually w] with p t
  have hd : ContDiffAt ℝ ∞ (fun p => p.2 - p.1) p := by fun_prop
  exact contDiffAt_snd.prodMk (((contDiff_apply ℝ ℝ 0).contDiffAt.comp p hd).tx
    ((t.comp p contDiffAt_fst).smul ((spCLM _).contDiff.contDiffAt.comp p hd)))

end Movie

open Shutter

theorem movie_lens [Zoom] [CompleteSpace E] {f : Hy (X4 → X4 → E)}
    (hm : Ev (Movie f)) {A : Hy ℝ}
    (cost : ∀ (θ : Hy X4) (k : ℕ), Ev (θ ∈ pupil) →
      (∫ v in disc, jnorm k (f v) θ) ≲[thin] A)
    {b : Hy Shutter.Box} (s : Screen b) {u : Hy X4} (hu : ‖u‖ ≲[thin] 1) :
    Lens ⊤ A (fun x => ∫ v in disc, ((b.W x)⁻¹)^3 • f v (b.S x v)) u := by
  have w := (s.width hu).inv_unit (s.width_low hu)
  simp only [integral_smul, pow_succ _ 2, sq]
  apply ((w.mul₁ w).mul₁ w).smul₁
  have hp := (hm.and w.smooth).mono fun e => e.1.pocket e.2
  refine ⟨hp.mono (fun p => p.integral), fun n _ =>
    ⟨hp.mono (fun p => p.integral.contDiffAt.of_le (lo_nat n)), ?_⟩⟩
  have hb := hp.mono fun p => p.bound n
  have ha : (∫ v in disc, ∫ θ in pupil, jnorm (n+4) (f v) θ) ≲[thin] A :=
    Budget.Bound.trans (.of_ev_eq (hm.mono fun m => (m.fee_swap (n+4)).2))
      (charge_pupil fun θ hθ => cost θ (n+4) hθ)
  have hw : (∫ v in disc, jnorm n (fun x => f v (b.S x v)) u) ≲[thin] A := by
    refine charge_mono (.of_forall compact_disc.measurableSet)
      (hm.mono fun m => (m.fee_swap _).1)
      (.of_forall fun _ _ => integral_nonneg fun _ => jnorm_nonneg ..) ha
      (fun v hv => ?_)
    have hj : JetAt thin n (∫ θ in pupil, jnorm (n+4) (f v) θ) (f v) (b.S u v) := by
      refine ⟨(hm.and hv).mono fun e => ((e.1.cd e.2).of_le (lo_nat n)).contDiffAt, ?_⟩
      have ht := (hm.and hv).mono fun e =>
        And.intro (jnorm_nonneg n (f v) (b.S u v)) (e.1.sobolev e.2 n (b.S u v))
      aprice [ht]
    exact (((s.substitute hu (disc_size hv)).all n).comp_left hj (.const _)).bound
  aprice [hb,hw,show Ev (0 ≤ jnorm n (fun x => ∫ v in disc, f v (b.S x v)) u)
    from .of_forall (jnorm_nonneg ..)]

/-! ## From weak to pointwise -/

theorem exists_kernel :
    ∃ f : X4 → ℝ, ContDiff ℝ ∞ f ∧ (∫ θ, f θ) = 1 ∧
      ∀ θ, 1 < ‖θ‖ → f θ = 0 := by
  let φ : ContDiffBump (0 : X4) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨φ.normed volume, φ.contDiff_normed, φ.integral_normed, fun θ h => ?_⟩
  apply not_not.mp
  change θ ∉ Function.support (φ.normed volume)
  rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right]
  exact not_lt.mpr h.le

def kernel : X4 → ℝ := exists_kernel.choose

theorem kernel_cd : ContDiff ℝ ∞ kernel := exists_kernel.choose_spec.1

theorem kernel_zero {θ : X4} (h : 1 < ‖θ‖) : kernel θ = 0 :=
  exists_kernel.choose_spec.2.2 θ h

theorem kernel_germ {θ : X4} (h : 1 < ‖θ‖) : kernel =ᶠ[𝓝 θ] 0 :=
  (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono fun _ e => kernel_zero e

theorem kernel_off {θ : X4} (h : θ ∉ pupil) : kernel θ = 0 := by
  rw [mem_pupil,not_le] at h
  exact kernel_zero ((show (1:ℝ) < 2 by norm_num).trans h)

theorem kernel_integral : ∫ θ in pupil, kernel θ = 1 :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => kernel_off)).trans
    exists_kernel.choose_spec.2.1

theorem kernel_lens [Zoom] (θ : Hy X4) : Lens ⊤ 1 kernel θ := by
  by_cases h : Ev (θ ∈ pupil)
  · exact .compact compact_pupil (fun _ _ => .of_contDiff kernel_cd) h
  · refine Lens.zero.congr ((ultra.eventually_not.mpr h).mono fun _ e => kernel_germ ?_)
    rw [mem_pupil,not_le] at e
    linarith

def stamp (i j : Fin 4) (r : ℝ) (x v : X4) : M4 :=
  kernel (r⁻¹ • (v-x)) • Matrix.single i j 1

theorem stamp_cd (i j : Fin 4) (r : ℝ) (x : X4) :
    ContDiff ℝ ∞ (stamp i j r x) :=
  (kernel_cd.comp (by fun_prop : ContDiff ℝ ∞ (fun v => r⁻¹ • (v-x)))).smul contDiff_const

section

variable (i j : Fin 4) {r : ℝ} {x : X4}
variable (hr : r ∈ Set.Ioc 0 1) (hx : x ∈ pupil)
include hr hx

theorem stamp_support : Function.support (stamp i j r x) ⊆ disc := by
  intro v hv
  have e : ‖r⁻¹ • (v-x)‖ ≤ 1 :=
    le_of_not_gt fun h => hv (by rw [stamp,kernel_zero h,zero_smul])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.1.le, inv_mul_le_iff₀ hr.1, mul_one] at e
  rw [mem_pupil] at hx
  rw [mem_disc]
  linarith only [norm_le_norm_sub_add v x,hx,e,hr.2]

theorem sample (f : X4 → M4) :
    ∫ v in disc, EE.pair (f v) (stamp i j r x v) =
      r^4 * ∫ θ in pupil, kernel θ * f (x + r • θ) i j := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · let g := fun θ => kernel θ * f (x + r • θ) i j
    have eq (v : X4) : EE.pair (f v) (stamp i j r x v) = g (r⁻¹ • (v-x)) := by
      simp [g, EE.pair, stamp, Matrix.single, smul_inv_smul₀ hr.1.ne', mul_comm]
      simp [ite_and, Finset.sum_ite_irrel]
    simp_rw [eq]
    rw [integral_sub_right_eq_self (fun v => g (r⁻¹ • v)),
      volume.integral_comp_inv_smul_of_nonneg _ hr.1.le]
    simp [X4,g]
  · exact fun _ h => by rw [kernel_off h, zero_mul]
  · intro v h
    have : stamp i j r x v = 0 := not_not.mp fun e => h (stamp_support i j hr hx e)
    simp [this,EE.pair]

end

variable [Zoom]

theorem Rapid.down {f : Hy (X → E)} {r A : Hy ℝ} {x : Hy X} (h : Rapid r A f x)
    (hn : Ev (r ≠ 0)) (hr : r ≲[thin] 1) (k : ℕ) :
    Lens k (A / r^k) f x := by
  have hs := h.smoothNear hn
  refine .of_iter hs (fun i hi => ?_)
  have j := (h.all i).iter (.of_forall le_rfl)
  have e := hs.mono fun s => iter_blow r i s
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.mp hi)
  simp only [pow_add]
  have hl : r^l ≲[thin] 1 := by aprice [hr]
  aprice [hl, hn,j,e]

theorem rapid_stamp (i j : Fin 4) (x u : Hy X4) :
    Rapid (stepR 1) 1 (stamp i j (stepR 1) x) u := by
  let c : Hy X4 := (stepR 1)⁻¹ • (u-x)
  have h : Lens ⊤ 1 (fun v => kernel (c + v)) 0 :=
    Lens.centered ((Lens.shift 0).eq (.of_forall fun _ => by simp)) (kernel_lens _)
  refine (h.smul₁ (.fixed (Matrix.single i j 1))).eq (.of_forall fun v => ?_)
  have e : (stepR 1)⁻¹ • (u + stepR 1 • v - x) = c + v := by
    rw [add_sub_right_comm, smul_add, inv_smul_smul₀ (stepR_pos _).ne']
  simp [blow, stamp, e]

/-- All jets near the origin at a single price. -/
def Span (p : ℝ) (f : Hy (X → E)) :=
  ∀ x : Hy X, ‖x‖ ≺[thin] 1 → Lens ⊤ (stepR p) f x

namespace Span

variable {p q : ℝ}

theorem mono {f : Hy (X → E)} (h : Span p f) (hq : q ≤ p) :
    Span q f := fun x hx => (h x hx).mono (by eprice [hq])

omit [NormedSpace ℝ X] in
theorem tiny {x v : Hy X} (hx : ‖x‖ ≺[thin] 1) (h : ‖v-x‖ ≺[thin] 1) :
    ‖v‖ ≺[thin] 1 := by
  have e : Ev (‖v‖ ≤ ‖v-x‖ + ‖x‖) := .of_forall (norm_le_norm_sub_add ..)
  aprice [hx,h,e]

theorem restore {f : Hy (X → E)} (h : Span p f)
    (hv : ∀ x : Hy X, ‖x‖ ≺[thin] 1 → ‖f x‖ ≲[thin] stepR q) :
    Span q f := fun _ hx =>
  .restore (fun y hy => h y (tiny hx hy)) (fun y hy => hv y (tiny hx hy))

private theorem size : Ev (stepR 1 ∈ Set.Ioc 0 1) :=
  (.of_forall (stepR_pos 1) : Ev (0 < stepR 1)).and (by eprice [])

theorem trial (i j : Fin 4) {x : Hy X4} (hx : Ev (x ∈ pupil)) :
    Trial (stamp i j (stepR 1) x) (stepR (-1)) where
  smooth := .of_forall (stamp_cd ..)
  support := (size.and hx).mono fun e => stamp_support i j e.1 e.2
  cost u _ := ((rapid_stamp i j x u).down (.of_forall (stepR_pos _).ne')
    (by eprice []) 1).mono (by eprice [])

section

variable {f : Hy (X → E)} {x : Hy X} (h : Span p f) (hx : ‖x‖ ≺[thin] 1)
variable {v : Hy X} (hv : ‖v‖ ≲[thin] 1)
include hx hv

theorem segment {y : Hy X} (hy : Ev (y ∈ _root_.segment ℝ x (x + stepR 1 • v))) :
    ‖y‖ ≺[thin] 1 := by
  refine tiny hx ?_
  have e : Ev (‖y-x‖ ≤ ‖stepR 1 • v‖) := by
    filter_upwards [hy] with _ t
    have := (convex_closedBall x ‖stepR 1 • v‖).segment_subset
      (by simp) (by simp [dist_eq_norm]) t
    simpa [dist_eq_norm] using this
  simp only [norm_smul] at e
  eprice [e,hv]

include h

theorem endJet : Lens ⊤ (stepR p) f (x + stepR 1 • v) :=
  h _ (segment hx hv (.of_forall (right_mem_segment ..)))

theorem wobble :
    ‖f (x + stepR 1 • v) - f x‖ ≲[thin] stepR (p+1) := by
  have hi := Lens.change (k := ⊤)
    (fun y hy => (h y (segment hx hv hy)).low le_top)
  exact hi.val.trans (by simp only [norm_smul]; eprice [hv])

end

theorem sample_error {f : Hy (X4 → ℝ)} (h : Span p f) {x : Hy X4} (hx : ‖x‖ ≺[thin] 1) :
    (∫ θ in pupil, kernel θ * f (x + stepR 1 • θ)) - f x ≲[thin] stepR (p+1) := by
  have c : Ev (∀ θ ∈ pupil, ContDiffAt ℝ ∞ f (x + stepR 1 • θ)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun he => (h.endJet hx (pupil_size he)).cd
  have e : Ev ((∫ θ in pupil, kernel θ * f (x + stepR 1 • θ)) - f x =
      ∫ θ in pupil, kernel θ * (f (x + stepR 1 • θ) - f x)) := by
    filter_upwards [c] with _ d
    have hc : ContinuousOn (fun θ => f (x + stepR 1 • θ)) pupil :=
      fun θ ht => ((d θ ht).continuousAt.comp (f := fun θ => x + stepR 1 • θ)
        (by fun_prop)).continuousWithinAt
    simp only [mul_sub]
    have hk := kernel_cd.continuous.continuousOn (s := pupil)
    rw [integral_sub, integral_mul_const, kernel_integral, one_mul]
    · exact (hk.mul hc).integrableOn_compact compact_pupil
    · exact (hk.mul continuousOn_const).integrableOn_compact compact_pupil
  exact (Budget.Bound.of_ev_eq e).trans (charge_pupil fun θ ht =>
    by aprice [h.wobble hx (pupil_size ht),(kernel_lens θ).real])

/-- Weak price, on the fixed disc against a particular size of tests. -/
def Dim (q : ℝ) (f : Hy (X4 → M4)) :=
  ∀ χ : Hy (X4 → M4), Trial χ (stepR (-1)) →
    (∫ v in disc, EE.pair (f v) (χ v)) ≲[thin] stepR q

variable {f : Hy (X4 → M4)}

theorem Dim.avg (d : Dim q f) {x : Hy X4} (hx : ‖x‖ ≺[thin] 1) (i j : Fin 4) :
    (∫ θ in pupil, kernel θ * f (x + stepR 1 • θ) i j) ≲[thin] stepR (q-4) := by
  have e : Ev (x ∈ pupil) := by simp only [mem_pupil]; aprice [hx]
  have v := (size.and e).mono fun t => sample i j t.1 t.2 f
  eprice [d _ (trial i j e), v]

theorem upgrade (d : Dim q f) (h : Span p f) {r : ℝ} (hr : r ≤ p+1) (hg : r ≤ q-4) :
    Span r f := by
  intro x hx
  refine .matrix fun i j => ?_
  have e : Span p (fun y => f y i j) := fun y hy => (h y hy).entry ..
  refine e.restore (fun y hy => ?_) x hx
  eprice [d.avg hy i j,e.sample_error hy,hr,hg]

theorem reveal (h : Span p f) (d : Dim q f) : Span (q-4) f := by
  obtain ⟨n,hn⟩ := exists_nat_gt (q-4-p)
  have hs (m : ℕ) : Span (min (p+m) (q-4)) f := by
    induction m with
    | zero => simpa using h.mono (min_le_left p (q-4))
    | succ m ih =>
      apply upgrade d ih _ (min_le_right ..)
      push_cast
      rw [← add_assoc, ← min_add_add_right]
      exact min_le_min_left _ (by linarith)
  exact (hs n).mono (le_min (by linarith) le_rfl)

end Span

end

/-!
# The moving average

Apply those tools to a recovered slab metric. First we work entirely over the
reals and with no estimates: a smooth pushforward for each parameter, and
a smooth average. Then we estimate this average in a body box by changing
variables. The available L¹ estimates in the slab and the disc-volume
jacobian together give the desired linear gain over the worst wall habit
(physical field of order *inverse depth*, rather than inverse depth squared).
-/

open Bill Ax Cal Ultra _root_.Filter Topology MeasureTheory ZoomCalc
open scoped _root_.ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Shutter

namespace Cell

variable (c : Cell) (k : TensorField)

/-- Parameterwise delivered metric, on the open floor. -/
def take (θ : X4) : X4 → M4 :=
  c.data.atAngle k θ

def mat (θ y : X4) := c.a.J (c.shift θ) y

/-- Expressed in body coordinates, still a function of slab location. -/
def roll (θ y : X4) :=
  (c.m^2) • ((c.mat θ y)⁻¹ᵀ * c.take k θ y * (c.mat θ y)⁻¹)

def frame (x θ : X4) :=
  c.roll k θ (c.a.sectionAt (c.shift θ) x)

def weighted (x θ : X4) :=
  kernel θ • c.frame k x θ

def avg (x : X4) :=
  ∫ θ in pupil, c.weighted k x θ

/-- Returned compact tensor. -/
def printField (x : X4) :=
  omegaR x ^ 2 • c.avg k x

/-- Through the shutter. -/
def pulse (x v θ : X4) :=
  kernel θ • c.roll k θ (c.visit x 0 v)

def fee (n : ℕ) (θ y : X4) :=
  jnorm n (fun p => k p (sp y)) (c.data.par θ (y 0))

def stage (p : Pair) := (c.data.par p.1 (p.2 0), sp p.2)

def sight (p : Pair) := (p.2,c.a.sectionAt (c.shift p.2) p.1)

structure Reading (x : X4) : Prop extends Arena c x where
  regular (p : Params) (hp : p ∈ tray c.data) : Regular k p (shell c.m)

theorem stage_cd : ContDiff ℝ ∞ c.stage := by
  unfold stage Data.par
  refine ContDiff.prodMk (by fun_prop) ((spCLM _).contDiff.comp contDiff_snd)

theorem shift_cd : ContDiff ℝ ∞ c.shift := by
  unfold shift
  fun_prop

theorem shift_zero : c.shift 0 = 0 := smul_zero _

variable {c k} {x θ y u : X4}

namespace Arena

variable (a : c.Arena x)
include a

theorem det_pos (hθ : θ ∈ pupil) (hy : y ∈ c.floor) :
    0 < (c.mat θ y).det :=
  (a.path _ hθ).positive _ hy

theorem matrix (hθ : θ ∈ pupil) (hy : y ∈ c.floor) :
    SmoothNear (Function.uncurry c.mat) (θ,y) :=
  (a.jac _ hθ _ hy).comp (x := (θ,y)) (f := Function.uncurry c.a.J)
    (g := fun p : Pair => (c.shift p.1,p.2))
    (.of_contDiff ((c.shift_cd.comp contDiff_fst).prodMk contDiff_snd))

theorem zero : c.route x 0 := a.path _ zero_pupil

theorem clears (hu : u ∈ disc) : (c.box x).Open u :=
  a.zero.clears _ hu

end Arena

theorem sight_cd {v : X4} (hp : c.a.Pass (c.shift θ) v) :
    SmoothNear c.sight (v,θ) := by
  have hg : ContDiff ℝ ∞ (fun p : Pair => (c.shift p.2,p.1)) :=
    (c.shift_cd.comp contDiff_snd).prodMk contDiff_fst
  filter_upwards [(hg.continuous.continuousAt (x := (v,θ))).eventually hp.nhds] with p hp
  have t := hp.cd.comp (f := fun p : Pair => (c.shift p.2,p.1)) p hg.contDiffAt
  exact contDiffAt_snd.prodMk t

theorem Arena.visit_smooth (a : c.Arena x) (hθ : θ ∈ pupil) (hu : u ∈ disc) :
    SmoothNear (c.visit x θ) u := by
  have g : SmoothNear (fun v => (c.shift θ,(c.box x).U v)) u :=
    (a.clears hu).nhds.mono fun _ h => contDiffAt_const.prodMk h.cd
  have h := ((a.path _ hθ).passes _ hu).nhds
  exact SmoothNear.comp (f := Function.uncurry c.a.sectionAt)
    (g := fun v => (c.shift θ,(c.box x).U v)) (h.mono fun _ p => p.cd) g

namespace Reading

variable (b : c.Reading k x)
include b

theorem atStage (hθ : θ ∈ pupil) (hy : y ∈ c.floor) :
    SmoothNear (Function.uncurry k) (c.stage (θ,y)) ∧
      ∀ᶠ q in 𝓝 (c.stage (θ,y)), (k q.1 q.2).IsSymm :=
  b.regular _ (c.in_tray b.pos b.scale hθ (subset_closure hy.1)) _ (Rim.Inside.desk hy.2)

theorem took (hθ : θ ∈ pupil) (hy : y ∈ c.floor) :
    SmoothNear (Function.uncurry (c.take k)) (θ,y) :=
  (b.atStage hθ hy).1.comp (.of_contDiff c.stage_cd)

theorem rolled (hθ : θ ∈ pupil) (hy : y ∈ c.floor) :
    SmoothNear (Function.uncurry (c.roll k)) (θ,y) := by
  filter_upwards [b.matrix hθ hy,b.took hθ hy,
    (b.matrix hθ hy).contDiffAt.matrix_det.continuousAt.eventually_ne (b.det_pos hθ hy).ne']
    with p j k' n
  have i := j.matrix_inv n
  exact (contDiffAt_const (c := c.m^2)).smul ((i.matrix_transpose.matrix_mul k').matrix_mul i)

theorem roll_symm (hθ : θ ∈ pupil) (hy : y ∈ c.floor) :
    ∀ᶠ p : Pair in 𝓝 (θ,y), (c.roll k p.1 p.2).IsSymm := by
  filter_upwards [c.stage_cd.continuous.continuousAt.eventually (b.atStage hθ hy).2] with p s
  have h : (c.take k p.1 p.2)ᵀ = c.take k p.1 p.2 := s
  rw [roll, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_transpose,h,mul_assoc]

section
variable (hθ : θ ∈ pupil) (hy : y ∈ c.floor)
include hθ hy

theorem seated_pass :
    c.a.Pass (c.shift θ) (c.a.seat (c.shift θ) y) :=
  let h := b.path _ hθ
  (h.sits _ hy).pass h.frame hy.2

theorem seated_left :
    c.a.sectionAt (c.shift θ) (c.a.seat (c.shift θ) y) = y :=
  let h := b.path _ hθ
  (h.sits _ hy).left h.frame hy.2

theorem seated_sight :
    c.sight (c.a.seat (c.shift θ) y,θ) = (θ,y) :=
  Prod.ext rfl (b.seated_left hθ hy)

theorem framed :
    SmoothNear (Function.uncurry (c.frame k)) (c.a.seat (c.shift θ) y,θ) :=
  SmoothNear.comp (f := Function.uncurry (c.roll k)) (g := c.sight)
    (by rw [b.seated_sight hθ hy]; exact b.rolled hθ hy)
    (sight_cd (b.seated_pass hθ hy))

theorem frame_symm :
    ∀ᶠ p : Pair in 𝓝 (c.a.seat (c.shift θ) y,θ), (c.frame k p.1 p.2).IsSymm := by
  have t := (sight_cd (b.seated_pass hθ hy)).contDiffAt.continuousAt.eventually
    (p := fun p => (c.roll k p.1 p.2).IsSymm)
    (by rw [b.seated_sight hθ hy]; exact b.roll_symm hθ hy)
  exact t

theorem pulled :
    (c.mat θ y)ᵀ * c.frame k (c.a.seat (c.shift θ) y) θ * c.mat θ y =
      (c.m^2) • c.take k θ y := by
  have d : IsUnit (c.mat θ y).det := isUnit_iff_ne_zero.mpr (b.det_pos hθ hy).ne'
  rw [frame,b.seated_left hθ hy,roll, Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
    mul_assoc, Matrix.nonsing_inv_mul _ d, mul_one, ← mul_assoc, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ d,Matrix.transpose_one,one_mul]

end

section

variable (hu : u ∈ disc)
include hu

theorem framed_at (hθ : θ ∈ pupil) :
    SmoothNear (Function.uncurry (c.frame k)) ((c.box x).U u,θ) := by
  rw [← (b.path _ hθ).seat hu]
  exact b.framed hθ ((b.path _ hθ).lands hu)

theorem pocket :
    Pocket (c.weighted k) ((c.box x).U u) pupil := by
  refine ⟨compact_pupil,fun θ hθ => ?_⟩
  exact (b.framed_at hu hθ).mono fun _ e =>
    ((kernel_cd.comp contDiff_snd).contDiffAt.smul e)

theorem smooth : SmoothNear (c.avg k) ((c.box x).U u) :=
  (b.pocket hu).integral

theorem symm :
    ∀ᶠ y in 𝓝 ((c.box x).U u), (c.avg k y).IsSymm := by
  have h : ∀ᶠ y in 𝓝 ((c.box x).U u), ∀ θ ∈ pupil, (c.frame k y θ).IsSymm := by
    apply compact_pupil.eventually_forall_of_forall_eventually
    intro θ hθ
    rw [← (b.path _ hθ).seat hu]
    exact b.frame_symm hθ ((b.path _ hθ).lands hu)
  let L : M4 →L[ℝ] M4 :=
    (Matrix.transposeLinearEquiv _ _ ℝ ℝ).toLinearMap.toContinuousLinearMap
  filter_upwards [h,(b.pocket hu).nhds] with y t p
  unfold avg
  refine (L.integral_comp_comm p.integrable).symm.trans ?_
  exact setIntegral_congr_fun compact_pupil.measurableSet fun θ hθ =>
    (t θ hθ).smul (kernel θ)

end

theorem movie : Movie (c.pulse k x) := by
  refine ⟨fun v hv θ => ?_, fun θ hθ v => by simp [pulse,kernel_zero hθ]⟩
  by_cases hθ : θ ∈ pupil
  · have g : SmoothNear (fun p : Pair => (p.2, c.visit x 0 p.1)) (v,θ) := by
      filter_upwards [continuousAt_fst.eventually (b.visit_smooth zero_pupil hv)] with p t
      exact contDiffAt_snd.prodMk (t.comp p contDiffAt_fst)
    have r := b.rolled hθ (b.zero.lands hv)
    exact (r.comp (g := fun p : Pair => (p.2, c.visit x 0 p.1)) g).mono fun _ e =>
      (kernel_cd.comp contDiff_snd).contDiffAt.smul e
  · rw [mem_pupil,not_le] at hθ
    refine (SmoothNear.of_contDiff (contDiff_const (c := (0 : M4)))).congr ?_
    filter_upwards [continuousAt_snd.eventually (kernel_germ (show 1 < ‖θ‖ by linarith))]
      with p hp
    change kernel p.2 = 0 at hp
    simp [Function.uncurry,pulse,hp]

theorem B (hu : u ∈ pupil) (hθ : θ ∈ pupil) :
    (c.box x).B u θ ∈ disc := by
  rw [mem_disc, Shutter.Box.B]
  have s : ‖Shutter.scale ((c.box x).W u) θ‖ ≤ 4 := by
    rw [scale_eq,norm_tx,norm_smul]
    refine max_le ((norm_le_pi_norm θ 0).trans (((mem_pupil _).mp hθ).trans (by norm_num))) ?_
    exact (mul_le_mul (b.width u (pupil_disc hu))
      ((norm_sp_le θ).trans ((mem_pupil _).mp hθ)) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  exact (norm_add_le ..).trans ((add_le_add ((mem_pupil _).mp hu) s).trans (by norm_num))

theorem exchange (hu : u ∈ pupil) :
    c.avg k ((c.box x).U u) =
      ∫ v in disc, (((c.box x).W u)⁻¹)^3 • c.pulse k x v ((c.box x).S u v) := by
  unfold avg
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have e (v : X4) : c.visit x 0 v = c.a.visit (c.box x) 0 v := by
      rw [visit,c.shift_zero]
    simp only [pulse,e]
    refine Rim.shutter (a := c.a) compact_disc.measurableSet
      (fun θ y => kernel θ • c.roll k θ y)
      (b.clears (pupil_disc hu)) (fun _ => b.clears) (fun θ => ?_)
    by_cases hθ : θ ∈ pupil
    · exact .inl ⟨b.B hu hθ, (b.path _ hθ).passes _ (pupil_disc hu)⟩
    · exact .inr fun _ => by rw [kernel_off hθ,zero_smul]
  · exact fun _ h => by rw [weighted,kernel_off h,zero_smul]

end Reading

def chargeAt (c : Cell) (k : TensorField) (x : X4) (n : ℕ) (θ v : X4) :=
  |(fderiv ℝ (c.visit x 0) v).det| * c.fee k n θ (c.visit x 0 v)

theorem chargeAt_nonneg (c : Cell) (k : TensorField) (x : X4) (n : ℕ) (θ v : X4) :
    0 ≤ c.chargeAt k x n θ v :=
  mul_nonneg (abs_nonneg _) (jnorm_nonneg ..)

theorem fee_tx (c : Cell) (k : TensorField) (n : ℕ) (θ : X4) (t : ℝ) (z : X3) :
    c.fee k n θ (tx t z) = jnorm n (fun p => k p z) (c.data.par θ t) := by
  rw [fee,sp_tx]
  rfl

def roof (c : Cell) := rect (closure c.times) (shell c.m)

theorem floor_sub (c : Cell) : c.floor ⊆ c.roof :=
  fun _ hy => ⟨subset_closure hy.1,Rim.Inside.desk hy.2⟩

theorem roof_compact (p : 0 < c.m) : IsCompact c.roof := by
  have ht : IsCompact (closure c.times) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc)
  refine (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (ht.prod
    ((isCompact_closedBall (0 : X3) (2/c.m)).of_isClosed_subset ?_ ?_))
  · rw [show shell c.m = SmoothBranching.rad ⁻¹' Set.Icc edge (2/c.m) from Set.ext (shell_iff p)]
    exact isClosed_Icc.preimage continuous_rad
  · intro z hz
    simpa using (norm_le_rad z).trans (((shell_iff p z).mp hz).2)

namespace Reading

variable (b : c.Reading k x) (n : ℕ) (hθ : θ ∈ pupil)
include b hθ

theorem fee_cont (hy : y ∈ c.roof) : ContinuousAt (c.fee k n θ) y :=
  (continuousAt_fee
    (b.regular _ (c.in_tray b.pos b.scale hθ hy.1) _ hy.2).1.contDiffAt n).comp
      (f := fun v => c.stage (θ,v)) (c.stage_cd.continuous.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))

theorem fee_integrable : IntegrableOn (c.fee k n θ) c.floor :=
  (ContinuousOn.integrableOn_compact (roof_compact b.pos)
    (fun _ hy => (b.fee_cont n hθ hy).continuousWithinAt)).mono_set c.floor_sub

theorem charge_integrable :
    IntegrableOn (c.chargeAt k x n θ) disc :=
  ContinuousOn.integrableOn_compact compact_disc fun _ hu =>
    let g := b.zero.cd_visit hu
    ((ContinuousLinearMap.continuous_det.continuousAt.comp
      (g.continuousAt_fderiv (by simp))).abs.mul
      ((b.fee_cont n hθ (c.floor_sub (b.zero.lands hu))).comp g.continuousAt)).continuousWithinAt

theorem charge_le :
    ∫ v in disc, c.chargeAt k x n θ v ≤
      ∫ t in c.times, ∫ z in exterior c.m, jnorm n (fun p => k p z) (c.data.par θ t) := by
  have f := b.fee_integrable n hθ
  have h := setIntegral_mono_set (s := c.visit x 0 '' disc) f
    (.of_forall fun _ => jnorm_nonneg ..)
    (.of_forall fun _ hu => by obtain ⟨u,w,rfl⟩ := hu; exact b.zero.lands w)
  have he := (integral_rect (I := c.times) (s := exterior c.m) f).2
  simp only [fee_tx] at he
  refine le_trans ?_ (h.trans_eq he)
  refine le_of_eq ((setIntegral_congr_fun compact_disc.measurableSet ?_).trans
    (b.zero.integral_image (c.fee k n θ)).symm)
  intro u hu
  dsimp only [chargeAt,visit]
  rw [b.zero.det_visit hu, smul_eq_mul]

end Reading
end Cell

/-! ## Power-price bounds -/

variable [Zoom]

/-- The price/accuracy guarantee for a recovered tensor field. -/
structure Grant (c : Hy Cell) (k : Hy TensorField) (A err : Hy ℝ) : Prop where
  regular : Ev (∀ p ∈ tray c.data, Regular k p (shell c.m))
  zero : Ev (∀ p ∈ tray c.data, early (span c.data) p → k p = 0)
  jets (p : Hy Params) (n : ℕ) :
    Ev (p ∈ tray c.data) → (∫ z in exterior c.m, jnorm n (fun q => k q z) p) ≲[thin] A
  weak (θ : Hy X4) (Z : Hy (X4 → M4)) (L : Hy ℝ) :
    Testing c.data (tray c.data) thin θ c.times Z L →
    (∫ y, EE.pair (c.data.residual k θ y) (Z y)) ≲[thin] err * L

theorem Input.grant {o : Ops} {c : Hy Cell} {penalty cost : ℝ} {F A ν ε τ err : Hy ℝ}
    (h : Input o c.data thin penalty cost F A ν ε τ)
    (he : ε + |τ * A / c.data.δ| ≲[thin] err) :
    Grant c (slabField o c.data penalty ν ε) A err :=
  ⟨h.receipt.regular,h.zero,h.receipt.jets,
    fun _ _ _ t => (h.receipt.weak _ _ _ _ t).trans (by aprice [he])⟩

variable {c : Hy Cell} {r : ℝ} {k : Hy TensorField} {A err : Hy ℝ}
variable {x y θ v : Hy X4}

namespace Grant

variable (g : Grant c k A err) (h : Focus c r x)
include g h

theorem reading : Ev (c.Reading k x) :=
  (h.arena.and g.regular).mono fun e => ⟨e.1,e.2⟩

section

variable (hθ : Ev (θ ∈ pupil)) (n : ℕ)
include hθ

theorem total : (∫ v in disc, c.chargeAt k x n θ v) ≲[thin] A := by
  have hl := ((g.reading h).and hθ).mono fun e => e.1.charge_le n e.2
  have hn : Ev (0 ≤ ∫ v in disc, c.chargeAt k x n θ v) :=
    .of_forall (integral_nonneg (c.chargeAt_nonneg _ _ _ _))
  have hi :
      (∫ t in c.times, ∫ z in exterior c.m, jnorm n (fun p => k p z) (c.data.par θ t)) ≲[thin]
        A * volume.real c.times := by
    refine charge_flat (.of_forall (by simp [Cell.times])) fun t ht => g.jets _ n ?_
    filter_upwards [h.pos,h.scale,hθ,ht] with _ m d p u
    exact c.in_tray m d p (subset_closure u)
  aprice [hl,hn,hi,h.times_size]

theorem take (hy : Ev (y ∈ c.floor)) :
    Lens n (c.fee k n θ y) (fun w => c.take k w y) θ := by
  have hs : Ev (SmoothNear (fun p => k p (sp y)) (c.data.par θ (y 0))) := by
    filter_upwards [g.reading h,hθ,hy] with _ b d p
    exact (b.atStage d p).1.comp (g := fun p => (p,sp y)) (.of_contDiff (by fun_prop))
  have t : Lens n (c.fee k n θ y) (fun p => k p (sp y)) (c.data.par θ (y 0)) := by
    refine ⟨hs, fun i hi => ⟨hs.mono (fun u => u.contDiffAt.of_le (lo_nat i)), ?_⟩⟩
    have e : Ev (0 ≤ jnorm i (fun p => k p (sp y)) (c.data.par θ (y 0)) ∧
        jnorm i (fun p => k p (sp y)) (c.data.par θ (y 0)) ≤ c.fee k n θ y) :=
      .of_forall ⟨jnorm_nonneg ..,jnorm_mono (Nat.cast_le.mp hi)⟩
    aprice [e]
  refine Lens.centered (f := fun w => c.data.par w (y 0)) (g := fun p => k p (sp y)) ?_ t
  exact (Lens.zero.pair (Lens.shift θ)).eq (.of_forall fun _ => Prod.ext (sub_self _) rfl)

theorem roll (hy : Ev (y ∈ c.floor)) :
    Lens n (c.fee k n θ y) (fun w => c.roll k w y) θ := by
  have s := h.floor hθ hy
  have i : Lens n 1 (fun w => (c.mat w y)⁻¹) θ :=
    (((Lens.constR h.tiny.bound).smul₁ (.id (pupil_size hθ))).pair (.const s.size)).thenDo
      (s.inverse.low le_top)
  have m : c.m ^ 2 ≲[thin] 1 := by
    change c.a.m ^ 2 ≲[thin] 1
    aprice [h.high]
  exact (Lens.constR m).smul₁ ((i.transpose.mm₁ (g.take h hθ n hy)).mm₂ i)

local notation "V" => (c.δ^4 * depth x)

theorem pulse_cost (hv : Ev (v ∈ disc)) :
    jnorm n (fun w => c.pulse k x v w) θ ≲[thin] V⁻¹ * c.chargeAt k x n θ v := by
  have hz : Ev ((0 : X4) ∈ pupil) := .of_forall zero_pupil
  have hy := h.lands hz hv
  have hp : jnorm n (fun w => c.pulse k x v w) θ ≲[thin]
      c.fee k n θ (c.visit x 0 v) :=
    (((kernel_lens θ).low le_top).smul₁ (g.roll h hθ n hy)).jet n le_rfl |>.bound
  have hd : Ev (|(fderiv ℝ (c.visit x 0) v).det| =
      (c.box x).vol v / (c.a.J (c.shift 0) (c.visit x 0 v)).det) :=
    ((h.route hz).and hv).mono fun e => e.1.det_visit e.2
  have hw : (c.box x).vol v ≐[thin] V := h.screen.volume_price (disc_size hv)
  unfold Cell.chargeAt
  aprice [hp,hd,hw,h.deep,h.scale,(h.floor hz hy).det_price]

theorem pulse_total :
    (∫ v in disc, jnorm n (fun w => c.pulse k x v w) θ) ≲[thin] A / V :=
  (charge (.of_forall compact_disc.measurableSet)
    (((g.reading h).and hθ).mono fun e => e.1.charge_integrable n e.2)
    (.of_forall fun _ _ => c.chargeAt_nonneg ..) (fun _ hv => g.pulse_cost h hθ n hv)).trans
    (by aprice [g.total h hθ n])

end

theorem average (hv : ‖v‖ ≺[thin] 1) :
    Lens ⊤ (A / (c.δ^4 * depth x)) (fun u => c.avg k ((c.box x).U u)) v := by
  refine (movie_lens ((g.reading h).mono fun b => b.movie)
    (fun _ n hθ => g.pulse_total h hθ n) h.screen hv.bound).congr ?_
  have hi : Ev (‖v‖ < 2) := by aprice [hv]
  filter_upwards [g.reading h,hi] with _ b t
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds t)] with u hu
  exact b.exchange ((mem_pupil _).mpr hu.le)

theorem printed (hv : ‖v‖ ≺[thin] 1) :
    Lens ⊤ ((A/c.δ^4) * depth x) (fun u => c.printField k ((c.box x).U u)) v := by
  have o : Lens ⊤ (depth x) (fun u => omegaR ((c.box x).U u)) v :=
    h.screen.omega_jet hv.bound
  simp only [Cell.printField,sq]
  exact ((o.mul o).smul (g.average h hv)).mono (by aprice [])

theorem relative (hv : ‖v‖ ≺[thin] 1) :
    Lens ⊤ (A/c.δ^4)
      (fun u => (depth ((c.box x).U u))⁻¹ • c.printField k ((c.box x).U u)) v := by
  have hd : depth ((c.box x).U v) ≐[thin] depth x := h.screen.depth_price hv.bound
  exact (((h.screen.dep hv.bound).inv (by aprice [hd,h.deep]) hd.2).smul
    (g.printed h hv)).mono (by aprice [hd])

theorem print_symm : Ev ((c.printField k x).IsSymm) := by
  filter_upwards [g.reading h,h.screen.center] with _ b e
  have t := (b.symm (pupil_disc zero_pupil)).self_of_nhds
  rw [e] at t
  exact t.smul _

theorem print_early (hx : Ev (x 0 ≤ -94)) : Ev (c.printField k x = 0) := by
  have hz : Ev ((0 : X4) ∈ disc) := .of_forall (pupil_disc zero_pupil)
  have he : Ev (∀ θ ∈ pupil, c.weighted k x θ = 0) := by
    refine ev_forall.mpr fun θ => ev_imp.mpr fun hθ => ?_
    filter_upwards [g.zero, h.lands hθ hz, h.pos,h.scale, hθ, h.early_visit hθ hz hx,
      h.screen.center] with _ Z Y m d t w o
    have v := Z _ (c.in_tray m d t (subset_closure Y.1)) w
    have ey : c.a.sectionAt (c.shift θ) x = c.visit x θ 0 :=
      congrArg _ o.symm
    simp [Cell.weighted,Cell.frame,ey,Cell.roll,Cell.take,Data.atAngle,v]
  filter_upwards [he] with _ e
  rw [Cell.printField,Cell.avg,setIntegral_eq_zero_of_forall_eq_zero e,smul_zero]

end Grant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
