module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.SNews.NewsSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Smooth plots

Three tools for charts in the space of Schwartz news:
joint evaluation of linear kernels along plots (`SNews.Kernel.eval`),
plots from compactly supported families (`SNews.plotOn`), and smooth
interpolation on subsequences (`curve`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

/-!
## Plots, derivatives and evaluation

The smoothness test by normed-space probes gives an intrinsic derivative,
again a plot; this uses that incomplete probes are allowed (and avoids
having to prove completeness of the Schwartz space).
Use this for joint evaluation: a continuous linear map to a space of
smooth functions (with the usual topology of all derivatives, encoded by
`TendsCAt`) maps plots to jointly smooth families.
-/

noncomputable section
open SmoothBranching
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

section
namespace SNews
open Set Filter Topology
open scoped ContDiff

variable {E Y F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → SNews}

private lemma realized (hf : PlotOn f U) (hU : IsOpen U) (T : SNews →L[ℝ] F)
    (v : E) {x} (hx : x ∈ U) : ∃ d, T d = fderiv ℝ (T ∘ f) x v := by
  have hr := (((hf T.rangeRestrict).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have e : HasFDerivAt (T ∘ f) _ x :=
    T.range.subtypeL.hasFDerivAt.comp x hr
  rw [e.fderiv]
  exact (fderiv ℝ (T.rangeRestrict ∘ f) x v).property

lemma derivative (hf : PlotOn f U) (hU : IsOpen U) (v : E) :
    ∃ g, PlotOn g U ∧
      ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
        (T : SNews →L[ℝ] A), ∀ x ∈ U, T (g x) = fderiv ℝ (T ∘ f) x v := by
  -- Probe the derivative with both the fixed separating probe and any T;
  -- the pair always lies in the (not a priori closed) joint image because
  -- PlotOn lets us take that image itself as a normed target.
  obtain ⟨B, _, _, i, hi⟩ := exists_separating
  let g x := Function.invFun i (fderiv ℝ (i ∘ f) x v)
  have h {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (T : SNews →L[ℝ] A) (x : E) (hx : x ∈ U) :
      T (g x) = fderiv ℝ (T ∘ f) x v := by
    obtain ⟨d, hd⟩ := realized hf hU (i.prod T) v hx
    have h₁ := (((hf i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have h₂ := (((hf T).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have H : HasFDerivAt ((i.prod T) ∘ f) _ x := h₁.prodMk h₂
    rw [H.fderiv] at hd
    have e : i d = _ := congrArg Prod.fst hd
    unfold g
    change i d = fderiv ℝ (i ∘ f) x v at e
    rw [← e, Function.leftInverse_invFun hi d]
    exact congrArg Prod.snd hd
  refine ⟨g, fun _ _ _ T => ?_, h⟩
  exact (((hf T).fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := v))).congr (fun _ hx => h T _ hx)

/-- For interpreting smooth chart laws: curve plots on open sets
are precisely smooth curves in the usual sense of continuous
derivatives of all orders in the TVS topology. -/
public theorem plotOn_iff_derivatives {c : ℝ → SNews} {U : Set ℝ} (hU : IsOpen U) :
    PlotOn c U ↔ ∃ d : ℕ → ℝ → SNews, d 0 = c ∧
      ∀ n, ContinuousOn (d n) U ∧ ∀ x ∈ U,
        Tendsto (fun t => t⁻¹ • (d n (x + t) - d n x)) (𝓝[≠] 0) (𝓝 (d (n+1) x)) := by
  constructor
  · intro hc
    let P := {p : ℝ → SNews // PlotOn p U}
    have step (p : P) : ∃ q : P, ∀ x ∈ U,
        Tendsto (fun t => t⁻¹ • (p.val (x + t) - p.val x)) (𝓝[≠] 0) (𝓝 (q.val x)) := by
      obtain ⟨g, hg, hd⟩ := derivative p.property hU 1
      refine ⟨⟨g, hg⟩, fun x hx => tendsto_via_normed fun L => ?_⟩
      have h : HasDerivAt (L ∘ p.val) (L (g x)) x := by
        rw [hd L x hx]
        exact (((p.property L).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
      simpa only [Function.comp_def, map_smul, map_sub] using hasDerivAt_iff_tendsto_slope_zero.mp h
    choose q hq using step
    let a : ℕ → P := Nat.rec ⟨c, hc⟩ (fun _ => q)
    exact ⟨fun n => (a n).val, rfl, fun n => ⟨(a n).property.continuousOn, hq (a n)⟩⟩
  · rintro ⟨d, rfl, hd⟩ F _ _ L
    have step (n) (x) (hx : x ∈ U) : HasDerivAt (L ∘ d n) (L (d (n+1) x)) x := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      simpa only [Function.comp_def, map_smul, map_sub] using
        (L.continuous.tendsto _).comp ((hd n).2 x hx)
    suffices ∀ m n : ℕ, ContDiffOn ℝ m (L ∘ d n) U from contDiffOn_infty.mpr fun m => this m 0
    intro m
    induction m with
    | zero =>
      intro n
      rw [Nat.cast_zero, contDiffOn_zero]
      exact L.continuous.comp_continuousOn (hd n).1
    | succ m ih =>
      intro n
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
      exact ⟨fun x hx => (step n x hx).differentiableAt.differentiableWithinAt, by simp,
        (ih (n+1)).congr fun x hx => (step n x hx).deriv⟩

variable {D : Set Y}

/-- Continuous linear map to smooth functions on `D`. -/
public structure Kernel (D : Set Y) (K : SNews → Y → F) : Prop where
  varies (a : SNews) (y : Y) (hy : y ∈ D) : TendsCAt ∞ (𝓝 a) K (K a) y
  add (a b : SNews) (y : Y) (hy : y ∈ D) : K (a + b) y = K a y + K b y
  smul (c : ℝ) (a : SNews) (y : Y) (hy : y ∈ D) : K (c • a) y = c • K a y

variable {K : SNews → Y → F}

lemma Kernel.probe (h : Kernel D K) {y} (hy : y ∈ D) :
    ∃ T : SNews →L[ℝ] F, ⇑T = fun a => K a y := by
  have c : Continuous (fun a => K a y) :=
    continuous_iff_continuousAt.mpr fun a =>
      (h.varies a y hy).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  exact ⟨⟨⟨⟨_, fun _ _ => h.add _ _ _ hy⟩, fun _ _ => h.smul _ _ _ hy⟩, c⟩, rfl⟩

lemma Kernel.der (h : Kernel D K) {y} (hy : y ∈ D) (a : SNews) :
    HasFDerivAt (K a) (fderiv ℝ (K a) y) y :=
  ((h.varies a y hy).contDiffAt.differentiableAt (by simp)).hasFDerivAt

lemma Kernel.dx (h : Kernel D K) (hd : IsOpen D) :
    Kernel D (fun a => fderiv ℝ (K a)) where
  varies a y hy := (h.varies a y hy).fderiv_right (by simp)
  add a b y hy :=
    (((h.der hy a).add (h.der hy b)).congr_of_eventuallyEq
      ((eventually_mem_set.mpr (hd.mem_nhds hy)).mono (fun _ hz => h.add _ _ _ hz))).fderiv
  smul c a y hy :=
    (((h.der hy a).const_smul c).congr_of_eventuallyEq
      ((eventually_mem_set.mpr (hd.mem_nhds hy)).mono (fun _ hz => h.smul _ _ _ hz))).fderiv

public lemma Kernel.eval [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (h : Kernel D K) (hd : IsOpen D) (hf : PlotOn f U) (hu : IsOpen U) :
    ContDiffOn ℝ ∞ (fun z => K (f z.1) z.2) (U ×ˢ D) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    exact (h.varies (f z.1) _ hz.2).tendsto.comp
      (((hf.continuousOn.continuousAt (hu.mem_nhds hz.1)).tendsto.comp
        (continuous_fst.tendsto z)).prodMk (continuous_snd.tendsto z))
  | succ n ih =>
    -- Each partial derivative again comes from a kernel and a plot.
    let g x := K (f x)
    let A x y := fderiv ℝ (fun z => g z y) x
    let B x y := fderiv ℝ (g x) y
    have ca : ContDiffOn ℝ n (Function.uncurry A) (U ×ˢ D) := by
      rw [contDiffOn_clm_apply]
      intro v
      obtain ⟨d, cd, t⟩ := derivative hf hu v
      refine (ih h cd).congr fun z hz => ?_
      obtain ⟨L, e⟩ := h.probe hz.2
      specialize t L z.1 hz.1
      rw [e] at t
      exact t.symm
    have cb : ContDiffOn ℝ n (Function.uncurry B) (U ×ˢ D) := ih (h.dx hd) hf
    have der z (hz : z ∈ U ×ˢ D) :
        HasFDerivAt (Function.uncurry g) ((A z.1 z.2).coprod (B z.1 z.2)) z := by
      have near := (hu.prod hd).mem_nhds hz
      refine (hasStrictFDerivAt_uncurry_coprod (f := g) (f₁ := A) (f₂ := B)
        ?_ ?_ (ca.continuousOn.continuousAt near) (cb.continuousOn.continuousAt near)).hasFDerivAt
      · filter_upwards [near] with w hw
        obtain ⟨L, e⟩ := h.probe hw.2
        have hl := (((hf L).contDiffAt (hu.mem_nhds hw.1)).differentiableAt
          (by simp)).hasFDerivAt
        rw [e] at hl
        exact hl
      · filter_upwards [near] with w hw using h.der hw.2 _
    change ContDiffOn ℝ _ (Function.uncurry g) _
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (hu.prod hd)]
    refine ⟨fun z hz => (der z hz).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_clm_apply.mpr fun v => ?_⟩
    refine ((contDiffOn_clm_apply.mp ca v.1).add (contDiffOn_clm_apply.mp cb v.2)).congr
      fun z hz => ?_
    rw [(der z hz).fderiv]
    rfl

end SNews
end

/-!
## Compactly supported families give plots

A compactly supported jointly smooth family of Schwartz news is smooth as a
map into the Schwartz topology (`SNews.plotOn`). Use divided differences on a
convex parameter neighborhood. Applied to each fixed direction they are again
compactly supported jointly smooth news families, jointly in the two endpoints.
Thus every normed-space reading has continuous divided difference as well.
-/

section
namespace SNews
open SmoothBranching.Extensions
open _root_.Set _root_.Filter Topology SmoothBranching.News
open scoped _root_.ContDiff Matrix

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set E} {f : E → SNews} {x y : E}

/-- Secants preserve linear constraints. -/
lemma seg_mem [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {g : E → F} (S : Submodule ℝ F)
    (hg : ∀ z ∈ segment ℝ x y, ∀ᶠ z' in 𝓝 z, g z' ∈ S) (v : E) :
    segDeriv g x y v ∈ S := by
  let eval := ContinuousLinearMap.apply ℝ F v
  let T := S.comap eval.toLinearMap
  change segDeriv g x y ∈ T
  rw [segDeriv, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine Power.integral_in T _ fun t => ?_
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  swap
  · simp [ht]
  rw [indicator_of_mem ht]
  let z := AffineMap.lineMap x y t
  change fderiv ℝ g z v ∈ S
  by_cases hd : DifferentiableAt ℝ g z
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  have hm := hg z (lineMap_mem_segment ℝ x y (Ioc_subset_Icc_self ht))
  refine S.closed_of_finiteDimensional.mem_of_tendsto
    (hd.hasFDerivAt.lim v (c := id) tendsto_norm_atTop_atTop) ?_
  have ts : Tendsto (fun r : ℝ => z + r⁻¹ • v) atTop (𝓝 z) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v).const_add z
  exact (ts.eventually hm).mono fun _ h =>
    S.smul_mem _ (S.sub_mem h hm.self_of_nhds)

def raw (f : E → SNews) (x y : E) : E →ₗ[ℝ] News :=
  LinearMap.pi fun p => (segDeriv (fun z => (f z).val p) x y).toLinearMap

lemma raw_apply (p : V 4) (v : E) :
    raw f x y v p = segDeriv (fun z => (f z).val p) x y v := rfl

variable (hf : PulseFamily U (fun x => (f x).val)) (hU : IsOpen U) (hc : Convex ℝ U)
include hf hc

-- Evaluate the divided difference between a x and x; will use a constant
-- or the identity. Differentiation under the integral applies.

lemma raw_cd {a : E → E} (ha : MapsTo a U U) (ca : ContDiff ℝ ∞ a)
    (hx : x ∈ U) (v : E) {p : V 4} (hp : p ∈ NP.cyl) :
    ContDiffAt ℝ ∞ (fun z : E × V 4 => raw f (a z.1) z.1 v z.2) (x, p) := by
  simp only [raw_apply, segDeriv]
  refine ContDiffAt.clm_apply ?_ contDiffAt_const
  let line (z : (E × V 4) × ℝ) := AffineMap.lineMap (a z.1.1) z.1.1 z.2
  refine contDiffAt_const.integral (n := ∞) (r₀ := fun z =>
    fderiv ℝ (fun y => (f y).val z.1.2) (line z))
    contDiffAt_const (fun t ht => ?_) (by simp)
  refine ContDiffAt.fderiv (n := ∞) ?_ ?_ (by simp)
  · rw [uIcc_of_le zero_le_one] at ht
    have hu : line ((x, p), t) ∈ U :=
      hc.segment_subset (ha hx) hx (lineMap_mem_segment ℝ _ _ ht)
    exact (hf.cd _ hu p hp).comp (f := fun z => (z.2, z.1.1.2))
      (((x, p), t), line ((x, p), t)) (contDiffAt_snd.prodMk contDiffAt_fst.fst.snd)
  · unfold line
    simp only [AffineMap.lineMap_apply_module']
    fun_prop

variable [FiniteDimensional ℝ E]
include hU

lemma raw_pulse {a : E → E} (ha : MapsTo a U U) (ca : ContDiff ℝ ∞ a) (v : E) :
    PulseFamily U (fun x => raw f (a x) x v) where
  cd _ hx _ hp := raw_cd hf hc ha ca hx v hp
  smooth x hx := {
    angular := fun p hp => by
      apply Power.angular_at
      · exact (raw_cd hf hc ha ca hx v hp).comp p (contDiffAt_const.prodMk contDiffAt_id)
      · rw [raw_apply]
        exact seg_mem _ (fun _ _ => .of_forall fun z =>
          Power.smooth_mem (f z).schwartz.toSmooth hp) v
    degree := fun p => by
      simp only [raw_apply]
      rw [show (fun z => (f z).val p) = _ from funext fun z => (f z).schwartz.degree p]
    zero := fun t => by
      rw [raw_apply]
      exact seg_mem ⊥ (fun _ _ => .of_forall fun z => (f z).schwartz.zero t) v }
  support := by
    obtain ⟨R, hR⟩ := hf.support
    refine ⟨R, fun x hx p hp => ?_⟩
    rw [raw_apply]
    exact seg_mem ⊥ (fun z hz =>
      (eventually_mem_set.mpr (hU.mem_nhds (hc.segment_subset (ha hx) hx hz))).mono
        fun _ hy => hR _ hy p hp) v

omit hU [FiniteDimensional ℝ E] in
lemma raw_secant (hx : x ∈ U) (hy : y ∈ U) :
    raw f x y (y-x) = (f y).val - (f x).val := by
  funext p
  rw [raw_apply]
  refine segDeriv_apply_sub fun z hz => ?_
  rw [show (fun z => (f z).val p) = _ from funext fun z => (f z).schwartz.degree p]
  by_cases hp : sp p = 0
  · simp only [hp, dir_zero, (f _).schwartz.zero]
    exact contDiffAt_const
  · exact ((hf.cd _ (hc.segment_subset hx hy hz) (tx (p 0) (dir (sp p)))
      (by simpa [NP.cyl] using rad_dir hp)).comp z
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by decide : (1:ℕ∞ω) ≤ ∞)

lemma secant :
    ∃ S : E → E → E →ₗ[ℝ] SNews,
      (∀ x ∈ U, ∀ y ∈ U, S x y (y-x) = f y - f x) ∧
      ∀ a, MapsTo a U U → ContDiff ℝ ∞ a →
        ∀ v, PulseFamily U (fun x => (S (a x) x v).val) := by
  -- Lift raw divided differences to SNews. Use an algebraic projection;
  -- on U the raw expressions already satisfy the constraints.
  obtain ⟨P, hP⟩ := valL.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr val_injective)
  have proj (f : SNews) : P f.val = f := LinearMap.congr_fun hP f
  refine ⟨fun x y => P.comp (raw f x y), fun x hx y hy => ?_, fun a ha ca v => ?_⟩
  · rw [LinearMap.comp_apply, raw_secant hf hc hx hy, map_sub, proj, proj]
  have h := raw_pulse hf hU hc ha ca v
  change PulseFamily U (fun x => (P (raw f (a x) x v)).val)
  have eq x (hx : x ∈ U) : (P (raw f (a x) x v)).val = raw f (a x) x v :=
    congrArg val (proj ⟨_, h.schwartz hx⟩)
  refine ⟨fun x hx => ?_, fun x hx p hp => ?_, ?_⟩
  · exact (P _).schwartz.toSmooth
  · refine (h.cd x hx p hp).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.tendsto (x, p)) (hU.mem_nhds hx)] with z hz
    exact congrFun (eq z.1 hz) z.2
  · obtain ⟨R, hR⟩ := h.support
    exact ⟨R, fun x hx p hp => (congrFun (eq x hx) p).trans (hR x hx p hp)⟩

omit hc [FiniteDimensional ℝ E] in
lemma continuous (L : SNews →L[ℝ] F) : ContinuousOn (L ∘ f) U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact (L.continuous.tendsto _).comp (tendsto_iff.mpr (hf.tendsto (hU.mem_nhds hx)))

lemma cd (L : SNews →L[ℝ] F) : ContDiffOn ℝ ∞ (L ∘ f) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuous hf hU L
  | succ n ih =>
    obtain ⟨S, sec, pulse⟩ := secant hf hU hc
    let D x y := (L.toLinearMap.comp (S x y)).toContinuousLinearMap
    have der x (hx : x ∈ U) : HasFDerivAt (L ∘ f) (D x x) x := by
      have h : ContinuousOn (D x) U :=
        continuousOn_clm_apply.mpr fun v =>
          continuous (pulse (fun _ => x) (fun _ _ => hx) contDiff_const v) hU L
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      have near := h.continuousAt (hU.mem_nhds hx)
      intro c hc
      filter_upwards [hU.mem_nhds hx, Metric.tendsto_nhds.mp near c hc] with y hy h
      rw [Function.comp_apply, Function.comp_apply, ← map_sub, ← sec _ hx _ hy]
      rw [dist_eq_norm] at h
      exact ((D x y - D x x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    have h : ContDiffOn ℝ n (fun x => D x x) U :=
      contDiffOn_clm_apply.mpr fun v => ih (pulse id (mapsTo_id _) contDiff_id v)
    exact ⟨fun x hx => (der x hx).differentiableAt.differentiableWithinAt, by simp,
      h.congr (fun x hx => (der x hx).fderiv)⟩

omit hc in
public lemma plotOn : PlotOn f U := by
  intro F _ _ L x hx
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  exact ((cd (hf.mono sub) Metric.isOpen_ball (convex_ball x r) L).contDiffAt
    (Metric.ball_mem_nhds _ hr)).contDiffWithinAt

end SNews
end

/-!
## Convenient curve lemma

Interpolate a rapidly convergent subsequence smoothly using disjoint bumps.
Used for the Schwartz news charts.
-/

open Set Filter Topology
open scoped ContDiff

namespace Curve

def time (n : ℕ) : ℝ := (1/2)^n

lemma pos (n : ℕ) : 0 < time n := by unfold time; positivity

def bump (n : ℕ) : ContDiffBump (time n) :=
  ⟨time n / 8, time n / 4, by have := pos n; positivity, by linarith [pos n]⟩

def d (k n : ℕ) : ℝ → ℝ := iteratedDeriv k (bump n)

lemma succ (k n : ℕ) : d (k+1) n = deriv (d k n) := iteratedDeriv_succ

lemma diff (k n : ℕ) : Differentiable ℝ (d k n) :=
  (ContDiffBump.contDiff (n := ⊤) (bump n)).differentiable_iteratedDeriv _
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _))

lemma step (k n : ℕ) (x : ℝ) : HasDerivAt (d k n) (d (k+1) n x) x := by
  rw [succ]
  exact (diff k n x).hasDerivAt

lemma range {k n : ℕ} {x : ℝ} (h : d k n x ≠ 0) :
    |x - time n| ≤ time n / 4 := by
  have sub (k : ℕ) : tsupport (d k n) ⊆ tsupport (bump n) := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => rw [succ]; exact tsupport_deriv_subset.trans ih
  have hx := sub k (subset_tsupport _ h)
  rwa [ContDiffBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at hx

lemma bounds : ∃ M : ℕ → ℝ, (∀ n, 0 ≤ M n) ∧ ∀ k n, k ≤ n → ∀ x, ‖d k n x‖ ≤ M n := by
  have compact (k n : ℕ) : HasCompactSupport (d k n) := by
    induction k with
    | zero => exact (bump n).hasCompactSupport
    | succ k ih => rw [succ]; exact ih.deriv
  choose C hC using fun k n => (compact k n).exists_bound_of_continuous (diff k n).continuous
  have h (n : ℕ) : ∃ M : ℝ, ∀ k ≤ n, C k n ≤ M := by
    obtain ⟨M, hM⟩ := ((finite_Iic n).image fun k => C k n).bddAbove
    exact ⟨M, fun k hk => hM ⟨k, hk, rfl⟩⟩
  choose M hM using h
  exact ⟨M, fun n => (norm_nonneg _).trans ((hC n n 0).trans (hM n n le_rfl)),
    fun k n kn x => (hC k n x).trans (hM n k kn)⟩

lemma select (x : ℝ) : ∃ n : ℕ, ∀ j k : ℕ, d k j x ≠ 0 → j = n := by
  have apart {m n : ℕ} (lt : m < n)
      (hm : |x - time m| ≤ time m / 4)
      (hn : |x - time n| ≤ time n / 4) : False := by
    have t : time n ≤ time m * (1/2) := by
      unfold time
      rw [← pow_succ]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) lt
    linarith [(abs_le.mp hm).1, (abs_le.mp hn).2, pos m]
  by_cases h : ∃ n, |x - time n| ≤ time n / 4
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, fun j _ hj => le_antisymm (not_lt.mp fun l => apart l hn (range hj))
      (not_lt.mp fun l => apart l (range hj) hn)⟩
  · exact ⟨0, fun j _ hj => (h ⟨j, range hj⟩).elim⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma glues (s : ℝ → ℕ) (hs : ∀ x j k, d k j x ≠ 0 → j = s x) (p : ℕ → Y)
    (hp : ∀ k ε, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖d k n x • p n‖ < ε) :
    ContDiff ℝ ∞ (fun x => d 0 (s x) x • p (s x)) := by
  let F k x := d k (s x) x • p (s x)
  let A (k n : ℕ) x := ∑ j ∈ Finset.range n, d k j x • p j
  have u k : TendstoUniformly (A k) (F k) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp k ε hε)
    filter_upwards [eventually_ge_atTop N] with n hn x
    have off (j) (hj : j ≠ s x) : d k j x • p j = 0 := by
      rw [show d k j x = 0 from by_contra fun h => hj (hs _ _ _ h), zero_smul]
    by_cases h : s x < n
    · have e : A k n x = F k x :=
        Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 h) (fun j _ => off j)
      rwa [e, dist_self]
    · have e : A k n x = 0 := Finset.sum_eq_zero fun j hj =>
        off j (ne_of_lt ((Finset.mem_range.mp hj).trans_le (not_lt.mp h)))
      rw [e, dist_zero_right]
      exact hN _ (hn.trans (not_lt.mp h)) x
  have der k x : HasDerivAt (F k) (F (k+1) x) x :=
    hasDerivAt_of_tendstoUniformly (u _) (.of_forall fun n x =>
      HasDerivAt.fun_sum fun _ _ => (step k _ x).smul_const _) (u _).tendsto_at x
  suffices ∀ m : ℕ, ∀ k, ContDiff ℝ m (F k) from contDiff_infty.mpr fun m => this m 0
  intro m
  induction m with
  | zero =>
    intro k
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (der k x).continuousAt
  | succ m ih =>
    intro k
    rw [Nat.cast_succ, contDiff_succ_iff_deriv,
      show deriv (F k) = _ from funext fun x => (der k x).deriv]
    exact ⟨fun x => (der k x).differentiableAt, by simp, ih _⟩

end Curve

open Curve

/-- Smooth curve interpolating a subsequence. Smoothness here is tested
against *all* continuous linear maps into normed spaces. -/
public theorem curve {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [FirstCountableTopology X] {x : X} {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    ∃ (c : ℝ → X) (t : ℕ → ℝ) (s : ℕ → ℕ),
      (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : X →L[ℝ] F),
        ContDiff ℝ ∞ (L ∘ c)) ∧
      c 0 = x ∧ Tendsto t atTop (𝓝 0) ∧ StrictMono s ∧
      (∀ n, c (t n) = u (s n)) ∧ (∀ a, ∃ n, c a ∈ segment ℝ x (u n)) := by
  obtain ⟨M, hM, bd⟩ := bounds
  obtain ⟨B, basis⟩ := (𝓝 (0 : X)).exists_antitone_basis
  have frequent n : ∀ᶠ i in atTop, M n • (u i - x) ∈ B n := by
    have t : Tendsto (fun i => M n • (u i - x)) atTop (𝓝 0) := by
      simpa using (hu.sub_const x).const_smul (M n)
    exact t (basis.mem n)
  obtain ⟨s, hs, ds⟩ := extraction_forall_of_eventually frequent
  let v n := u (s n) - x
  have tv : Tendsto (fun n => M n • v n) atTop (𝓝 0) := basis.tendsto ds

  choose j hj using select
  refine ⟨fun a => x + d 0 (j a) a • v (j a), time, s, ?_, ?_,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), hs, ?_, ?_⟩
  · intro F _ _ L
    simp only [Function.comp_def, map_add, map_smul]
    refine contDiff_const.add (glues j hj (fun n => L (v n)) ?_)
    intro k ε hε
    have t : Tendsto (fun n => M n • L (v n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, map_smul] using (L.continuous.tendsto 0).comp tv
    filter_upwards [Metric.tendsto_nhds.mp t ε hε, eventually_ge_atTop k] with n hn hk a
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hM n)] at hn
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (bd _ _ hk a) (norm_nonneg _)) hn
  · have zero (m) : d 0 m 0 = 0 := by
      by_contra h
      linarith [(abs_le.mp (Curve.range h)).1, Curve.pos m]
    simp [zero]
  · intro n
    have one : d 0 n (time n) = 1 :=
      (bump n).one_of_mem_closedBall (Metric.mem_closedBall_self (bump n).rIn_pos.le)
    beta_reduce
    rw [← hj (time n) n 0 (one.symm ▸ one_ne_zero), one, one_smul]
    exact add_sub_cancel x _
  · intro a
    refine ⟨s (j a), ?_⟩
    rw [segment_eq_image']
    exact ⟨d 0 (j a) a, ⟨(bump _).nonneg, (bump _).le_one⟩, rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
