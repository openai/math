module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Repair
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Contracting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky

/-!
# Core flattening

The main two-scale step of our version of the room insertion argument (§21).
Given smooth vacuum data and a ball, create a genuinely flat core without changing
anything outside. Assumption: an outer annulus carries an adjoint-proof patch
(`Witness`), letting us absorb small constraint errors there.

Strategy (variation on the manuscript's argument): rather than treating the two
scales with a Dirichlet inverse, repeatedly apply the local supported solver to
transport an error outward over dyadic annuli, reducing all matching equations to
a fixed finite-dimensional contraction. We prove the flattening interface alone
here; once there's a flat core, inserting small copies into it is a separate,
ordinary fixed-scale gluing (in `Assembly`).

### Dyadic mechanism

Normalize the background at the center and look in units of length `r`, so
`w.zoom r` tends to Euclidean as `r` tends to zero. Use two local PDE solves in
smooth families (`kit`), near parameter zero:

* Model collars `u(r,c)`, globally smooth data with residual `-tap c` inside
  radius 2. Here `tap` identifies a finite-dimensional charge space with a
  space of residual columns on the annulus [0.4, 0.6]. The buffer [2,4] absorbs
  leftover errors of the solve.
  At zero charge we haven't changed it at all.
* Link `v(p)`, `p=((r,c),(s,d))`: splice the further zoom by 2 of `u(r,c)` (on
  the inside) into `u(s,d)`, on that same annulus [0.4, 0.6]. Solving there
  modulo the columns gives, for some smooth (at 0) charge map `f`,

      Res v = Res u(s,d) + tap (f p) - beam 2 (tap c).

  `beam 2` denotes the zoom action on residuals (weight 2). The matching
  equation to kill the splice error is `f p = d`. It's already solved at
  `s=2r, c=d=0`.

For the linearization at zero, compare `v` with `u(s,d)`: they agree outside.
Compactly supported data variations around flat space induce residual variations
with vanishing mass, momentum, boost and rotation moments (`noMoments_deriv`).
Hence to first order the charge map `f` just transports `c` with scale factor 1/2
or 1/4, in moment coordinates (`Kit.derivative`).

Say a collar is *filled* if we know how to modify it below radius 0.7 so as to be
flat near zero and vacuum throughout the disk below 2 (precisely cancelling the
inner column). Along a matched link, a filling of the inner collar thus gives a
filling of the outer one: just paste in that same correction, zoomed, to cancel the
remaining inner column at the new scale (`Kit.advance`).

So start with scale and charge zero (the trivial flat filling), and advance outward
through scales `R / 2^n`, ..., `R / 2`, `R`. The matching works by contraction at
each step with charges bounded by `R / 2^n` (`orbit`). Thus at the final scale `R`
we get filled collars with arbitrarily small charge. On the outside (above 0.7),
these converge smoothly to the background `w.zoom R` (`Kit.disk`). Hence we can
cut off before even reaching the buffer, splicing to the background with
a small correction in a fixed annulus running out to the adjoint-proof patch (`install`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Joint.Insert.Flatten
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Function SmoothBranching.ADS SmoothBranching.ADS.Patch SmoothBranching.Constraint
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "M" => Mat 3 3
local notation "δ" => Data.euclidean

/-!
## Moments as charge vectors and their transport under dilation
-/

section

open MeasureTheory

abbrev Index := Option (Fin 3) × Option (Fin 3)
abbrev Moment := Index → ℝ

/-- Channels with weights: mass, momentum, boost and rotation. -/
def channel (f : Source) (i : Index) (x : X) : ℝ :=
  match i with
  | (none, none) => (f x).1
  | (none, some j) => (f x).2 j
  | (some i, none) => x i * (f x).1
  | (some i, some j) => x i * (f x).2 j - x j * (f x).2 i

def load (f : Source) : Moment := fun i => ∫ x, channel f i x

/-- Scaling on residuals corresponding to data `zoom`. -/
def beam (r : ℝ) : Source →ₗ[ℝ] Source where
  toFun f x := r^2 • f (r • x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c f := funext fun x => smul_comm (r^2) c (f (r • x))

lemma beam_apply (r) (f) (x) : beam r f x = r^2 • f (r • x) := rfl

structure Posted (f : Source) : Prop where
  smooth : ContDiff ℝ ∞ f
  comp : HasCompactSupport f

variable {f g : Source} {r : ℝ}

namespace Posted

lemma smul (hf : Posted f) (r : ℝ) : Posted (r • f) :=
  ⟨contDiff_const.smul hf.smooth, hf.comp.smul_left⟩

lemma beam (hf : Posted f) (hr : 0 < r) : Posted (beam r f) := by
  let e : X ≃ₜ X := Homeomorph.smulOfNeZero r hr.ne'
  change Posted ((r^2) • (f ∘ e))
  apply smul
  have he : ContDiff ℝ ∞ e := (contDiff_const (c := r)).smul contDiff_id
  exact ⟨hf.smooth.comp he, hf.comp.comp_homeomorph e⟩

lemma int (hf : Posted f) (i : Index) : Integrable (channel f i) := by
  change X → ℝ × X at f
  have hc := hf.smooth.continuous
  have h : Continuous (fun x => channel f i x) := by
    rcases i with ⟨_|_, _|_⟩ <;> simp only [channel] <;> fun_prop
  apply h.integrable_of_hasCompactSupport
  refine hf.comp.mono' (fun x hx => subset_tsupport _ ?_)
  intro he
  apply hx
  rcases i with ⟨_|_, _|_⟩ <;> simp [channel, he]

end Posted

lemma load_add (hf : Posted f) (hg : Posted g) : load (f + g) = load f + load g := by
  funext i
  have e : channel (f + g) i = channel f i + channel g i := by
    funext x
    rcases i with ⟨_|_, _|_⟩ <;> simp [channel, mul_add]
    abel
  simp only [load, Pi.add_apply]
  rw [e, integral_add' (hf.int i) (hg.int i)]

lemma load_smul (r : ℝ) (f : Source) : load (r • f) = r • load f := by
  funext i
  have e : channel (r • f) i = fun x => r * channel f i x := by
    funext x
    rcases i with ⟨_|_, _|_⟩ <;> simp [channel] <;> ring
  simp only [load, e, integral_const_mul, Pi.smul_apply, smul_eq_mul]

lemma load_eq_zero : load f = 0 ↔ NoMoments f := by
  refine ⟨fun h => ⟨congrFun h (none, none), fun i => congrFun h (some i, none),
    fun j => congrFun h (none, some j), fun i j => congrFun h (some i, some j)⟩, fun h => ?_⟩
  funext i
  rcases i with ⟨_|i, _|j⟩
  · exact h.mass
  · exact h.momentum j
  · exact h.boost i
  · exact h.rotation i j

lemma transfer (f : Source) : ‖load (beam 2 f)‖ ≤ 0.5 * ‖load f‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let c : ℝ := if i.1.isNone then 4 else 2
  have e : channel (beam 2 f) i = fun x => c * channel f i ((2 : ℝ) • x) := by
    funext x
    rcases i with ⟨_|_, _|_⟩ <;> norm_num [c, channel, beam_apply] <;> ring
  rw [load, e, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg _ _ _ (hR := by norm_num),
    show Module.finrank ℝ X = 3 by simp [V], smul_eq_mul, ← mul_assoc, norm_mul]
  refine mul_le_mul ?_ (norm_le_pi_norm (load f) i) (norm_nonneg _) (by norm_num)
  unfold c; split <;> norm_num

/-!
## Finite-dimensional channels

We work with the actual load image of a detecting space of columns for
the flat annulus problem. Thus we need no separate surjectivity proof
onto the ten independent moments.
-/

abbrev SpliceZone := Patch.shell 0.4 0.6

structure Line where
  Q : Type
  [group : NormedAddCommGroup Q]
  [space : NormedSpace ℝ Q]
  [finite : FiniteDimensional ℝ Q]
  tap : Q →ₗ[ℝ] Source
  detect : Detects 0 Data.euclidean SpliceZone tap.range
  post : ∀ c, Posted (tap c)
  iso : ∀ c, ‖load (tap c)‖ = ‖c‖

attribute [local instance] Line.group Line.space Line.finite

lemma line [Patch.API] : Nonempty Line := by
  have hD : Patch.Region SpliceZone := Patch.API.shell (by norm_num) (by norm_num)
  obtain ⟨S, hS⟩ := Patch.API.flat hD
  have post (f : S) : Posted f := by
    have h := hS.detection.cols f f.property
    exact ⟨h.1, hD.compact.of_isClosed_subset (isClosed_tsupport _) (h.2.trans interior_subset)⟩
  let m : S →ₗ[ℝ] Moment :=
    { toFun := fun f => load f
      map_add' := fun f g => load_add (post _) (post _)
      map_smul' := fun r f => load_smul r f }
  have hi : Injective m := (injective_iff_map_eq_zero m).mpr fun f hf =>
    Subtype.ext (hS.separates f f.property (load_eq_zero.mp hf))
  let e := LinearEquiv.ofInjective m hi
  let n := S.subtype.comp e.symm.toLinearMap
  have nr : n.range = S := by
    unfold n
    rw [LinearMap.range_comp, e.symm.range, Submodule.map_top, S.range_subtype]
  exact ⟨@Line.mk m.range _ _ _ n (nr.symm ▸ hS.detection) (fun _ => post _)
    (fun c => congrArg (‖·‖) (congrArg Subtype.val (e.apply_symm_apply c)))⟩

section

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

def probe (F : Q →ₗ[ℝ] Source) (x : X) : Q →L[ℝ] (ℝ × X) :=
  ((LinearMap.proj x).comp F).toContinuousLinearMap

lemma smooth_pack {F : Q →ₗ[ℝ] Source} (h : ∀ c, Posted (F c)) :
    ContDiff ℝ ∞ (uncurry F) :=
  have h' : ContDiff ℝ ∞ (probe F) := contDiff_clm_apply_iff.mpr fun c => (h c).smooth
  (h'.comp contDiff_snd).clm_apply contDiff_fst

end

namespace Line
variable (l : Line)

lemma tap_zero (c : l.Q) {x : X} (hx : x ∉ SpliceZone) : l.tap c x = 0 :=
  by_contra fun h => hx (interior_subset <| (l.detect.cols (l.tap c) ⟨c, rfl⟩).2 (subset_tsupport _ h))

lemma tap_inj : Injective l.tap :=
  (injective_iff_map_eq_zero _).mpr fun c h => norm_eq_zero.mp <| by
    rw [← l.iso, h, ← map_zero l.tap, l.iso, norm_zero]

/-- Smoothness of the channel coordinates can be tested pointwise. -/
lemma smooth_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → l.Q} {p : E} (h : ∀ x, ContDiffAt ℝ ∞ (fun y => l.tap (f y) x) p) :
    ContDiffAt ℝ ∞ f p := by
  let K (x) := {c | probe l.tap x c ≠ 0}
  obtain ⟨S, cover⟩ := (isCompact_sphere (0 : l.Q) 1).elim_finite_subcover K
    (fun x => (isClosed_eq (probe l.tap x).continuous continuous_const).isOpen_compl) (by
      intro c hc
      by_contra! hn
      have he : l.tap c = 0 :=
        funext fun x => by_contra fun ne => hn (mem_iUnion.mpr ⟨x, ne⟩)
      rw [l.tap_inj (he.trans (map_zero _).symm)] at hc
      simp at hc)
  let P := LinearMap.pi fun x : S => (probe l.tap x).toLinearMap
  have pi : P.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun c hc => by
    by_contra h0
    have hx : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : l.Q) 1 := by
      simpa [norm_smul] using inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
    obtain ⟨x, hx, he⟩ := mem_iUnion₂.mp (cover hx)
    have hp : probe l.tap x c = 0 := congrFun hc ⟨x, hx⟩
    exact he (by rw [map_smul, hp, smul_zero])
  obtain ⟨B, hb⟩ := P.exists_leftInverse_of_injective pi
  have hp : ContDiffAt ℝ ∞ (P ∘ f) p := contDiffAt_pi.mpr fun x => h x
  change ContDiffAt ℝ ∞ ((LinearMap.id : l.Q →ₗ[ℝ] l.Q) ∘ f) p
  rw [← hb]
  exact B.toContinuousLinearMap.contDiff.contDiffAt.comp p hp

end Line

end

attribute [local instance] Line.group Line.space Line.finite

/-!
## Conservation of the flat linearized residual moments
-/

section

abbrev enc : M × M →ₗ[ℝ] M × M where
  toFun a := (a.1.trace • 1 - a.1, a.2 - a.2.trace • 1)
  map_add' _ _ := by simp [add_smul, add_sub_add_comm]
  map_smul' _ _ := by simp [smul_sub, smul_smul]

lemma flat_smul (v : Data) (c : ℝ) :
    flatL (c • v) = c • flatL v := by
  change L (enc ∘ (c • v)) = c • L (enc ∘ v)
  rw [← L_smul, show enc ∘ (c • v) = c • (enc ∘ v) from funext fun x => enc.map_smul _ (v x)]

local notation "l" => 𝓝[≠] (0 : ℝ)

lemma tends_flat {u : ℝ → Data} {x : X} (h : TendsCAt ∞ l u (u 0) x) :
    Tendsto (fun t => flatL (u t) x) l (𝓝 (flatL (u 0) x)) := by
  have pd' {u : ℝ → X → M} (h : TendsCAt ∞ l u (u 0) x) (i) :
      TendsCAt ∞ l (fun t => pd i (u t)) (pd i (u 0)) x :=
    (h.fderiv_right (by simp)).clm_apply tendsCAt_fixed
  have el {u : ℝ → X → M} (h : TendsCAt ∞ l u (u 0) x) (i j) :
      Tendsto (fun t => u t x i j) l (𝓝 (u 0 x i j)) :=
    (show Continuous (fun m : M => m i j) by fun_prop).continuousAt.tendsto.comp
      (h.tendsto_apply tendsto_const_nhds)
  have k := h.clm enc.toContinuousLinearMap
  exact (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _
    (fun j _ => el (pd' (pd' k.fst j) i) i j))).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_finsetSum _ fun j _ => el (pd' k.snd j) i j)

lemma slice {u : ℝ → Data} {x : X} (h : ContDiffAt ℝ ∞ (uncurry u) (0, x)) :
    TendsCAt ∞ l u (u 0) x :=
  ((tendsCAt_const (tendsto_id.mono_left nhdsWithin_le_nhds)).prodMk tendsCAt_id).andThen
    h.tendsCAt

/-- First variations about Euclidean data may be compared on all of space if their
difference is compactly supported, without requiring compact support of each separate variation.
No derivative-of-an-integral interchange is required. -/
theorem noMoments_deriv [Patch.API] {u v : ℝ → Data} {p : Source}
    (hu : ∀ x, ContDiffAt ℝ ∞ (uncurry u) (0, x)) (hv : ∀ x, ContDiffAt ℝ ∞ (uncurry v) (0, x))
    (u0 : u 0 = δ) (v0 : v 0 = δ)
    (good : ∀ᶠ t in 𝓝 0, Good univ (u t) ∧ Good univ (v t))
    {K : Set X} (hk : IsCompact K)
    (fixed : ∀ᶠ t in 𝓝 0, EqOn (u t) (v t) Kᶜ)
    (vel : ∀ x, HasDerivAt (fun t => (Res 0 (u t) - Res 0 (v t)) x) (p x) 0) :
    NoMoments p := by
  -- Divide the data-difference by time, obtaining joint smoothness also at t=0.
  let w := Function.curry (Division.quot Prod.fst (uncurry (u - v)))
  have cd (x) : ContDiffAt ℝ ∞ (uncurry w) (0, x) := by
    refine Division.contDiffAt_quot le_rfl contDiffAt_fst
      (((hu x).sub (hv x)).of_le (by simp)) ?_ (.of_forall ?_)
    · rw [fderiv_fst]
      intro e
      have h := DFunLike.congr_fun e (1, 0)
      simp at h
    · rintro ⟨t, y⟩ (ht : t = 0)
      subst t; change u 0 y - v 0 y = 0
      rw [u0, v0, sub_self]

  have div : ∀ᶠ t in l, w t = t⁻¹ • (u t - v t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    funext x
    simp [w, Division.quot, ht]
  have tw (x) := slice (cd x)
  have pw (x) := (tw x).tendsto_apply tendsto_const_nhds
  have sw : Constraint.IsSymm (w 0) := by
    have h : IsClosed {a : M × M | a.1.IsSymm ∧ a.2.IsSymm} :=
      (isClosed_eq continuous_fst.matrix_transpose continuous_fst).inter
        (isClosed_eq continuous_snd.matrix_transpose continuous_snd)
    intro x
    refine h.mem_of_tendsto (pw x) ?_
    filter_upwards [div, good.filter_mono nhdsWithin_le_nhds] with t he ht
    have hu := ht.1.valid x trivial
    have hv := ht.2.valid x trivial
    rw [he]
    exact ⟨((Matrix.isHermitian_iff_isSymm.mp hu.pos.isHermitian).sub
      (Matrix.isHermitian_iff_isSymm.mp hv.pos.isHermitian)).smul _,
      (hu.symm.sub hv.symm).smul _⟩
  have cw : HasCompactSupport (w 0) := by
    refine HasCompactSupport.of_support_subset_isCompact hk ?_
    intro x hx
    by_contra hn
    exact hx (tendsto_nhds_unique (pw x) (tendsto_const_nhds.congr' (by
      filter_upwards [div, fixed.filter_mono nhdsWithin_le_nhds] with t he ht
      simp [he, ht hn])))
  -- Apply flat cancellation to the first variation. It remains to identify
  -- its linearized constraint with p. Pointwise, use the secant estimate:
  -- the error after dividing is bounded by C * a * jnorm 2 w,
  -- where a measures closeness to flat data and tends to zero.
  suffices p = flatL (w 0) by
    rw [this]
    exact Patch.API.flat_cancellation sw (contDiff_iff_contDiffAt.mpr fun x => (tw x).contDiffAt) cw
  funext x
  have hp : Tendsto (fun t => t⁻¹ • (Res 0 (u t) x - Res 0 (v t) x)) l (𝓝 (p x)) := by
    simpa [u0, v0] using hasDerivAt_iff_tendsto_slope_zero.mp (vel x)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine tendsto_nhds_unique (hp.sub (tends_flat (tw x))).norm ?_

  let a (t) := max (jnorm 2 (u t - δ) x) (jnorm 2 (v t - δ) x)
  have tu := slice (hu x); rw [u0] at tu
  have tv := slice (hv x); rw [v0] at tv
  have le : (↑(2 : ℕ) : ℕ∞ω) ≤ ∞ := by decide
  have pair : Tendsto (fun t => (t, x)) l (l ×ˢ 𝓝 x) := tendsto_id.prodMk tendsto_const_nhds
  have ta : Tendsto a l (𝓝 0) := by
    simpa only [max_self, comp_apply, a] using (((tu.tendsto_jnorm_sub le).comp pair).max
      ((tv.tendsto_jnorm_sub le).comp pair))

  obtain ⟨d, hd, C, hC, est⟩ := Patch.API.flat_estimate
  have upper : Tendsto (fun t => C * a t * jnorm 2 (w t) x) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C) |>.mul ta).mul (((tw x).tendsto_jnorm le).comp pair)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ upper
  filter_upwards [div, good.filter_mono nhdsWithin_le_nhds, ta.eventually (ge_mem_nhds hd)] with t e h k
  have hcd : ContDiffAt ℝ (2 : ℕ) (u t - v t) x :=
    ((contDiffOn_univ.mp h.1.smooth).sub (contDiffOn_univ.mp h.2.smooth)).contDiffAt.of_le le
  rw [e, flat_smul, Pi.smul_apply, ← smul_sub, norm_smul, jnorm_const_smul _ hcd,
    mul_left_comm (C * a t)]
  refine mul_le_mul_of_nonneg_left (est isOpen_univ trivial h.1 h.2 k ?_
    (le_max_left ..) (le_max_right ..)) (norm_nonneg _)
  rw [abs_zero]
  exact le_max_of_le_left (jnorm_nonneg ..)

end

/-!
## Dyadic filling

Transport charges outward on successive dyadic annuli and solve their
matching equations to produce a Euclidean core. This section abstracts from
the localized PDE solves as `Kit`.
-/

section

section

theorem res_zoom (u : Data) (r : ℝ) :
    Res 0 (u.zoom r) = beam r (Res 0 u) := by
  funext x
  change (- (u.h (r • x)).det * ((u.zoom r).ham x - _),
    Matrix.mulVec _ ((u.zoom r).mom x)) = r^2 • ((_, _) : ℝ × X)
  rw [Data.ham_zoom, Data.mom_zoom, Matrix.mulVec_smul]
  refine Prod.ext ?_ rfl
  simp only [mul_zero, sub_zero, Prod.smul_fst, smul_eq_mul]
  exact mul_left_comm ..

theorem zoom_congr {u v : Data} {r : ℝ} {x : X} (h : u (r • x) = v (r • x)) :
    u.zoom r x = v.zoom r x := by simp [Data.zoom, Data.h, Data.k, h]

theorem euclid_zoom (r : ℝ) : Data.euclidean.zoom r = δ := by
  funext x
  simp [Data.euclidean, Data.zoom, Data.h, Data.k]

theorem zoom_zoom (u : Data) (r s : ℝ) : (u.zoom r).zoom s = u.zoom (r * s) := by
  funext x
  simp only [Data.zoom, Data.h, Data.k, smul_smul, mul_comm r]

theorem good_zoom {u : Data} (h : Good univ u) (r : ℝ) : Good univ (u.zoom r) :=
  ⟨fun _ _ => (Data.contDiffAt_zoom (contDiffOn_univ.mp h.smooth).contDiffAt).contDiffWithinAt,
    fun _ _ => (h.valid _ trivial).zoom⟩

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Nice.comp {u : E → Data} {f : F → E} {q : F}
    (h : Nice u (f q)) (hf : ContDiffAt ℝ ∞ f q) : Nice (u ∘ f) q :=
  ⟨h.toGood, fun x => (h.joint x).comp (q, x) ((hf.comp _ contDiffAt_fst).prodMk contDiffAt_snd)⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Insert.Nice.zoom {u : E → Data} {p : E} (h : Nice u p) (r : ℝ) :
    Nice (fun q => (u q).zoom r) p := by
  refine ⟨good_zoom h.toGood _, fun x => ?_⟩
  have hc := (h.joint (r • x)).comp (p, x) (contDiffAt_fst.prodMk (contDiffAt_snd.const_smul r))
  exact hc.fst.prodMk (hc.snd.const_smul r)

end

abbrev State (l : Line) := ℝ × l.Q
abbrev Param (l : Line) := State l × State l

variable {l : Line}

/-- Data on the disk with the residual `-tap c`, modulo errors in the outer buffer.
In particular, a vacuum collar around radius one carrying charge `c`. -/
structure Collar (w : Data) (u : State l → Data) (s : State l) : Prop extends Nice u s where
  reset : s.2 = 0 → u s = w.zoom s.1
  bore : ∀ x, rad x < 2 → Res 0 (u s) x = -l.tap s.2 x

/-- The charge problem for a link between two collars.
`f p - p.2.2` is the residual obstruction on the splicing annulus. -/
structure Link (u : State l → Data) (v : Param l → Data) (f : Param l → l.Q)
    (p : Param l) : Prop extends Nice v p where
  left : ∀ x, rad x < 0.4 → v p x = (u p.1).zoom 2 x
  right : ∀ x, 0.6 < rad x → v p x = u p.2 x
  reset : p.1.1 * 2 = p.2.1 → p.1.2 = 0 → p.2.2 = 0 → v p = u p.2 ∧ f p = 0
  jump : Res 0 (v p) - Res 0 (u p.2) = l.tap (f p) - beam 2 (l.tap p.1.2)

structure Kit (w : Data) (l : Line) where
  zero : w.zoom 0 = δ
  u : State l → Data
  v : Param l → Data
  f : Param l → l.Q
  collars : ∀ᶠ s in 𝓝 0, Collar w u s
  links : ∀ᶠ p in 𝓝 0, Link u v f p
  smooth : ContDiffAt ℝ ∞ f 0

/-- Vacuum through the disk and converging to base outside the radius 0.7. -/
def Disk (base : Data) : Prop :=
  ∃ u : ℕ → Data, TendsCOn ∞ atTop u base {x | 0.7 < rad x} ∧
    ∀ i, Good univ (u i) ∧ u i =ᶠ[𝓝 0] δ ∧
      ∀ x, rad x < 2 → (u i).VacAt x

end

/-! ## Variation of the matching problem -/

variable {w : Data} {l : Line}

lemma flux {a c : l.Q} (h : NoMoments (l.tap a - beam 2 (l.tap c))) :
    ‖a‖ ≤ 0.5 * ‖c‖ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ] at h
  have h₁ := l.post a
  have h₂ := ((l.post c).beam (r := 2) (by norm_num)).smul (-1)
  rw [← load_eq_zero, load_add h₁ h₂, load_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  rw [← l.iso a, ← l.iso c, h]
  exact transfer _

namespace Kit
variable (k : Kit w l)

lemma ok : ∀ᶠ p in 𝓝 0,
    Link k.u k.v k.f p ∧ Collar w k.u p.2 :=
  k.links.and ((continuous_snd.tendsto 0).eventually k.collars)

lemma u0 : k.u 0 = δ := (k.collars.self_of_nhds.reset rfl).trans k.zero

lemma vf0 : k.v 0 = δ ∧ k.f 0 = 0 := by
  have h := k.links.self_of_nhds.reset (zero_mul _) rfl rfl
  exact ⟨h.1.trans k.u0, h.2⟩

/-- The link and output collar agree on the right; thus along any
variations conservation applies with compactly supported differences. The
residual jump must have derivative with zero load: in the jump formula
this says exactly that the derivative of `f` is the linear transfer of
the incoming charge (so in particular, no dependence on the outgoing one).
This calculation is only needed at the Euclidean parameter. -/
lemma derivative [Patch.API] : ‖fderiv ℝ k.f 0‖ ≤ 0.5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((norm_snd_le z.1).trans (norm_fst_le z)) (by norm_num))
  let p (t : ℝ) := t • z
  have p0 : p 0 = 0 := zero_smul _ _
  have cd : ContDiffAt ℝ ∞ p 0 := contDiffAt_id.smul contDiffAt_const
  have ok := (show Tendsto p (𝓝 0) (𝓝 0) from p0 ▸ cd.continuousAt.tendsto).eventually k.ok
  obtain ⟨hv, hu⟩ := ok.self_of_nhds
  apply flux
  refine noMoments_deriv (hv.toNice.comp cd).joint
    (hu.toNice.comp (f := Prod.snd ∘ p) cd.snd).joint
    ?_ ?_ ?_ (isCompact_rad_le 0.6) ?_ ?_
  · rw [comp_apply, p0, k.vf0.1]
  · simp only [comp_apply, p0, Prod.snd_zero, k.u0]
  · exact ok.mono fun _ h => ⟨h.1.toGood, h.2.toGood⟩
  · exact ok.mono fun _ h x hx => h.1.right x (not_le.mp hx)
  · intro x
    have dp : HasDerivAt p z 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const z
    have df : HasDerivAt (k.f ∘ p) (fderiv ℝ k.f 0 z) 0 := by
      apply HasFDerivAt.comp_hasDerivAt_of_eq 0 _ dp p0.symm
      exact (k.smooth.differentiableAt (by decide)).hasFDerivAt
    have dc (a : l.Q) : HasDerivAt (fun t : ℝ => t • a) a 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a
    have h₁ := (probe l.tap x).hasFDerivAt.comp_hasDerivAt 0 df
    have h₂ := (probe ((beam 2).comp l.tap) x).hasFDerivAt.comp_hasDerivAt 0 (dc z.1.2)
    exact (h₁.sub h₂).congr_of_eventuallyEq (ok.mono fun _ h => congrFun h.1.jump x)

end Kit

/-! ## Outward dyadic iteration, abstract version -/

section

open Metric
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]

/-- `P` is a realizability predicate for a radius and charge.
Advance from radius `r` to radius `s` if the charge update
`d ↦ f ((r, c), (s, d))` has been solved for a fixed point `d`.
Along doublings, zero is already a fixed point at zero incoming charge.
Contractivity then lets us iterate while keeping arbitrarily small emissions. -/
theorem orbit
    {P : ℝ × Q → Prop} {f : (ℝ × Q) × (ℝ × Q) → Q}
    (smooth : ContDiffAt ℝ ∞ f 0)
    (gain : ‖fderiv ℝ f 0‖ ≤ 0.5)
    (seed : P 0)
    (rule : ∀ᶠ p : (ℝ × Q) × (ℝ × Q) in 𝓝 0,
      (p.1.1 * 2 = p.2.1 → p.1.2 = 0 → p.2.2 = 0 → f p = 0) ∧
      (f p = p.2.2 → P p.1 → P p.2)) :
    ∀ᶠ R in 𝓝 0, ∃ c : ℕ → Q, Tendsto c atTop (𝓝 0) ∧ ∀ n, P (R, c n) := by
  let k : NNReal := ⟨0.75, by norm_num⟩
  have hk : k < 1 := show (0.75 : ℝ) < 1 by norm_num
  obtain ⟨U, hU, lip⟩ := (smooth.hasStrictFDerivAt (by decide)).exists_lipschitzOnWith_of_nnnorm_lt k
    (show ‖_‖ < 0.75 from lt_of_le_of_lt gain (by norm_num))
  obtain ⟨a, ha, ok⟩ := nhds_basis_closedBall.eventually_iff.mp (rule.and (eventually_mem_set.mpr hU))
  simp only [mem_closedBall, dist_zero_right] at ok

  have hit (n : ℕ) {R : ℝ} (small : ‖R‖ ≤ a) :
      ∃ d, ‖d‖ ≤ ‖R‖ / 2 ^ n ∧ P (R, d) := by
    induction n using Nat.strong_induction_on generalizing R with | h n ih =>
    let b := ‖R‖ / 2 ^ n
    have hb : 0 ≤ b := by unfold b; positivity
    have ba : b ≤ a := (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans small
    -- Advance from an input within b of the nominal, zero-charge
    -- input z. At n=0 start from the seed instead of radius R/2.
    let z : ℝ × Q := (R / 2, 0)
    have half : ‖R / 2‖ ≤ ‖R‖ := by simp
    have hz : ‖z‖ ≤ a := max_le (half.trans small) (by simpa [z] using ha.le)
    obtain ⟨x, hx, dx, px⟩ : ∃ x, ‖x‖ ≤ a ∧ dist x z ≤ b ∧ P x := by
      cases n with
      | zero => exact ⟨0, by simpa using ha.le, by simp [z, b, Prod.norm_def], seed⟩
      | succ n =>
        obtain ⟨c, bc, pc⟩ := ih n n.lt_succ_self (half.trans small)
        have hc : ‖c‖ ≤ b := by simpa [b, pow_succ', div_div] using bc
        exact ⟨_, max_le (half.trans small) (hc.trans ba), by simpa [z, Prod.dist_eq] using hc, pc⟩

    -- The charge update thus preserves radius b (compare with the
    -- update at z for candidate 0, where we already know the value 0).
    let S := closedBall (0 : Q) b
    have h0 : 0 ∈ S := mem_closedBall_self hb
    have ok' {y : ℝ × Q} {d} (hy : ‖y‖ ≤ a) (hd : d ∈ S) :=
      ok (x := (y, R, d)) (max_le hy (max_le small
        ((show ‖d‖ ≤ b by simpa [S, b] using hd).trans ba)))
    have reset := (ok' hz h0).1.1 (div_mul_cancel₀ R (by norm_num)) rfl rfl
    have maps : MapsTo (fun d => f (x, R, d)) S S := by
      intro d hd
      show dist _ 0 ≤ b
      rw [← reset]
      refine (lip.dist_le_mul _ (ok' hx hd).2 _ (ok' hz h0).2).trans ?_
      refine (mul_le_of_le_one_left dist_nonneg (show (k : ℝ) ≤ 1 from hk.le)).trans
        (max_le dx (max_le ?_ hd))
      simpa using hb
    have con : ContractingWith k (maps.restrict _ _ _) := by
      refine ⟨hk, LipschitzWith.of_dist_le_mul ?_⟩
      rintro ⟨c, hc⟩ ⟨d, hd⟩
      rw [Subtype.dist_eq, Subtype.dist_eq]
      simpa [Prod.dist_eq] using lip.dist_le_mul _ (ok' hx hc).2 _ (ok' hx hd).2
    obtain ⟨d, hd, fix, -⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete maps con h0 (edist_ne_top _ _)
    exact ⟨d, by simpa [S, b] using hd, (ok' hx hd).1.2 fix px⟩

  filter_upwards [closedBall_mem_nhds 0 ha] with R hR
  rw [mem_closedBall, dist_zero_right] at hR
  choose d h p using fun n => hit n hR
  exact ⟨d, squeeze_zero_norm h (tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)), p⟩

end

/-! ## Vacuum fillings -/

/-- Exact stitching: when one of two deformations vanishes locally,
the residual increments simply add. -/
lemma combine [SecondAPI] {u v d : Data} (hu : Good univ u) (hv : Good univ v)
    (h : ∀ x, u =ᶠ[𝓝 x] d ∨ v =ᶠ[𝓝 x] d) :
    Good univ (u - d + v) ∧ Res 0 (u - d + v) = Res 0 u - Res 0 d + Res 0 v := by
  have at_pt (x) : ContDiffAt ℝ ∞ (u - d + v) x ∧ (u - d + v : Data).ValidAt x ∧
      Res 0 (u - d + v) x = Res 0 u x - Res 0 d x + Res 0 v x := by
    rcases h x with e | e
    · have E : u - d + v =ᶠ[𝓝 x] v := e.mono fun y hy => by simp [hy]
      exact ⟨(contDiffOn_univ.mp hv.smooth).contDiffAt.congr_of_eventuallyEq E,
        (hv.valid x trivial).congr E.eq_of_nhds,
        by rw [res_congr _ E, res_congr _ e, sub_self, zero_add]⟩
    · have E : u - d + v =ᶠ[𝓝 x] u := e.mono fun y hy => by simp [hy]
      exact ⟨(contDiffOn_univ.mp hu.smooth).contDiffAt.congr_of_eventuallyEq E,
        (hu.valid x trivial).congr E.eq_of_nhds,
        by rw [res_congr _ E, res_congr _ e, sub_add_cancel]⟩
  exact ⟨⟨fun x _ => (at_pt x).1.contDiffWithinAt, fun x _ => (at_pt x).2.1⟩,
    funext fun x => (at_pt x).2.2⟩

namespace Kit
variable (k : Kit w l)

/-- A filled collar: flat at center, residual with tap removed (thus vacuum below 2). -/
def Filled (s : State l) : Prop :=
  Collar w k.u s ∧ ∃ u : Data, Good univ u ∧ Res 0 u = Res 0 (k.u s) + l.tap s.2 ∧
    u =ᶠ[𝓝 0] δ ∧ ∀ x, 0.7 < rad x → u x = k.u s x

lemma flat : k.Filled 0 :=
  ⟨k.collars.self_of_nhds, δ, good_euclidean _, by rw [Prod.snd_zero, map_zero, add_zero, k.u0],
    .rfl, fun x _ => congrFun k.u0.symm x⟩

/-- Zoom the old filling onto the inside of the solved link. -/
lemma advance [SecondAPI] {p : Param l} (h : Link k.u k.v k.f p)
    (ho : Collar w k.u p.2) (fix : k.f p = p.2.2) (fill : k.Filled p.1) :
    k.Filled p.2 := by
  obtain ⟨-, u, good, res, core, edge⟩ := fill
  have outer x (hx : 0.35 < rad x) : u.zoom 2 x = (k.u p.1).zoom 2 x :=
    zoom_congr (edge _ (by rw [rad_smul]; norm_num; linarith only [hx]))
  obtain ⟨g, r⟩ := combine (d := (k.u p.1).zoom 2) h.toGood (good_zoom good 2) (by
    intro x
    rcases lt_or_ge (rad x) 0.4 with hx | hx
    · exact .inl (((continuous_rad.tendsto x).eventually (gt_mem_nhds hx)).mono h.left)
    · have hx : 0.35 < rad x := lt_of_lt_of_le (by norm_num) hx
      exact .inr (((continuous_rad.tendsto x).eventually (lt_mem_nhds hx)).mono outer))
  refine ⟨ho, _, g, ?_, ?_, ?_⟩
  · rw [r, sub_eq_iff_eq_add.mp h.jump, fix, res_zoom, res_zoom, res, map_add]
    abel
  · have t : Tendsto (fun x : X => (2 : ℝ) • x) (𝓝 0) (𝓝 0) := by
      simpa only [Pi.smul_apply, smul_zero] using! (continuous_id'.const_smul (2 : ℝ)).tendsto (0 : X)
    filter_upwards [(continuous_rad.tendsto 0).eventually (gt_mem_nhds
      (show rad (0 : X) < 0.4 by rw [rad_zero]; norm_num)), t.eventually core] with x hx he
    rw [Pi.add_apply, Pi.sub_apply, h.left x hx, sub_self, zero_add]
    exact (zoom_congr he).trans (congrFun (euclid_zoom 2) x)
  · intro x hx
    rw [Pi.add_apply, Pi.sub_apply, outer x (lt_trans (by norm_num) hx), sub_add_cancel,
      h.right x (lt_trans (by norm_num) hx)]

include k in
theorem disk [Patch.API] [SecondAPI] :
    ∀ᶠ R in 𝓝 0, Disk (w.zoom R) := by
  have nearby : ∀ᶠ R in 𝓝 0, Collar w k.u (R, 0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually k.collars
  have path := orbit (P := k.Filled) k.smooth k.derivative k.flat
    (k.ok.mono fun p hp => ⟨fun he h₁ h₂ => (hp.1.reset he h₁ h₂).2, k.advance hp.1 hp.2⟩)
  filter_upwards [nearby, path] with R hR hp
  obtain ⟨c, t, fill⟩ := hp
  choose u good res core edge using fun i => (fill i).2
  refine ⟨u, ?_, fun i => ⟨good i, core i, fun x hx => ?_⟩⟩
  · intro x (hx : 0.7 < rad x)
    have uv : TendsCAt ∞ atTop (fun i => k.u (R, c i)) (k.u (R, 0)) x :=
      ((tendsCAt_const (tendsto_const_nhds.prodMk_nhds t)).prodMk tendsCAt_id).andThen
        (hR.joint x).tendsCAt
    refine uv.congr ?_ (.of_eq (hR.reset rfl))
    filter_upwards [tendsto_snd.eventually ((continuous_rad.tendsto x).eventually
      (lt_mem_nhds hx))] with y hy
    exact (edge _ _ hy).symm
  · apply (res_iff ((good i).valid x trivial)).mp
    rw [res i, Pi.add_apply, (fill i).1.bore _ hx, neg_add_cancel]

end Kit

end

/-!
## Constructing the dyadic splice kit

Two applications of the supported solver in smooth families: on a disk
to prepare collars carrying a prescribed charge, and on a narrow annulus to
set up their matching equation.
-/

section

variable {w : Data}

lemma collars [SecondAPI] [Ell.API] [Patch.API] [Change.API]
    (hw : w.SmoothVac) (zero : w.zoom 0 = δ) (l : Line) :
    ∃ u : State l → Data, ∀ᶠ s in 𝓝 0, Collar w u s := by
  let b (s : State l) := w.zoom s.1
  let f (s : State l) := -l.tap s.2
  have bc : ContDiff ℝ ∞ (uncurry b) := by
    have c := hw.cd.comp (show ContDiff ℝ ∞ (fun z : State l × X => z.1.1 • z.2) from
      contDiff_fst.fst.smul contDiff_snd)
    exact c.fst.prodMk (contDiff_fst.fst.smul c.snd)
  have fc : ContDiff ℝ ∞ (uncurry f) :=
    ((smooth_pack l.post).comp (contDiff_fst.snd.prodMk contDiff_snd)).neg
  have reset {s : State l} (hz : s.2 = 0) : f s = Res 0 (b s) := by
    simp [f, hz, b, res_vacuum (hw.zoom _)]
  obtain ⟨u, hu⟩ := prescribe (u := b) (r := f) zero (reset (s := 0) rfl)
    (.of_forall fun _ => ⟨base_good (hw.zoom _) _, fun _ => bc.contDiffAt⟩)
    (.of_forall fun _ _ => fc.contDiffAt)
  exact ⟨u, hu.mono fun _ h => ⟨h.1,
    fun hz => h.2.2 (fun _ _ => congrFun (reset hz).symm _),
    fun _ hx => h.2.1 hx⟩⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Nice.mix {u v : E → Data} {p : E} {U T : Set X} {φ : X → ℝ}
    (m : Mask U T φ) (hu : Nice u p) (hv : Nice v p) :
    Nice (fun q => Insert.mix φ (u q) (v q)) p where
  smooth := (m.cd.contDiffOn.smul hu.smooth).add
    ((contDiffOn_const.sub m.cd.contDiffOn).smul hv.smooth)
  valid _ h := valid_mix (m.range _) (hu.valid _ h) (hv.valid _ h)
  joint x := ((m.cd.comp contDiff_snd).contDiffAt.smul (hu.joint x)).add
    ((contDiffAt_const.sub (m.cd.comp contDiff_snd).contDiffAt).smul (hv.joint x))

variable [Change.API]

lemma solve_link [SecondAPI] [Ell.API] [Patch.API] [FiniteDimensional ℝ E]
    (l : Line) {u : E → Data} {r : E → Source}
    (z : u 0 = δ) (rz : r 0 = Res 0 (u 0))
    (hu : ∀ᶠ p in 𝓝 0, Nice u p) (hr : ∀ᶠ p in 𝓝 0, SmoothSource r p)
    (eq : ∀ᶠ p in 𝓝 0, EqOn (r p) (Res 0 (u p)) SpliceZoneᶜ) :
    ∃ (v : E → Data) (q : E → l.Q),
      ContDiffAt ℝ ∞ q 0 ∧ ∀ᶠ p in 𝓝 0,
        Nice v p ∧ EqOn (v p) (u p) SpliceZoneᶜ ∧
        (r p = Res 0 (u p) → v p = u p ∧ q p = 0) ∧
        Res 0 (v p) = l.tap (q p) + r p := by
  classical
  have det := l.detect; rw [← z] at det
  have reg : Patch.Region SpliceZone := Patch.API.shell (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := solve_target reg det rz hu hr eq
  let q p := invFun l.tap (Res 0 (v p) - r p)
  have read : ∀ᶠ p in 𝓝 0, l.tap (q p) = Res 0 (v p) - r p := by
    exact hv.mono fun _ h => invFun_eq h.2.2.2
  have good := hv.mono fun _ h => h.1
  refine ⟨v, q, l.smooth_read (fun x => ?_), ?_⟩
  · have h := ((smooth_res good).self_of_nhds x).sub (hr.self_of_nhds x)
    exact (h.comp (f := fun p => (p, x)) 0 (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq
      (read.mono fun _ e => congrFun e x)
  · filter_upwards [hv, read] with p h e
    refine ⟨h.1, h.2.1, fun he => ?_, by rw [e, sub_add_cancel]⟩
    have eq := h.2.2.1 he
    exact ⟨eq, l.tap_inj (by rw [e, eq, he, sub_self, map_zero])⟩

end

variable [Patch.API] [Ell.API] [Change.API] [SecondAPI]

theorem kit (vac : w.SmoothVac) (zero : w.zoom 0 = δ) (l : Line) :
    Nonempty (Kit w l) := by
  obtain ⟨u, hu⟩ := collars vac zero l
  obtain ⟨φ, m⟩ := radial_mask (show (0.4 : ℝ) < 0.6 by norm_num)
  have cols : ∀ᶠ p : Param l in 𝓝 0, Collar w u p.1 ∧ Collar w u p.2 :=
    ((continuous_fst.tendsto 0).eventually hu).and ((continuous_snd.tendsto 0).eventually hu)

  let a (p : Param l) := (u p.1).zoom 2
  let b (p : Param l) := u p.2
  let d p := mix φ (a p) (b p)

  have nb : ∀ᶠ p in 𝓝 0, Nice b p :=
    cols.mono fun _ h => h.2.toNice.comp contDiffAt_snd
  have nd : ∀ᶠ p in 𝓝 0, Nice d p :=
    (cols.and nb).mono fun _ h => Nice.mix m ((h.1.1.toNice.comp contDiffAt_fst).zoom 2) h.2

  -- Target: keep the outside residual of b (and modulo local
  -- columns, its whole residual); inherit the tap residual of a on
  -- the inside. Thus already matched off the splicing annulus.
  let r p := Res 0 (b p) - beam 2 (l.tap p.1.2)

  have jr : ∀ᶠ p in 𝓝 0, SmoothSource r p := by
    filter_upwards [smooth_res nb] with p hp x
    have ii := ((smooth_pack l.post).comp
      (show ContDiff ℝ ∞ (fun z : Param l × X => (z.1.1.2, (2 : ℝ) • z.2)) from
        contDiff_fst.fst.snd.prodMk (contDiff_snd.const_smul _)))
    exact (hp x).sub (ii.contDiffAt.const_smul ((2 : ℝ)^2))

  have reset : ∀ᶠ p : Param l in 𝓝 0,
      p.1.1 * 2 = p.2.1 → p.1.2 = 0 → p.2.2 = 0 → d p = b p ∧ r p = Res 0 (d p) := by
    filter_upwards [cols] with p hp he h₁ h₂
    have ab : a p = b p := by
      unfold a b
      rw [hp.1.reset h₁, hp.2.reset h₂, zoom_zoom, he]
    have db : d p = b p := by unfold d; rw [ab, mix_same]
    refine ⟨db, ?_⟩
    unfold r
    rw [h₁, db, map_zero, map_zero, sub_zero]
  obtain ⟨z, rz⟩ := reset.self_of_nhds (zero_mul _) rfl rfl
  have dz : d 0 = δ := z.trans ((hu.self_of_nhds.reset rfl).trans zero)

  have match_off : ∀ᶠ p in 𝓝 0, EqOn (r p) (Res 0 (d p)) SpliceZoneᶜ := by
    filter_upwards [cols] with p h x hx
    change Res 0 (b p) x - beam 2 (l.tap _) x = _
    rcases lt_or_ge (rad x) 0.4 with hx' | hx'
    · have e : d p =ᶠ[𝓝 x] a p := m.left_eq hx'.not_gt
      have hx2 : rad ((2 : ℝ) • x) < 2 := by
        rw [rad_smul, abs_of_pos (by norm_num)]
        linarith only [hx']
      rw [res_congr _ e]
      unfold a b
      rw [h.2.bore _ (lt_trans hx' (by norm_num)), l.tap_zero _ hx,
        res_zoom, beam_apply, beam_apply, h.1.bore _ hx2, neg_zero, zero_sub, smul_neg]
    · have hx : 0.6 < rad x := lt_of_not_ge fun g => hx ⟨hx', g⟩
      have e : d p =ᶠ[𝓝 x] b p := m.right_eq hx.not_gt
      have hx2 : (2 : ℝ) • x ∉ SpliceZone := fun h =>
        (show 0.6 < rad ((2 : ℝ) • x) by
          rw [rad_smul, abs_of_pos (by norm_num)]; linarith only [hx]).not_ge h.2
      rw [res_congr _ e, beam_apply, l.tap_zero _ hx2, smul_zero, sub_zero]

  obtain ⟨v, q, sm, solved⟩ := solve_link l dz rz nd jr match_off
  refine ⟨⟨zero, u, v, q, hu, ?_, sm⟩⟩
  filter_upwards [solved, reset] with p hp r₀
  obtain ⟨good, agree, noop, res⟩ := hp
  refine ⟨good, fun x hx => ?_, fun x hx => ?_, fun he h₁ h₂ => ?_, ?_⟩
  · refine (agree (show x ∉ SpliceZone from fun h => hx.not_ge h.1)).trans ?_
    exact (m.left_eq hx.not_gt).eq_of_nhds
  · refine (agree (show x ∉ SpliceZone from fun h => hx.not_ge h.2)).trans ?_
    exact (m.right_eq hx.not_gt).eq_of_nhds
  · obtain ⟨db, match_p⟩ := r₀ he h₁ h₂
    obtain ⟨e, hq⟩ := noop match_p
    exact ⟨e.trans db, hq⟩
  · rw [res]
    unfold r b
    abel

theorem flatten_disk (vac : w.SmoothVac) (zero : w.zoom 0 = δ) :
    ∀ᶠ R in 𝓝 0, Disk (w.zoom R) := by
  obtain ⟨l⟩ := line
  obtain ⟨k⟩ := kit vac zero l
  exact k.disk

end

/-!
## Flattening at a point inside a repairable annulus

Normalize the metric at the center, install the disk at small scale,
and absorb its arbitrarily small final error into the annulus.
-/

section

open scoped _root_.Matrix

variable {w : Data} {c : X} {a b : ℝ}

lemma spd : IsPreconnected {g : M | g.PosDef} := by
  apply Convex.isPreconnected
  intro g (hg : g.PosDef) h (hh : h.PosDef) α β ha hb hab
  rcases ha.eq_or_lt with e|ha
  · subst α; rw [zero_add] at hab; subst β; simpa
  rcases hb.eq_or_lt with e|hb
  · subst β; rw [add_zero] at hab; subst α; simpa
  exact (hg.smul ha).add (hh.smul hb)

/-- Small prescribed frames are realized by changing coordinates locally. -/
lemma local_frame (B : Ball) :
    ∀ᶠ p : M in 𝓝 1, ∃ f : X → X,
      ContDiff ℝ ∞ f ∧ f B.c = B.c ∧ jacmat f B.c = p ∧
      (∀ x, (jacmat f x).det ≠ 0) ∧
      (∀ x ∉ B.disk, f =ᶠ[𝓝 x] id) := by
  obtain ⟨φ, m⟩ := Mask.exists_mask B.isOpen_disk
    (isClosed_singleton : IsClosed {B.c}).isOpen_compl
    (fun _ => or_iff_not_imp_left.mpr fun h he => h (by rw [mem_singleton_iff.mp he]; exact B.center_mem))

  let f (p : M) (x : X) := φ x • (p *ᵥ (x - B.c) + B.c) + (1 - φ x) • x
  have fi : f 1 = id := by
    funext x
    dsimp only [f, id_eq]
    rw [Matrix.one_mulVec, sub_add_cancel, ← add_smul, add_sub_cancel, one_smul]
  have cd : ContDiff ℝ ∞ (uncurry f) :=
    ((m.cd.comp contDiff_snd).smul ((contDiff_fst.matrix_mulVec (contDiff_snd.sub contDiff_const)).add
      contDiff_const)).add ((contDiff_const.sub (m.cd.comp contDiff_snd)).smul contDiff_snd)

  have j : Continuous (fun z : M × X => (jacmat (f z.1) z.2).det) := by
    clear fi
    revert cd
    generalize f = g
    intro cd
    have der : ContDiff ℝ ∞ (fun z : M × X => fderiv ℝ (g z.1) z.2) :=
      ContDiff.fderiv (f := fun z : M × X => g z.1) (cd.comp (contDiff_fst.fst.prodMk contDiff_snd))
        contDiff_snd (by simp)
    exact ((matCL 3 3).symm.contDiff.comp der).matrix_det.continuous

  have small : ∀ᶠ p in 𝓝 1, ∀ x ∈ B.closed, (jacmat (f p) x).det ≠ 0 :=
    B.compact_closed.eventually_forall_of_forall_eventually
      fun _ _ => j.continuousAt.eventually_ne (by simp [fi, jacmat_id])
  filter_upwards [small] with p hp
  have center : f p =ᶠ[𝓝 B.c] (fun x => p *ᵥ (x - B.c) + B.c) :=
    (m.one _ (by simp)).mono fun x (h : φ x = 1) => by simp [f, h]
  have edge (x) (hx : x ∉ B.disk) : f p =ᶠ[𝓝 x] id :=
    (m.zero _ hx).mono fun y (h : φ y = 0) => by simp [f, h]
  refine ⟨f p, cd.comp (contDiff_const.prodMk contDiff_id), by simpa using center.eq_of_nhds,
    ?_, fun x => ?_, edge⟩
  · apply (matCL 3 3).injective
    rw [matCL_jacmat, center.fderiv_eq, fderiv_add_const]
    change fderiv ℝ (fun x => matCL 3 3 p (x - B.c)) B.c = _
    rw [fderiv_comp_sub, ContinuousLinearMap.fderiv]
  · by_cases hx : x ∈ B.disk
    · exact hp x (B.disk_sub hx)
    · rw [(edge x hx).jacmat_eq, jacmat_id, Matrix.det_one]
      exact one_ne_zero

variable [CurvatureAPI]

lemma back {d : Data} {x : X} {f : X → X}
    (g : Good univ d) (vac : d.VacAt (f x)) (cf : ContDiff ℝ ∞ f)
    (det : (jacmat f x).det ≠ 0) :
    (d.pullback f).VacAt x :=
  vac.pullback ((contDiffOn_univ.mp g.smooth).contDiffAt.of_le (by decide))
    (.of_forall fun y => g.valid y trivial) (cf.contDiffAt.of_le (by decide)) det

lemma normalize (B : Ball) (hw : w.SmoothVac) :
    ∃ u : Data, u.SmoothVac ∧ EqOn u w B.diskᶜ ∧ u.h B.c = 1 := by
  let Hit (g : M) := ∃ u : Data, u.SmoothVac ∧ EqOn u w B.diskᶜ ∧ u.h B.c = g

  have move : ∀ᶠ p in 𝓝 1, ∀ g, Hit g → Hit (pull g p) := by
    filter_upwards [local_frame B] with p hp
    obtain ⟨f, cf, fix, jac, det, edge⟩ := hp
    rintro _ ⟨u, hu, eq, rfl⟩
    refine ⟨_, ⟨contDiff_iff_contDiffAt.mpr fun _ =>
      Data.contDiffAt_pullback hu.cd.contDiffAt (cf.contDiffAt.of_le (by simp)),
      fun x => back (base_good hu _) (hu.vac _) cf (det x)⟩, ?_, ?_⟩
    · intro x hx
      have e := edge x hx
      rw [← eq hx]
      change (pull _ _, pull _ _) = _
      rw [e.eq_of_nhds, e.jacmat_eq, jacmat_id, pull_one, pull_one]
      rfl
    · change pull _ _ = _
      rw [fix, jac]

  -- The near-identity moves already reach the entire positive cone.
  let P := {g : M | g.PosDef}
  let L (g h : M) := (cholesky g)⁻¹ * cholesky h
  have chol {g : M} (hg : g ∈ P) : pull 1 (cholesky g) = g := by
    simpa [pull] using cholesky_spec hg
  have change {g h : M} (hg : g ∈ P) (hh : h ∈ P) : pull g (L g h) = h := by
    calc
      pull g (L g h) = pull 1 (cholesky g * L g h) := by rw [pull_mul 1, chol hg]
      _ = h := by
        unfold L
        rw [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_cholesky hg), one_mul, chol hh]

  refine spd.induction₂' (fun g h => Hit g → Hit h) ?_
    (fun _ _ _ _ _ _ a b => b ∘ a) (hw.vac B.c).pos Matrix.PosDef.one ⟨w, hw, eqOn_refl _ _, rfl⟩
  intro g hg
  have cd := contDiffAt_cholesky (k := ∞) hg
  have e : L g g = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_cholesky hg)
  have t : Tendsto (L g) (𝓝[P] g) (𝓝 1) := by
    rw [← e]
    exact (contDiffAt_const.matrix_mul cd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t' : Tendsto (fun h => L h g) (𝓝[P] g) (𝓝 1) := by
    rw [← e]
    have ci := cd.matrix_inv (det_cholesky_pos hg).ne'
    exact (ci.matrix_mul contDiffAt_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

  filter_upwards [self_mem_nhdsWithin, t.eventually move, t'.eventually move] with h hh u v
  exact ⟨change hg hh ▸ u g, change hh hg ▸ v h⟩

def shift (c : X) (u : Data) : Data := fun x => u (x - c)

omit [CurvatureAPI] in
lemma shift_good (c) {u : Data} (h : Good univ u) : Good univ (shift c u) :=
  ⟨((contDiffOn_univ.mp h.smooth).comp (contDiff_id.sub contDiff_const)).contDiffOn,
    fun x _ => ⟨(h.valid (x - c) trivial).pos, (h.valid (x - c) trivial).symm⟩⟩

lemma shift_vac {u : Data} {x : X} (h : Good univ u) (v : u.VacAt (x - c)) :
    (shift c u).VacAt x := by
  let f (x : X) := x - c
  have j (y) : jacmat f y = 1 := by
    rw [← jacmat_id (z := y)]
    apply (matCL 3 3).injective
    rw [matCL_jacmat, matCL_jacmat]
    exact fderiv_sub_const ..
  have e : shift c u = u.pullback f := by
    funext y
    change _ = (pull _ _, pull _ _)
    rw [j, pull_one, pull_one]
    rfl
  rw [e]
  exact back h v (contDiff_id.sub contDiff_const) (by rw [j, Matrix.det_one]; exact one_ne_zero)

variable [Patch.API] [Ell.API] [Change.API] [SecondAPI]

lemma install (ha : 0 < a) (hab : a < b) (hw : w.SmoothVac)
    (wit : Witness w (shell c a b)) (hn : w.h c = 1) :
    ∃ z : Data, z.SmoothVac ∧ EqOn z w {x | b < rad (x - c)} ∧ z =ᶠ[𝓝 c] δ := by
  let base := shift (-c) w
  have vac : base.SmoothVac :=
    ⟨contDiffOn_univ.mp (shift_good _ (base_good hw _)).smooth,
      fun x => shift_vac (base_good hw _) (hw.vac _)⟩
  have zero : base.zoom 0 = δ := by
    funext x
    change (w.h ((0 : ℝ) • x - -c), (0 : ℝ) • _) = (1, 0)
    simp [hn]
  have ok : ∀ᶠ R in 𝓝[>] 0, Disk (base.zoom R) ∧ R < a :=
    ((flatten_disk vac zero).and (gt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  obtain ⟨R, pos, ⟨u, tu, hu⟩, ra⟩ := (pos.and ok).exists

  let unscale (d : Data) := shift c (d.zoom R⁻¹)
  have flat : unscale δ = δ := by
    unfold unscale; rw [euclid_zoom]; rfl
  have ret : unscale (base.zoom R) = w := by
    unfold unscale; rw [zoom_zoom, mul_inv_cancel₀ pos.ne']
    funext x
    simp [shift, Data.zoom, Data.h, Data.k, base]

  let y (x : X) := R⁻¹ • (x - c)
  let U := {x | 0.7 < rad (y x)}
  let v i := unscale (u i)
  have cy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have ry (x) : rad (y x) = rad (x - c) / R := by
    rw [div_eq_inv_mul]
    unfold y; rw [rad_smul, abs_of_pos (inv_pos.mpr pos)]

  have tv : TendsCOn ∞ atTop v w U := by
    rw [← ret]
    intro x hx
    have t := cy.contDiffAt.tendsCAt.andThen (tu (y x) hx)
    exact t.fst.prodMk (tendsCAt_fixed.smul t.snd)

  have prep i : SmoothVacOn (inside c (R*2)) (v i) := by
    have g := good_zoom (hu i).1 R⁻¹
    refine ⟨(shift_good _ g).smooth.mono (subset_univ _), fun x hx =>
      shift_vac g ((hu i).2.2 (y x) ?_).zoom⟩
    rw [ry, div_lt_iff₀ pos, mul_comm]
    exact hx

  let D := shell c R b
  have op : IsOpen U := isOpen_lt continuous_const (continuous_rad.comp cy.continuous)
  have sub : D ⊆ U := by
    intro x hx
    change 0.7 < rad (y x)
    rw [ry]; apply (lt_div_iff₀ pos).mpr
    exact lt_of_lt_of_le (by linarith only [pos]) hx.1
  have wit : Witness w D := wit.mono fun _ hx => ⟨ra.le.trans hx.1, hx.2⟩
  obtain ⟨z⟩ := zipper pos (ra.trans hab) (show R < R*2 by linarith only [pos]) hw wit op sub
  obtain ⟨hit, -⟩ := z.ready (.of_forall prep) (.of_forall fun _ => hw.on _)
    (fun x hx => tv x hx.1) (fun _ _ => hw.cd.contDiffAt.tendsCAt)
  obtain ⟨i, hi⟩ := hit.exists
  obtain ⟨vac, inner, outer⟩ := z.fits hi
  refine ⟨_, vac, outer, ?_⟩
  have tc : Tendsto y (𝓝 c) (𝓝 0) := by simpa [y] using cy.continuous.tendsto c
  have hc : c ∈ inside c R := by change rad _ < R; simpa
  filter_upwards [(open_inside ..).mem_nhds hc, tc.eventually (hu i).2.1] with x hx he
  rw [inner hx, ← flat]
  exact zoom_congr he

public theorem provider : FlattenAPI where
  flatten {w c a b} ha hab hw wit := by
    obtain ⟨u, hu, eq, norm⟩ := normalize ⟨c, a, ha⟩ hw
    have wit' : Witness u (shell c a b) := wit.congr fun _ hx =>
      (eq (not_lt.mpr hx.1)).symm
    obtain ⟨z, hz, edge, flat⟩ := install ha hab hu wit' norm
    exact ⟨z, hz, fun _ hx => (edge hx).trans (eq (not_lt.mpr (hab.trans hx).le)), flat⟩

end

end Joint.Insert.Flatten
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Insert.Flatten.provider
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
