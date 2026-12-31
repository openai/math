module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorEllTransportVolterra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Group.Integral

/-!
# Smooth transport formulas

Average Killing transport packets on bundles of slightly diverging paths. The
formulas solve a covariant divergence equation, with a residual force at the far
end of the paths. We keep formulas free of derivatives on the source, including
at small path times, using integration by parts in the ray parameter.

Roadmap and notation:

* A ray bundle moves points `x` to `y=x+shift(t,z)`, speed `u=vel(t,z)`. Kernels are
  smooth functions of `(t,x,z)`. Operations: `feed` multiplies by a scalar
  source `f(x)`; `push` writes the kernel at current point y instead of initial
  point x; `slice` averages in z at fixed y; `total` also in t.
* `act P Q` = P + ∑ Qᵢ∂ᵢ. Acting on the y-variable after averaging corresponds
  to acting in z on kernels, at fixed x, before averaging (`applyK`).
* A `packet` a is evolved along trajectories; its flux is u ⊗ a. With evolution
  ∂ₜa = −L(y)(u ⊗ a), the total flux w satisfies
  `(div + L)w = slice₀(a) − slice₁(a)` by the fundamental theorem of calculus.
* A `Scheme` compatible with L converts a flux into a stress by a homogeneous
  first order operator S∂. It parses packets into forces by a first order
  operator P + Q∂. `balance` = taking divergence (with lower order term G)
  of the stress is the same as parsing (div + L) of the flux.
* We start the packet in a special subspace invisible to both S and Q, so that
  the derivatives fall on expressions divisible by t, keeping transformed kernels
  smooth up to t = 0.
* `Scheme.solve` is the resulting divergence formula. The stress and terminal
  force are given by averages of kernels against f(x), no derivatives on f.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pump

set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff unitInterval
open scoped FastInstances FastInstances.Normed

open SmoothBranching.Extensions

variable {n : ℕ}
variable {E B F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev RayPoint (n : ℕ) := ℝ × V n × V n

def dz (i : Fin n) (A : RayPoint n → E) : RayPoint n → E :=
  fun p => pd i (fun z => A (p.1, p.2.1, z)) p.2.2

structure Ray (n : ℕ) where
  ζ : ℝ → V n
  smooth : ContDiff ℝ ∞ ζ
  zero : ζ 0 = 0
  width : ℝ
  pos : 0 < width

def Ray.shift (r : Ray n) (t : ℝ) (z : V n) := r.ζ t + (t * r.width) • z

def Ray.vel (r : Ray n) (t : ℝ) (z : V n) := deriv r.ζ t + r.width • z

@[fun_prop]
lemma Ray.cd_shift (r : Ray n) :
    ContDiff ℝ ∞ (Function.uncurry r.shift) :=
  (r.smooth.comp contDiff_fst).add ((contDiff_fst.mul contDiff_const).smul contDiff_snd)

@[fun_prop]
lemma Ray.cd_vel (r : Ray n) :
    ContDiff ℝ ∞ (Function.uncurry r.vel) :=
  ((ContDiff.deriv' r.smooth).comp contDiff_fst).add (by fun_prop)

lemma Ray.hasDeriv (r : Ray n) (t : ℝ) (z : V n) :
    HasDerivAt (r.shift · z) (r.vel t z) t := by
  have h : HasDerivAt (· * r.width) r.width t := by
    simpa using (hasDerivAt_id' t).mul_const r.width
  exact ((r.smooth.differentiable (by simp)) t).hasDerivAt.add (h.smul_const z)

def Small (A : RayPoint n → E) : Prop :=
  ∀ t x z, 1 / 2 < ‖z‖ → A (t, x, z) = 0

lemma Small.dz {A : RayPoint n → E} (h : Small A) (i : Fin n) : Small (dz i A) := by
  intro t x z hz
  have he : (fun w => A (t, x, w)) =ᶠ[𝓝 z] 0 :=
    (continuous_norm.continuousAt.eventually (eventually_gt_nhds hz)).mono fun {w} => h t x w
  exact he.pd_eq.trans pd_zero

lemma cd_dz {A : RayPoint n → E} (h : ContDiff ℝ ∞ A) (i : Fin n) : ContDiff ℝ ∞ (dz i A) :=
  ContDiff.fderiv_apply (m := ∞) (h.comp (by fun_prop)) (by fun_prop) contDiff_const le_rfl

def box (n : ℕ) := closedBall (0 : V n) 1

lemma compact (n : ℕ) : IsCompact (box n) := isCompact_closedBall ..

namespace Ray

variable (r : Ray n)

def push (A : RayPoint n → E) : RayPoint n → E :=
  fun p => A (p.1, p.2.1 - r.shift p.1 p.2.2, p.2.2)

def slice (A : RayPoint n → E) (t : ℝ) (y : V n) : E :=
  ∫ z in box n, r.push A (t, y, z)

def total (A : RayPoint n → E) (y : V n) : E :=
  ∫ t in I, r.slice A t y

variable {A : RayPoint n → E}

lemma cd_push (hc : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (r.push A) := by
  unfold push
  fun_prop

lemma cd_slice (hc : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (Function.uncurry (r.slice A)) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact (compact n)
    (fun _ _ => ((r.cd_push hc).comp (by fun_prop)).contDiffAt) (by simp)

lemma cd_slice' (hc : ContDiff ℝ ∞ A) (t : ℝ) : ContDiff ℝ ∞ (r.slice A t) :=
  (r.cd_slice hc).comp (contDiff_const.prodMk contDiff_id)

lemma cd_total (hc : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (r.total A) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_setIntegral_compact isCompact_Icc
    (fun _ _ => ((r.cd_slice hc).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt) (by simp)

lemma shifted (hs : Small A) (t : ℝ) (y h : V n) (hh : ‖h‖ < 1 / 2) :
    r.slice A t (y + (t * r.width) • h) =
      ∫ z in box n, A (t, y - r.shift t z, z + h) := by
  have hp : ∀ z, y + (t * r.width) • h - r.shift t (z + h) = y - r.shift t z := by
    intro z
    rw [shift, shift, smul_add]
    abel
  unfold slice push
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← integral_add_right_eq_self _ h]
  · simp only [hp]
  · intro z hz
    have hl : 1 < ‖z‖ := by simpa [box] using hz
    have he := norm_add_le (z + h) (-h)
    rw [add_neg_cancel_right, norm_neg] at he
    exact hs _ _ _ (by linarith)
  · intro z hz
    have hl : 1 < ‖z‖ := by simpa [box] using hz
    exact hs _ _ _ (by linarith)

/-- Integration by parts in the ray parameter, differentiating at fixed initial point.
The formula works even at the apparent singular time 0. -/
lemma pd_slice (hc : ContDiff ℝ ∞ A) (hs : Small A) (t : ℝ) (i : Fin n) (y : V n) :
    (t * r.width) • pd i (r.slice A t) y = r.slice (dz i A) t y := by
  let g (h : V n) := y + (t * r.width) • h
  let f (h z : V n) := A (t, y - r.shift t z, z + h)
  have cf : ContDiff ℝ ∞ (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have eq : r.slice A t ∘ g =ᶠ[𝓝 0] fun h => ∫ z in box n, f h z :=
    ((continuousAt_id.norm).eventually (eventually_lt_nhds (by norm_num))).mono
      fun h => r.shifted hs t y h
  have hg : g 0 = y := by simp [g]
  have dp : pd i g 0 = (t * r.width) • Pi.single i 1 := by
    unfold g
    rw [pd_const_add, pd_fun_const_smul]
    exact congrArg _ pd_id
  have h := eq.pd_eq (i := i)
  rw [pd_comp ((r.cd_slice' hc t).differentiable (by simp) _) (by unfold g; fun_prop),
    hg, dp, map_smul, pd_setIntegral_compact (compact n)
      (fun _ _ => (cf.of_le (by simp)).contDiffAt)] at h
  refine h.trans ?_
  unfold slice
  congr 1
  ext z
  let b w := A (t, y - r.shift t z, w)
  change pd i (fun h => b (z + h)) 0 = pd i b z
  rw [pd, fderiv_comp_add_left, add_zero]; rfl

end Ray

def feed (A : RayPoint n → E) (f : V n → ℝ) (p : RayPoint n) :=
  f p.2.1 • A p

lemma cd_feed {A : RayPoint n → E} {f : V n → ℝ}
    (ha : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (feed A f) := by
  unfold feed
  fun_prop

lemma Small.feed {A : RayPoint n → E} (h : Small A) (f) : Small (feed A f) := by
  intro t x z hz
  rw [Pump.feed, h t x z hz, smul_zero]

lemma dz_feed (A : RayPoint n → E) (i) (f) (p) :
    dz i (feed A f) p = feed (dz i A) f p :=
  pd_fun_const_smul (f := fun z => A (p.1, p.2.1, z))
    (i := i) (x := p.2.2) (f p.2.1)

variable (P : E →L[ℝ] F) (Q : Fin n → E →L[ℝ] F)

def act (u : V n → E) (y : V n) :=
  P (u y) + ∑ i, Q i (pd i u y)

lemma act_sub {u v : V n → E} {y}
    (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    act P Q (u - v) y = act P Q u y - act P Q v y := by
  simp only [act, Pi.sub_apply, pd_sub hu hv, map_sub, Finset.sum_sub_distrib]
  abel

section

variable [MeasurableSpace B] [OpensMeasurableSpace B] [CompleteSpace E] [CompleteSpace F]
  {μ : Measure B} [IsFiniteMeasureOnCompacts μ] {K : Set B}

omit [NormedSpace ℝ B] in
private lemma collect (hK : IsCompact K)
    {a : B → E} {g : Fin n → B → E} (ha : Continuous a) (hg : ∀ i, Continuous (g i)) :
    P (∫ z in K, a z ∂μ) + ∑ i, Q i (∫ z in K, g i z ∂μ) =
      ∫ z in K, P (a z) + ∑ i, Q i (g i z) ∂μ := by
  have h (i : Fin n) : Continuous fun z => Q i (g i z) := (Q i).continuous.comp (hg i)
  rw [integral_add, integral_finsetSum,
    P.integral_comp_comm (ha.continuousOn.integrableOn_compact hK)]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => ((Q i).integral_comp_comm
      ((hg i).continuousOn.integrableOn_compact hK)).symm
  · exact fun i _ => (h i).continuousOn.integrableOn_compact hK
  · exact (P.continuous.comp ha).continuousOn.integrableOn_compact hK
  · exact (continuous_finsetSum _ fun i _ => h i).continuousOn.integrableOn_compact hK

lemma act_integral (hK : IsCompact K) {f : V n → B → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (y) :
    act P Q (fun x => ∫ z in K, f x z ∂μ) y =
      ∫ z in K, act P Q (fun x => f x z) y ∂μ := by
  have hg (i : Fin n) : Continuous (fun z => pd i (fun x => f x z) y) := by
    refine ContDiff.continuous (𝕜 := ℝ) (n := ∞) ?_
    exact ContDiff.fderiv_apply (m := ∞)
      (hf.comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const contDiff_const le_rfl
  unfold act
  simp only [pd_setIntegral_compact hK (fun _ _ => (hf.of_le (by simp)).contDiffAt)]
  exact collect P Q hK (hf.continuous.comp (continuous_const.prodMk continuous_id)) hg

end

namespace Ray
variable (r : Ray n)

/-- Transform kernel for a first order operation, using the tail `D` obtained by
removing the initial contribution and dividing by t. -/
def applyK (A D : RayPoint n → E) : RayPoint n → F :=
  fun p => P (A p) + ∑ i, Q i (r.width⁻¹ • dz i D p)

variable {A D : RayPoint n → E}

lemma cd_applyK (ha : ContDiff ℝ ∞ A) (hd : ContDiff ℝ ∞ D) :
    ContDiff ℝ ∞ (r.applyK P Q A D) := by
  have := cd_dz hd
  unfold applyK
  fun_prop

lemma small_applyK (ha : Small A) (hd : Small D) : Small (r.applyK P Q A D) := by
  intro t x z hz
  simp [applyK, ha t x z hz, fun i => hd.dz i t x z hz]

lemma applyK_feed (A D : RayPoint n → E) (f) :
    r.applyK P Q (feed A f) (feed D f) = feed (r.applyK P Q A D) f := by
  ext p
  simp only [applyK, dz_feed]
  simp only [feed, applyK, map_smul, smul_add, Finset.smul_sum]
  simp_rw [smul_comm r.width⁻¹ (f p.2.1)]

lemma cd_z (ha : ContDiff ℝ ∞ A) (t y) :
    ContDiff ℝ ∞ (fun z => r.push A (t, y, z)) :=
  (r.cd_push ha).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

variable [CompleteSpace E] [CompleteSpace F]

private lemma act_slice (ha : ContDiff ℝ ∞ A) (hd : ContDiff ℝ ∞ D) (hs : Small D)
    (he : ∀ i p, Q i (A p) = p.1 • Q i (D p)) (t y) :
    act P Q (r.slice A t) y = r.slice (r.applyK P Q A D) t y := by
  have h (i : Fin n) : (fun x => Q i (r.slice A t x)) =
      fun x => t • Q i (r.slice D t x) := by
    ext x
    unfold slice
    rw [← (Q i).integral_comp_comm, ← (Q i).integral_comp_comm,
      ← integral_smul]
    · exact integral_congr_ae (.of_forall fun _ => he _ _)
    · exact (r.cd_z hd ..).continuous.continuousOn.integrableOn_compact (compact n)
    · exact (r.cd_z ha ..).continuous.continuousOn.integrableOn_compact (compact n)
  unfold act
  refine Eq.trans ?_ (collect P Q (compact n) (r.cd_z ha t y).continuous
    (g := fun i z => r.width⁻¹ • r.push (dz i D) (t, y, z))
    (fun i => continuous_const.smul (r.cd_z (cd_dz hd i) t y).continuous))
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pd_clm_comp _ ((r.cd_slice' ha t).differentiable (by simp) _),
    h i, pd_fun_const_smul, pd_clm_comp _ ((r.cd_slice' hd t).differentiable (by simp) _),
    integral_smul]
  change _ = Q i (r.width⁻¹ • r.slice (dz i D) t y)
  rw [← r.pd_slice hd hs, mul_comm t, mul_smul, inv_smul_smul₀ r.pos.ne', map_smul]

lemma act_slice_feed (ha : ContDiff ℝ ∞ A) (hd : ContDiff ℝ ∞ D) (hs : Small D)
    (he : ∀ i p, Q i (A p) = p.1 • Q i (D p)) {f} (hf : ContDiff ℝ ∞ f) (t y) :
    act P Q (r.slice (feed A f) t) y = r.slice (feed (r.applyK P Q A D) f) t y := by
  rw [← applyK_feed]
  apply act_slice _ _ _ (cd_feed ha hf) (cd_feed hd hf) (hs.feed f)
  intro i p
  rw [feed, feed, map_smul, map_smul, he, smul_comm]

private lemma act_total
    (ha : ContDiff ℝ ∞ A) (y) :
    act P Q (r.total A) y = ∫ t in I, act P Q (r.slice A t) y :=
  act_integral P Q isCompact_Icc (f := fun x t => r.slice A t x)
    ((r.cd_slice ha).comp (contDiff_snd.prodMk contDiff_fst)) y

lemma act_total_feed (ha : ContDiff ℝ ∞ A) (hd : ContDiff ℝ ∞ D) (hs : Small D)
    (he : ∀ i p, Q i (A p) = p.1 • Q i (D p)) {f} (hf : ContDiff ℝ ∞ f) (y) :
    act P Q (r.total (feed A f)) y = r.total (feed (r.applyK P Q A D) f) y := by
  rw [act_total _ _ _ (cd_feed ha hf)]
  unfold total
  exact integral_congr_ae (.of_forall fun _ => r.act_slice_feed P Q ha hd hs he hf _ _)

end Ray

open ContinuousLinearMap

/-- Packet flux in direction `u`. -/
def tensor : V n →L[ℝ] B →L[ℝ] (Fin n → B) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun u => pi (fun i => lsmul ℝ ℝ (u i))
    map_add' := fun u v => ContinuousLinearMap.ext fun b =>
      funext fun i => add_smul (u i) (v i) b
    map_smul' := fun c u => ContinuousLinearMap.ext fun b =>
      funext fun i => mul_smul c (u i) b }

private lemma advect (f : ℝ × E → B) {t : ℝ} {v : ℝ → E} {w : E}
    (hv : HasDerivAt v w t) (hf : DifferentiableAt ℝ f (t, v t)) {b : B}
    (hb : HasDerivAt (fun s => f (s, v s)) b t) :
    deriv (fun s => f (s, v t)) t + fderiv ℝ (f ∘ Prod.mk t) (v t) w = b := by
  have h₁ : HasDerivAt (fun s => f (s, v t)) (fderiv ℝ f (t, v t) (1, 0)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const ..))
  have h₂ := hf.hasFDerivAt.comp (v t)
    ((hasFDerivAt_const t (v t)).prodMk (hasFDerivAt_id (v t)))
  rw [h₁.deriv, h₂.fderiv]
  change _ + fderiv ℝ f (t, v t) (0, w) = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h₃ : HasDerivAt (fun s => f (s, v s)) (fderiv ℝ f (t, v t) (1, w)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hv)
  exact h₃.unique hb

namespace Ray
variable (r : Ray n) (L : V n → (Fin n → B) →L[ℝ] B)
  {a : RayPoint n → B}

def flux (a : RayPoint n → B) : RayPoint n → Fin n → B :=
  fun p => tensor (r.vel p.1 p.2.2) (a p)

lemma cd_flux (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (r.flux a) :=
  by unfold flux; fun_prop

lemma small_flux (ha : Small a) : Small (r.flux a) := by
  intro t x z hz
  rw [flux, ha t x z hz, map_zero]

/-- Evolution of a packet. -/
def Law (a : RayPoint n → B) : Prop :=
  ∀ t x z, HasDerivAt (fun s => a (s, x, z))
    (-L (x + r.shift t z) (r.flux a (t, x, z))) t

variable {r L}

private lemma law_push (ha : ContDiff ℝ ∞ a) (hd : r.Law L a) (t y z) :
    act (L y) proj (fun x => r.push (r.flux a) (t, x, z)) y =
      -deriv (fun s => r.push a (s, y, z)) t := by
  let x := y - r.shift t z
  let f (p : ℝ × V n) := r.push a (p.1, p.2, z)
  let v (s : ℝ) := x + r.shift s z
  have cv : v t = y := sub_add_cancel ..
  have cf : ContDiff ℝ ∞ f := (r.cd_push ha).comp (by fun_prop)
  have h : HasDerivAt (fun s => f (s, v s)) (-L y (r.push (r.flux a) (t, y, z))) t := by
    have he : (fun s => f (s, v s)) = fun s => a (s, x, z) := by
      simp only [f, v, push, add_sub_cancel_right]
    rw [he]
    specialize hd t x z
    rw [show x + _ = y from cv] at hd
    exact hd
  have out := advect f (v := v) ((r.hasDeriv t z).const_add x)
    (cf.differentiable (by simp) _) h
  rw [cv, fderiv_apply_eq_sum_pd] at out
  let u := tensor (B := B) (r.vel t z)
  have ei (i : Fin n) : pd i (fun x => r.push (r.flux a) (t, x, z)) y =
      u (pd i (f ∘ Prod.mk t) y) :=
    pd_clm_comp (f := f ∘ Prod.mk t) u ((cf.differentiable (by simp) _).comp y (by fun_prop))
  unfold act
  simp_rw [ei]
  change _ = -deriv (fun s => f (s, y)) t
  rw [eq_neg_iff_add_eq_zero, add_assoc, add_comm (∑ i, _)]
  exact (congrArg (_ + ·) out).trans (add_neg_cancel _)

/-- Integrate in both the ray parameter and time. -/
lemma pump [CompleteSpace B] (ha : ContDiff ℝ ∞ a) (hd : r.Law L a) (y) :
    act (L y) proj (r.total (r.flux a)) y = r.slice a 0 y - r.slice a 1 y := by
  let v (t : ℝ) := r.slice a t y
  have cv : ContDiff ℝ ∞ v := (r.cd_slice ha).comp (contDiff_id.prodMk (contDiff_const (c := y)))
  have hc := r.cd_flux ha
  have h (t : ℝ) : act (L y) proj (r.slice (r.flux a) t) y = -deriv v t := by
    have hv : HasDerivAt v (∫ z in box n, deriv (fun s => r.push a (s, y, z)) t) t :=
      hasDerivAt_setIntegral_compact (compact n) (f := fun s z => r.push a (s, y, z))
        fun _ _ => (((r.cd_push ha).of_le (by simp)).comp (by fun_prop)).contDiffAt
    unfold slice
    rw [act_integral _ _ (compact n), hv.deriv, ← integral_neg]
    · exact integral_congr_ae (.of_forall (law_push ha hd t y))
    · exact (r.cd_push hc).comp (by fun_prop)
  rw [act_total _ _ _ hc]
  simp_rw [h]
  rw [integral_neg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub' v rfl (fun t _ => cv.differentiable (by simp) t)
      (cv.continuous_deriv (by simp)).continuousOn, neg_sub]

end Ray

def shape : ContDiffBump (0 : V n) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

def bump : V n → ℝ := shape.normed volume

lemma cd_bump : ContDiff ℝ ∞ (bump (n := n)) :=
  shape.contDiff_normed

lemma bump_zero {z : V n} (hz : 1 / 2 < ‖z‖) : bump z = 0 := by
  apply Function.notMem_support.mp
  rw [bump, shape.support_normed_eq, mem_ball, dist_zero_right]
  exact hz.not_gt

lemma bump_integral (n : ℕ) : ∫ z in box n, bump z = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact shape.integral_normed
  · intro z hz
    have : 1 < ‖z‖ := by simpa [box] using hz
    exact bump_zero (by linarith)

namespace Ray
variable (r : Ray n) (L : V n → (Fin n → B) →L[ℝ] B) (c : B)

def coef (p : RayPoint n) : B →L[ℝ] B :=
  -(L (p.2.1 + r.shift p.1 p.2.2) ∘L tensor (r.vel p.1 p.2.2))

lemma cd_coef (hc : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (r.coef L) := by unfold coef; fun_prop

/-- Tail packet, with initial value removed and divided by time. -/
def tail (p : RayPoint n) : B :=
  bump p.2.2 • Volterra.solve
    (fun s => p.1 • r.coef L (p.1 * s, p.2))
    (fun s => r.coef L (p.1 * s, p.2) c) 1

/-- The packet along one ray. -/
def packet (p : RayPoint n) : B :=
  bump p.2.2 • c + p.1 • r.tail L c p

lemma small_tail : Small (r.tail L c) := by
  intro t x z hz
  unfold tail
  simp only [bump_zero hz, zero_smul]

lemma small_packet : Small (r.packet L c) := by
  intro t x z hz
  unfold packet
  simp only [bump_zero hz, zero_smul, small_tail r L c t x z hz, smul_zero, add_zero]

variable {L} [CompleteSpace B]

lemma cd_tail (hc : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (r.tail L c) := by
  let v (w : RayPoint n × ℝ) := r.coef L (w.1.1 * w.2, w.1.2)
  have cv : ContDiff ℝ ∞ v := (r.cd_coef L hc).comp
    ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)
  have a : ContDiff ℝ ∞ (fun w => w.1.1 • v w) := contDiff_fst.fst.smul cv
  have g : ContDiff ℝ ∞ (fun w => v w c) := cv.clm_apply contDiff_const
  unfold v at a g
  have d := Volterra.contDiff a g
  dsimp only at d
  have h : ContDiff ℝ ∞ (fun p : RayPoint n => bump p.2.2) := cd_bump.comp contDiff_snd.snd
  exact h.smul d

lemma cd_packet (hc : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (r.packet L c) :=
  ((cd_bump.comp contDiff_snd.snd).smul contDiff_const).add
    (contDiff_fst.smul (r.cd_tail c hc))

lemma law_packet (hc : ContDiff ℝ ∞ L) : r.Law L (r.packet L c) := by
  intro t x z
  let a (s : ℝ) := r.coef L (s, x, z)
  have ca : Continuous a := (r.cd_coef L hc).continuous.comp (by fun_prop)
  let g (s : ℝ) := a s c
  have cg : Continuous g := ca.clm_apply continuous_const
  have he : (fun s => r.packet L c (s, x, z)) =
      fun s => bump z • (Volterra.solve a g s + c) := by
    funext s
    rw [Volterra.compress ca cg, packet, tail, smul_add, add_comm, smul_comm]
  change HasDerivAt _ (a t (r.packet L c (t, x, z))) t
  rw [he, congrFun he t, map_smul, map_add]
  exact ((Volterra.deriv ca cg t).add_const c).const_smul (bump z)

omit [CompleteSpace B] in
lemma flux_feed (a : RayPoint n → B) (f) : r.flux (feed a f) = feed (r.flux a) f := by
  funext p
  rw [flux, feed, map_smul]
  rfl

omit [CompleteSpace B] in
lemma law_feed {a : RayPoint n → B} (h : r.Law L a) (f) : r.Law L (feed a f) := by
  intro t x z
  rw [flux_feed, feed, map_smul, ← smul_neg]
  exact (h t x z).const_smul (f x)

lemma slice_initial (f) (y) :
    r.slice (feed (r.packet L c) f) 0 y = f y • c := by
  simp only [slice, push, feed, packet, shift, r.zero, zero_mul, zero_smul, add_zero, sub_zero]
  rw [integral_smul, integral_smul_const, bump_integral, one_smul]

end Ray

/-- Fixed prolongation algebra: the stress-divergence symbol `D`, packet
parser `P+Qᵢ∂ᵢ`, and stress `Sᵢ∂ᵢ(flux)`. -/
structure Scheme (n : ℕ) (B E F : Type)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  P : B →L[ℝ] F
  Q : Fin n → B →L[ℝ] F
  S : Fin n → (Fin n → B) →L[ℝ] E
  D : Fin n → E →L[ℝ] F

namespace Scheme
variable (s : Scheme n B E F)

structure Compat (L : V n → (Fin n → B) →L[ℝ] B) (G : V n → E →L[ℝ] F) : Prop where
  symbol (i j b) : s.D i (s.S j b) + s.D j (s.S i b) = s.Q i (b j) + s.Q j (b i)
  head (x b) : s.P (L x b) = - ∑ i, pd i G x (s.S i b)
  tail (x b i) : s.Q i (L x b) = G x (s.S i b) - s.P (b i)

variable {s} {L : V n → (Fin n → B) →L[ℝ] B} {G : V n → E →L[ℝ] F}

private lemma sum_pol (a b : Fin n → Fin n → F)
    (h : ∀ i j, a i j + a j i = b i j + b j i) :
    ∑ i, ∑ j, a i j = ∑ i, ∑ j, b i j := by
  apply smul_right_injective F (show (2 : ℝ) ≠ 0 by norm_num)
  have e (c : Fin n → Fin n → F) :
      (2 : ℝ) • ∑ i, ∑ j, c i j = ∑ i, ∑ j, (c i j + c j i) := by
    simp only [Finset.sum_add_distrib]
    rw [two_smul, Finset.sum_comm (f := fun i j => c j i)]
  simp_rw [e, h]

private lemma dp (Q : Fin n → E →L[ℝ] F) {f : V n → E}
    (hf : ContDiff ℝ ∞ f) (x : V n) (i : Fin n) :
    DifferentiableAt ℝ (fun y => ∑ j, Q j (pd j f y)) x ∧
    pd i (fun y => ∑ j, Q j (pd j f y)) x = ∑ j, Q j (pd i (pd j f) x) := by
  have h (j : Fin n) : DifferentiableAt ℝ (pd j f) x :=
    (hf.pd j (m := ∞) le_rfl).differentiable (by simp) x
  have g (j : Fin n) := (Q j).differentiableAt.comp x (h j)
  refine ⟨.fun_sum fun j _ => g j, ?_⟩
  rw [pd_fun_sum]
  · exact Finset.sum_congr rfl fun j _ => pd_clm_comp _ (h j)
  · exact fun j _ => g j

/-- The formal differential identity. -/
lemma balance (hc : s.Compat L G) (hL : ContDiff ℝ ∞ L) (hg : ContDiff ℝ ∞ G)
    {u : V n → Fin n → B} (hu : ContDiff ℝ ∞ u) (x) :
    act (G x) s.D (act 0 s.S u) x =
      act s.P s.Q (fun y => act (L y) proj u y) x := by
  have du : DifferentiableAt ℝ u x := hu.differentiable (by simp) _
  have dg : DifferentiableAt ℝ G x := hg.differentiable (by simp) _
  have dw : DifferentiableAt ℝ (fun y => L y (u y)) x :=
    (hL.differentiable (by simp) x).clm_apply du
  have h (i) :
      s.Q i (pd i (fun y => L y (u y)) x) =
        pd i G x (s.S i (u x)) + G x (s.S i (pd i u x)) - s.P (pd i u x i) := by
    rw [← pd_clm_comp _ dw]
    simp_rw [hc.tail]
    have di : DifferentiableAt ℝ (fun y => u y i) x :=
      differentiableAt_pi.mp du i
    have ds : DifferentiableAt ℝ (fun y => s.S i (u y)) x :=
      (s.S i).differentiableAt.comp x du
    have dj : DifferentiableAt ℝ (fun y => s.P (u y i)) x := s.P.differentiableAt.comp x di
    rw [pd_fun_sub (dg.clm_apply ds) dj,
      pd_clm_apply dg ds, pd_clm_comp _ du, pd_clm_comp _ di, pd_apply du]
  unfold act
  simp only [zero_apply, zero_add, fun i => (dp s.S hu x i).2,
    fun i => pd_fun_add (i := i) dw (dp proj hu x i).1, fun i => (dp proj hu x i).2,
    map_add, map_sum, hc.head, h]
  simp only [proj_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e : ∑ i, ∑ j, s.D i (s.S j (pd i (pd j u) x)) =
      ∑ i, ∑ j, s.Q i (pd i (pd j u) x j) := by
    apply sum_pol
    intro i j
    rw [pd_comm (hu.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt j i, hc.symbol]
  rw [e]
  abel

variable (s) (r : Ray n) (L) (c : B)

/-- Kernel for terminal force. -/
def terminal : RayPoint n → F :=
  r.applyK s.P s.Q (r.packet L c) (r.tail L c)

/-- Kernel for stress. -/
def stress : RayPoint n → E :=
  r.applyK 0 s.S (r.flux (r.packet L c)) (r.flux (r.tail L c))

variable {L} [CompleteSpace B]

lemma cd_terminal (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (s.terminal L r c) :=
  r.cd_applyK _ _ (r.cd_packet _ hL) (r.cd_tail _ hL)

lemma cd_stress (hL : ContDiff ℝ ∞ L) : ContDiff ℝ ∞ (s.stress L r c) :=
  r.cd_applyK _ _ (r.cd_flux (r.cd_packet _ hL)) (r.cd_flux (r.cd_tail _ hL))

omit [CompleteSpace B] in
lemma small_terminal : Small (s.terminal L r c) :=
  r.small_applyK _ _ (r.small_packet L c) (r.small_tail L c)

omit [CompleteSpace B] in
lemma small_stress : Small (s.stress L r c) :=
  r.small_applyK _ _ (r.small_flux (r.small_packet L c)) (r.small_flux (r.small_tail L c))

variable {s} [CompleteSpace E] [CompleteSpace F]

theorem solve (hc : s.Compat L G) (hL : ContDiff ℝ ∞ L) (hg : ContDiff ℝ ∞ G)
    (hq : ∀ i, s.Q i c = 0) (hs : ∀ i v, s.S i (tensor v c) = 0)
    {f : V n → ℝ} (hf : ContDiff ℝ ∞ f) (y) :
    act (G y) s.D (r.total (feed (s.stress L r c) f)) y =
      f y • s.P c - r.slice (feed (s.terminal L r c) f) 1 y := by
  have hp := r.cd_packet c hL
  have ht := r.cd_tail c hL
  let a := feed (r.packet L c) f
  have ca : ContDiff ℝ ∞ a := cd_feed hp hf
  let u := r.total (r.flux a)
  have h₁ : act 0 s.S u = r.total (feed (s.stress L r c) f) := by
    unfold u a stress
    rw [r.flux_feed]
    funext x
    apply r.act_total_feed _ _ (r.cd_flux hp) (r.cd_flux ht)
      (r.small_flux (r.small_tail L c)) _ hf
    intro i p
    simp only [Ray.flux, Ray.packet, map_add, map_smul, hs, smul_zero, zero_add]
  have h₂ : act s.P s.Q (r.slice a 1) y =
      r.slice (feed (s.terminal L r c) f) 1 y := by
    apply r.act_slice_feed _ _ hp ht (r.small_tail L c) _ hf
    intro i p
    simp only [Ray.packet, map_add, map_smul, hq, smul_zero, zero_add]
  have h₃ : (fun x => act (L x) proj u x) = (fun x => f x • c) - r.slice a 1 := by
    funext x
    have := Ray.pump ca (r.law_feed (r.law_packet c hL) f) x
    exact this.trans (congrArg (· - r.slice a 1 x) (r.slice_initial _ _ _))
  have cu : ContDiff ℝ ∞ u := r.cd_total (r.cd_flux ca)
  have df : DifferentiableAt ℝ f y := hf.differentiable (by simp) y
  rw [← h₁, balance hc hL hg cu, h₃,
    act_sub _ _ (df.smul_const c) ((r.cd_slice' ca 1).differentiable (by simp) y), h₂]
  simp [act, pd_smul_const df, hq]

end Scheme

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pump
