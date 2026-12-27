module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convexity of homogeneous submodular stack weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real MeasureTheory Filter Set
open scoped Topology

/-- Basic properties of stack weights, in scale coordinates (extended
by clipping negative scales to zero). -/
structure Stack {I : Type} (f : (I → ℝ) → ℝ) : Prop where
  mono : Monotone f
  clip : ∀ x, f (x ⊔ 0) = f x
  hom : ∀ x {c : ℝ}, 0 ≤ c → f (c • x) = c * f x
  submod : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y

namespace Stack

variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ}

omit [Fintype I] in
theorem zero (h : Stack f) : f 0 = 0 := by
  simpa using h.hom 0 (le_refl 0)

omit [Fintype I] in
theorem nonneg (h : Stack f) (x) : 0 ≤ f x := by
  rw [← h.clip, ← h.zero]
  exact h.mono le_sup_right

/-- Compare nearby inputs by a small rescaling and a small payment for
the removed blocks. -/
private theorem near (h : Stack f) (x y) :
    f x ≤ (1+√(dist x y)) * f y + (√(dist x y) + dist x y) * f 1 := by
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have cmp : x ≤ (1+√d) • y ⊔ (√d+d) • (1 : I → ℝ) := by
    intro i
    have hxy : x i - y i ≤ d := by
      rw [← sub_nonneg]
      have k := dist_le_pi_dist x y i
      rw [dist_eq] at k
      exact sub_nonneg.mpr ((le_abs_self _).trans k)
    change x i ≤ max ((1+√d) * y i) ((√d+d) * 1)
    rcases le_total (y i) (√d) with k | k
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by nlinarith [sq_sqrt hd, sqrt_nonneg d])
  rw [← h.hom y (by positivity), ← h.hom 1 (by positivity)]
  apply (h.mono cmp).trans
  exact (le_add_of_nonneg_right (h.nonneg _)).trans (h.submod ..)

theorem continuous (h : Stack f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have td : Tendsto (dist x) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (dist x) from continuous_const.dist continuous_id).tendsto x
  have te : Tendsto (fun y => 1+√(dist x y)) (𝓝 x) (𝓝 1) := by
    simpa using td.sqrt.const_add 1
  have terr : Tendsto (fun y => (√(dist x y) + dist x y) * f 1) (𝓝 x) (𝓝 0) := by
    simpa using (td.sqrt.add td).mul_const (f 1)
  have tl := ((terr.const_sub (f x)).div te (by simp))
  have tu := (te.mul_const (f x)).add terr
  rw [sub_zero, div_one] at tl
  rw [one_mul, add_zero] at tu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tl tu
  · intro y
    exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm (f y)]; linarith [h.near x y])
  · intro y
    dsimp only
    rw [dist_comm]
    exact h.near y x

variable {x : I → ℝ}

private theorem line (x u : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s => x + s • u) u t := by
  simpa using ((hasDerivAt_id' t).smul_const u).const_add x

private theorem lineDeriv (g : ContDiffAt ℝ 2 f x) (u : I → ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f x u) 0 :=
  (g.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line x u 0) (by simp)

private theorem lineGrad (g : ContDiffAt ℝ 2 f x) (u : I → ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • u)) (fderiv ℝ (fderiv ℝ f) x u) 0 :=
  ((g.fderiv_right (m:=1) le_rfl).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line x u 0) (by simp)

private theorem nearby (g : ContDiffAt ℝ 2 f x) (u : I → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (x + t • u) :=
  have hl : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (line x u 0).continuousAt.tendsto
  hl.eventually (g.eventually (by decide))

private theorem kills (h : Stack f) (g : ContDiffAt ℝ 2 f x) (u : I → ℝ) :
    fderiv ℝ (fderiv ℝ f) x u x = 0 := by
  have radial (y : I → ℝ) (k : ContDiffAt ℝ 2 f y) : fderiv ℝ f y y = f y := by
    have a : HasDerivAt (fun t : ℝ => (1+t) * f y) (f y) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (f y)
    apply (lineDeriv k y).unique (a.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    rw [← h.hom y (by linarith), add_smul, one_smul]
  have d := (lineGrad g u).clm_apply (line x u 0)
  have e := (lineDeriv g u).unique (d.congr_of_eventuallyEq
    ((nearby g u).mono fun t ht => (radial _ ht).symm))
  simpa using e.symm

private theorem cross (h : Stack f) (g : ContDiffAt ℝ 2 f x)
    {u v : I → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (dis : ∀ i, u i = 0 ∨ v i = 0) :
    fderiv ℝ (fderiv ℝ f) x u v ≤ 0 := by
  have d := (lineGrad g u).clm_apply (hasDerivAt_const 0 v)
  simp only [map_zero, add_zero] at d
  apply le_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [eventually_mem_nhdsWithin, (nearby g u).filter_mono nhdsWithin_le_nhds]
    with t (ht : 0 < t) k
  simp only [smul_eq_mul, zero_add, zero_smul, add_zero]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply sub_nonpos.mpr
  apply le_of_tendsto_of_tendsto (lineDeriv k v).tendsto_slope_zero_right
    (lineDeriv g v).tendsto_slope_zero_right
  filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [smul_eq_mul, zero_add, zero_smul, add_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sup_le : x + t • u + s • v ≤ (x + t • u) ⊔ (x + s • v) := by
    intro i
    change x i + t * u i + s * v i ≤ max (x i + t * u i) (x i + s * v i)
    rcases dis i with z|z <;> simp [z]
  have inf_le : x ≤ (x + t • u) ⊓ (x + s • v) :=
    le_inf (le_add_of_nonneg_right (smul_nonneg ht.le hu))
      (le_add_of_nonneg_right (smul_nonneg hs.le hv))
  linarith [h.mono sup_le, h.mono inf_le, h.submod (x+t • u) (x+s • v)]

private theorem hessian (h : Stack f) (g : ContDiffAt ℝ 2 f x)
    (hx : ∀ i, 0 < x i) (v : I → ℝ) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  classical
  let H := fderiv ℝ (fderiv ℝ f) x
  let b i := v i / x i
  let e (i j : I) := if i = j then x j else 0
  have ep i : 0 ≤ e i := by
    intro j; unfold e; split; exact (hx j).le; exact le_rfl
  have X : ∑ i, e i = x := by ext; simp [e]
  have Y : ∑ i, b i • e i = v := by ext i; simp [b,e,(hx i).ne']
  let w i j := H (e i) (e j)
  have symm i j : w i j = w j i :=
    (g.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq ..
  have row i : ∑ j, w i j = 0 := by
    unfold w; rw [← map_sum, X]; exact h.kills g _
  have off i j (hne : i ≠ j) : w i j ≤ 0 := by
    refine h.cross g (ep i) (ep j) (fun k => ?_)
    by_cases z : i = k
    · subst k; simp [e,Ne.symm hne]
    · simp [e,z]
  let r i j := b i * (b j * w i j) - (b i)^2 * w i j
  have eq : ∑ i, ∑ j, r i j = H v v := by
    rw [← Y, map_sum H, sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    unfold r
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ ((b i)^2), row, mul_zero, sub_zero]
    rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
    simp [w]
  have pos : 0 ≤ ∑ i, ∑ j, (r i j + r j i) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold r
    rw [symm j i]
    have a : 0 ≤ -(b i - b j)^2 * w i j := by
      by_cases z : i = j
      · simp [z]
      · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) (off _ _ z)
    exact a.trans_eq (by ring)
  simp only [Finset.sum_add_distrib, eq] at pos
  rw [Finset.sum_comm, eq] at pos
  change 0 ≤ H v v
  linarith

private def cone (I : Type) := {x : I → ℝ | ∀ i, 0 < x i}

omit [Fintype I] in
private theorem convex_cone : Convex ℝ (cone I) := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  exact convex_Ioi (0:ℝ) (show x i ∈ Ioi 0 from hx i) (show y i ∈ Ioi 0 from hy i) ha hb hab

private theorem interior_convex (h : Stack f) (g : ∀ x ∈ cone I, ContDiffAt ℝ 2 f x) :
    ConvexOn ℝ (cone I) f := by
  refine ⟨convex_cone, ?_⟩
  intro x hx y hy a b ha hb hab
  let v := y - x
  let z (t : ℝ) := x + t • v
  have mix t : z t = (1-t) • x + t • y := by unfold z v; module
  have p t (ht : t ∈ Icc 0 1) : z t ∈ cone I := by
    rw [mix]; exact convex_cone hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let d t := fderiv ℝ f (z t) v
  let r t := fderiv ℝ (fderiv ℝ f) (z t) v v
  have df t (ht : t ∈ Icc 0 1) : HasDerivAt (f ∘ z) (d t) t :=
    ((g _ (p t ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (line x v t)
  have dd t (ht : t ∈ Icc 0 1) : HasDerivAt d (r t) t := by
    have k := ((g _ (p t ht)).fderiv_right (m:=1) le_rfl).differentiableAt (by decide)
    simpa using (k.hasFDerivAt.comp_hasDerivAt t (line x v t)).clm_apply (hasDerivAt_const t v)
  have k : ConvexOn ℝ (Icc (0:ℝ) 1) (f ∘ z) :=
    convexOn_of_hasDerivWithinAt2_nonneg (f':=d) (f'':=r) (convex_Icc ..)
      (fun t ht => (df t ht).continuousAt.continuousWithinAt)
      (fun t ht => (df t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => h.hessian (g _ (p t (interior_subset ht))) (p t (interior_subset ht)) v)
  have := k.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa [mix, show 1-b = a by linarith]

/-! ## Mollification -/

private def ex (x : I → ℝ) : I → ℝ := fun i => exp (x i)

omit [Fintype I] in
private theorem continuous_ex : Continuous (ex (I:=I)) := by unfold ex; fun_prop

private def blur (φ : ContDiffBump (0 : I → ℝ)) (f : (I → ℝ) → ℝ) (x : I → ℝ) :=
  ∫ t, φ.normed volume t * f (x * ex (-t))

private theorem blurry (h : Stack f) (φ : ContDiffBump (0 : I → ℝ)) : Stack (blur φ f) := by
  have hi (x : I → ℝ) : Integrable (fun t => φ.normed volume t * f (x * ex (-t))) :=
    (φ.continuous_normed.mul (h.continuous.comp (continuous_const.mul
      (continuous_ex.comp continuous_neg)))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_right)
  have sup (x y t : I → ℝ) : (x ⊔ y) * ex t = x * ex t ⊔ y * ex t := by
    ext; exact max_mul_of_nonneg _ _ (exp_pos _).le
  unfold blur
  constructor
  · intro x y hxy
    exact integral_mono (hi x) (hi y) fun _ => mul_le_mul_of_nonneg_left
      (h.mono (fun i => mul_le_mul_of_nonneg_right (hxy i) (exp_pos _).le)) (φ.nonneg_normed _)
  · intro x; simp only [sup,zero_mul,h.clip]
  · intro x c hc; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun t => by simp [h.hom _ hc]; ring)
  · intro x y
    rw [← integral_add (hi _) (hi _), ← integral_add (hi _) (hi _)]
    refine integral_mono ((hi (x ⊔ y)).add (hi (x ⊓ y))) ((hi x).add (hi y)) fun t => ?_
    have inf : (x ⊓ y) * ex (-t) = x * ex (-t) ⊓ y * ex (-t) := by
      ext; exact min_mul_of_nonneg _ _ (exp_pos _).le
    simp only [sup, inf, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.submod ..) (φ.nonneg_normed _)

private def lg (x : I → ℝ) : I → ℝ := fun i => log (x i)

open ContinuousLinearMap

private theorem blur_eq (φ : ContDiffBump (0 : I → ℝ)) (hx : x ∈ cone I) :
    blur φ f x = convolution (φ.normed volume) (f ∘ ex) (lsmul ℝ ℝ) volume (lg x) := by
  have eq t : ex (lg x - t) = x * ex (-t) := by
    ext i
    change exp (log (x i) + -(t i)) = _
    rw [exp_add, exp_log (hx i)]
    rfl
  simp only [convolution_def, Function.comp_apply, eq]
  rfl

private theorem smooth (h : Stack f) (φ : ContDiffBump (0 : I → ℝ)) (hx : x ∈ cone I) :
    ContDiffAt ℝ 2 (blur φ f) x := by
  have k : ContDiff ℝ 2 (convolution (φ.normed volume) (f ∘ ex) (lsmul ℝ ℝ) volume) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (n:=2) _ φ.contDiff_normed
      ((h.continuous.comp continuous_ex).locallyIntegrable)
  have l : ContDiffAt ℝ 2 lg x := by
    rw [contDiffAt_pi]
    intro i
    have k : ContDiffAt ℝ 2 (· i) x := by fun_prop
    exact k.log (hx i).ne'
  apply (k.contDiffAt.comp _ l).congr_of_eventuallyEq
  have ev : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx i))
  exact ev.mono fun _ k => blur_eq φ k

private theorem convex_open (h : Stack f) : ConvexOn ℝ (cone I) f := by
  let φ (n : ℕ) : ContDiffBump (0 : I → ℝ) :=
    ⟨1/(n+1)/2, 1/(n+1), by positivity, half_lt_self (by positivity)⟩
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim x (hx : x ∈ cone I) : Tendsto (fun n => blur (φ n) f x) atTop (𝓝 (f x)) := by
    have k : ex (lg x) = x := funext fun i => exp_log (hx i)
    simpa only [blur_eq _ hx, Function.comp_apply, k] using
      ContDiffBump.convolution_tendsto_right_of_continuous (μ:=volume)
        ht (h.continuous.comp continuous_ex) (lg x)
  refine ⟨convex_cone, ?_⟩
  intro x hx y hy a b ha hb hab
  exact le_of_tendsto_of_tendsto' (lim _ (convex_cone hx hy ha hb hab))
    (((lim _ hx).const_smul a).add ((lim _ hy).const_smul b))
    fun n => ((h.blurry _).interior_convex (fun _ k => h.smooth _ k)).2 hx hy ha hb hab

theorem convex (h : Stack f) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let push (x : I → ℝ) (t : ℝ) := x ⊔ t • (1 : I → ℝ)
  have lim z : Tendsto (fun t => f (push z t)) (𝓝[>] 0) (𝓝 (f z)) := by
    have k : Continuous (fun t => f (push z t)) :=
      h.continuous.comp (continuous_pi fun i => continuous_const.sup (continuous_id.mul continuous_const))
    simpa [push,h.clip] using (k.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (((lim x).const_smul a).add ((lim y).const_smul b))
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  have k z : push z t ∈ cone I := fun i =>
    (mul_pos ht zero_lt_one).trans_le (le_max_right ..)
  exact (h.mono (add_le_add (smul_le_smul_of_nonneg_left le_sup_left ha)
    (smul_le_smul_of_nonneg_left le_sup_left hb))).trans
    (h.convex_open.2 (k x) (k y) ha hb hab)

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
