module

public import OAI.NumberTheory.BSD.C10.Variation.Sampler
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

public section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10

/-! ## Fubini -/

namespace SFunc

variable {X Y : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y]
variable {K : Set X} {L : Set Y}

private theorem approx (f : X × Y → ℝ) (hf : ContinuousOn f (K ×ˢ L))
    (hK : IsCompact K) (hL : IsCompact L) (r : ℝ) (hr : 0 < r) :
    ∃ (s : Finset X) (w : X → X → ℝ), ∀ x ∈ K, ∀ y ∈ L,
      |f (x,y) - ∑ i ∈ s, w i x * f (i,y)| ≤ r := by
  classical
  let U (i : X) := {x | ∀ y ∈ L, dist (f (i,y)) (f (x,y)) < r}
  have hU (i : X) (hi : i ∈ K) : U i ∈ 𝓝[K] i :=
    Metric.tendstoUniformlyOn_iff.1
      (uniform_of_continuousOn (F := fun x y => f (x,y)) hL hf hi) r hr
  obtain ⟨s, _, hc⟩ := hK.elim_nhdsWithin_subcover U hU
  have ha (x : X) : ∃ i, x ∈ K → i ∈ s ∧ x ∈ U i := by
    by_cases hx : x ∈ K
    · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hc hx)
      exact ⟨i, fun _ => ⟨hi, h⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose a ha using ha
  refine ⟨s, fun i x => if i = a x then 1 else 0, fun x hx y hy => ?_⟩
  obtain ⟨hi,h⟩ := ha x hx
  simpa [ite_mul, hi, ← Real.dist_eq, dist_comm] using (h y hy).le

/-- Interchange of two bounded functionals on continuous tests,
proved by approximation by finite sums of simple tensors. -/
theorem Bound.swap {S : SFunc X} {T : SFunc Y} (hS : S.Bound K) (hT : T.Bound L)
    (hK : IsCompact K) (hL : IsCompact L)
    (f : X → Y → ℝ) (hf : ContinuousOn (fun p => f p.1 p.2) (K ×ˢ L)) :
    S (fun x => T (fun y => f x y)) = T (fun y => S (fun x => f x y)) := by
  let R : SFunc (X × Y) := S.prod T - (T.prod S).push Prod.swap
  have hR : R.Bound (K ×ˢ L) := by
    unfold R
    rw [sub_eq_add_neg, ← neg_one_smul ℝ ((T.prod S).push Prod.swap)]
    exact (hS.prod hT).add
      ((((hT.prod hS).push Prod.swap).mono (by rintro _ ⟨p,hp,rfl⟩; exact ⟨hp.2,hp.1⟩)).smul _)
  let F (p : X × Y) := f p.1 p.2
  rw [← sub_eq_zero, ← abs_eq_zero]
  change |R F| = 0
  by_contra hn
  obtain ⟨C, hc, hC⟩ := hR
  obtain ⟨r, hr, hr'⟩ := exists_between (div_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)) hc)
  obtain ⟨s, w, hw⟩ := approx F hf hK hL r hr
  let g (p : X × Y) := ∑ i ∈ s, w i p.1 * f i p.2
  have hg : R g = 0 := by
    simp only [R, LinearMap.sub_apply, prod_apply, push_apply, Prod.swap, g, sum,
      const_mul, mul_const, sub_self]
  have h := hC (f := F - g) hr.le fun p hp => hw _ hp.1 _ hp.2
  rw [map_sub, hg, sub_zero] at h
  exact (not_le_of_gt ((lt_div_iff₀' hc).mp hr')) h

end SFunc

namespace Sampler

/-! ## Linearity in directions -/

private theorem diag (f g h : ℝ → ℝ → ℝ)
    (hg : ∀ s t, HasDerivAt (fun u => f u t) (g s t) s)
    (hh : ∀ s t, HasDerivAt (fun u => f s u) (h s t) t)
    (cg : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (ch : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) :
    HasDerivAt (fun s => f s s) (g 0 0 + h 0 0) 0 := by
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ
  have d := hasStrictFDerivAt_uncurry_coprod
    (u := ((0:ℝ),(0:ℝ))) (f := f) (f₁ := fun s t => L (g s t)) (f₂ := fun s t => L (h s t))
    (Eventually.of_forall fun p => (hg p.1 p.2).hasFDerivAt)
    (Eventually.of_forall fun p => (hh p.1 p.2).hasFDerivAt)
    (L.continuous.comp cg).continuousAt (L.continuous.comp ch).continuousAt
  have e := d.hasFDerivAt.comp_hasDerivAt (f := fun x => (x,x)) 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_id' _))
  change HasDerivAt (fun s => f s s) ((1:ℝ) • g 0 0 + (1:ℝ) • h 0 0) 0 at e
  simpa only [one_smul] using e

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Sampler X} {S T : SFunc X} {v w : X}

theorem HasD.derivAt (h : μ.HasD v T) {f : X → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => μ.mean fun x => f (x + u • v)) (T fun x => f (x + t • v)) t := by
  have d : HasDerivAt (fun u : ℝ => μ.mean fun x => f (x + u • v + t • v))
      (T fun x => f (x + t • v)) (t - t) := by
    rw [sub_self]
    exact h.deriv (f := fun x => f (x + t • v)) (by fun_prop)
  simpa only [add_assoc, ← add_smul, sub_add_cancel] using d.comp_sub_const t t

theorem HasD.add (h : μ.HasD v S) (k : μ.HasD w T) : μ.HasD (v + w) (S + T) where
  bound := h.bound.add k.bound
  deriv {f} hf := by
    let g (s t : ℝ) (x : X) := f (x + s • v + t • w)
    have cg : Continuous (fun p : (ℝ × ℝ) × X => g p.1.1 p.1.2 p.2) := by unfold g; fun_prop
    have ht (s t : ℝ) :
        HasDerivAt (fun u => μ.mean (g s u)) (T (g s t)) t := by
      simpa only [g, add_right_comm _ _ (s • v)] using
        k.derivAt (f := fun x => f (x + s • v)) (by fun_prop) t
    simpa only [LinearMap.add_apply, g, smul_add, ← add_assoc, zero_smul, add_zero] using diag
      (fun s t => μ.mean (g s t)) (fun s t => S (g s t)) (fun s t => T (g s t))
      (fun s t => h.derivAt (f := fun x => f (x + t • w)) (by fun_prop) s)
      ht (h.bound.continuous μ.compact cg) (k.bound.continuous μ.compact cg)

theorem Derivable.add (h : μ.Derivable v) (k : μ.Derivable w) :
    μ.Derivable (v + w) :=
  (h.hasD.add k.hasD).derivable

theorem Derivable.D_add (h : μ.Derivable v) (k : μ.Derivable w) {f : X → ℝ} (hf : Continuous f) :
    μ.D (v + w) f = μ.D v f + μ.D w f :=
  (h.hasD.add k.hasD).eq hf

theorem HasD.smul (h : μ.HasD v T) (c : ℝ) : μ.HasD (c • v) (c • T) where
  bound := h.bound.smul c
  deriv {f} hf := by
    have d : HasDerivAt (fun u : ℝ => μ.mean fun x => f (x + u • v)) (T f) (0 * c) := by
      rw [zero_mul]; exact h.deriv hf
    simpa only [LinearMap.smul_apply, smul_eq_mul, Function.comp_def, mul_smul, one_mul,
      mul_comm (T f) c] using
      d.comp (h := fun u => u * c) 0 ((hasDerivAt_id' _).mul_const c)

theorem Derivable.smul (h : μ.Derivable v) (c : ℝ) :
    μ.Derivable (c • v) :=
  (h.hasD.smul c).derivable

theorem Derivable.D_smul (h : μ.Derivable v) (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    μ.D (c • v) f = c * μ.D v f :=
  (h.hasD.smul c).eq hf

theorem HasD.sum {ι : Type*} {s : Finset ι} {v : ι → X} {T : ι → SFunc X}
    (h : ∀ i ∈ s, μ.HasD (v i) (T i)) :
    μ.HasD (∑ i ∈ s, v i) (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using μ.hasD_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem derivable_sum {ι : Type*} {s : Finset ι} {v : ι → X}
    (h : ∀ i ∈ s, μ.Derivable (v i)) :
    μ.Derivable (∑ i ∈ s, v i) :=
  (HasD.sum (T := fun i => μ.D (v i)) fun i hi => (h i hi).hasD).derivable

theorem D_sum {ι : Type*} {s : Finset ι} {v : ι → X}
    (h : ∀ i ∈ s, μ.Derivable (v i)) {f : X → ℝ} (hf : Continuous f) :
    μ.D (∑ i ∈ s, v i) f = ∑ i ∈ s, μ.D (v i) f := by
  simpa only [LinearMap.sum_apply] using
    (HasD.sum (T := fun i => μ.D (v i)) fun i hi => (h i hi).hasD).eq hf

/-! ## Products -/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ν : Sampler Y} {u : Y} {U : SFunc Y}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem swap (μ : Sampler X) (ν : Sampler Y) (f : X → Y → ℝ)
    (hf : ContinuousOn (fun p => f p.1 p.2) (μ.supp ×ˢ ν.supp)) :
    μ.mean (fun x => ν.mean (fun y => f x y)) =
      ν.mean (fun y => μ.mean (fun x => f x y)) :=
  μ.bound.swap ν.bound μ.compact ν.compact f hf

theorem HasD.prod_left (h : μ.HasD v T) (ν : Sampler Y) :
    (μ.prod ν).HasD (v,0) (T.prod ν.mean) where
  bound := h.bound.prod ν.bound
  deriv {f} hf := by
    have hc : Continuous (fun x => ν.mean fun y => f (x,y)) := ν.continuous hf
    simpa only [prod_mean, SFunc.prod_apply, Prod.smul_mk, Prod.mk_add_mk,
      smul_zero, add_zero] using h.deriv hc

theorem HasD.prod_right (h : ν.HasD u U) (μ : Sampler X) :
    (μ.prod ν).HasD (0,u) (μ.mean.prod U) where
  bound := μ.bound.prod h.bound
  deriv {f} hf := by
    have hc : Continuous (fun y => μ.mean fun x => f (x,y)) :=
      μ.continuous (hf.comp' continuous_swap)
    simp only [prod_mean, SFunc.prod_apply, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    rw [μ.bound.swap h.bound μ.compact ν.compact (fun x y => f (x,y)) hf.continuousOn]
    refine (h.deriv hc).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact μ.swap ν (fun x y => f (x, y + t • u)) (by fun_prop)

theorem HasD.prod (h : μ.HasD v T) (k : ν.HasD u U) :
    (μ.prod ν).HasD (v,u) (T.prod ν.mean + μ.mean.prod U) := by
  simpa using (h.prod_left ν).add (k.prod_right μ)

theorem Derivable.prod (h : μ.Derivable v) (k : ν.Derivable u) :
    (μ.prod ν).Derivable (v,u) :=
  (h.hasD.prod k.hasD).derivable

theorem Derivable.prod_D (h : μ.Derivable v) (k : ν.Derivable u)
    {f : X × Y → ℝ} (hf : Continuous f) :
    (μ.prod ν).D (v,u) f =
      μ.D v (fun x => ν.mean (fun y => f (x,y))) +
        μ.mean (fun x => ν.D u fun y => f (x,y)) :=
  (h.hasD.prod k.hasD).eq hf

/-! ## Convolution -/

theorem HasD.conv_left (h : μ.HasD v T) (σ : Sampler X) :
    (μ.conv σ).HasD v ((T.prod σ.mean).push fun p => p.1 + p.2) := by
  refine (h.prod_left σ).push (by fun_prop) fun p t => ?_
  simp [add_right_comm]

theorem HasD.conv_right (h : μ.HasD v T) (σ : Sampler X) :
    (σ.conv μ).HasD v ((σ.mean.prod T).push fun p => p.1 + p.2) := by
  refine (h.prod_right σ).push (by fun_prop) fun p t => ?_
  simp [add_assoc]

theorem Derivable.conv_left (h : μ.Derivable v) (σ : Sampler X) :
    (μ.conv σ).Derivable v :=
  (h.hasD.conv_left σ).derivable

theorem Derivable.conv_right (h : μ.Derivable v) (σ : Sampler X) :
    (σ.conv μ).Derivable v :=
  (h.hasD.conv_right σ).derivable

theorem Derivable.conv_left_D (h : μ.Derivable v) (σ : Sampler X)
    {f : X → ℝ} (hf : Continuous f) :
    (μ.conv σ).D v f = μ.D v (fun x => σ.mean fun y => f (x+y)) :=
  (h.hasD.conv_left σ).eq hf

theorem Derivable.conv_right_D (h : μ.Derivable v) (σ : Sampler X)
    {f : X → ℝ} (hf : Continuous f) :
    (σ.conv μ).D v f = σ.mean (fun x => μ.D v fun y => f (x+y)) :=
  (h.hasD.conv_right σ).eq hf

/-! ## Locality -/

omit [NormedSpace ℝ X] in
theorem exists_continuous_eqOn {s : Set X} (hs : IsClosed s)
    {f : X → ℝ} (hf : ContinuousOn f s) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn f g s := by
  let f₀ : ContinuousMap s ℝ := ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq hs
  exact ⟨g, g.continuous, fun x hx => DFunLike.congr_fun hg.symm ⟨x,hx⟩⟩

omit [NormedSpace ℝ X] in
theorem exists_continuous_nhds {s : Set X} (hs : IsCompact s) {f : X → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ s, ContinuousAt f x) :
    ∃ g : X → ℝ, Continuous g ∧ f =ᶠ[𝓝ˢ s] g := by
  obtain ⟨u, hu, hsu, h⟩ := hs.exists_isOpen_closure_subset hf
  have hc : ContinuousOn f (closure u) :=
    fun _ hx => (show ContinuousAt f _ from h hx).continuousWithinAt
  obtain ⟨g, hg, he⟩ := exists_continuous_eqOn isClosed_closure hc
  exact ⟨g, hg, mem_nhdsSet_iff_forall.mpr fun _ hx =>
    mem_of_superset (hu.mem_nhds (hsu hx)) fun _ hy => he (subset_closure hy)⟩

theorem HasD.eq_on (h : μ.HasD v T) {f : X → ℝ} (hf : ContinuousOn f μ.supp) :
    μ.D v f = T f := by
  obtain ⟨g,hg,he⟩ := exists_continuous_eqOn μ.compact.isClosed hf
  rw [(μ.bound_D v).congr (fun _ hx => he hx), h.bound.congr (fun _ hx => he hx)]
  exact h.eq hg

theorem shift_mem (v : X) {s : Set X} (hs : IsCompact s) {P : X → Prop}
    (hp : ∀ᶠ x in 𝓝ˢ s, P x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ s, P (x + t • v) := by
  refine hs.eventually_forall_of_forall_eventually fun x hx => ?_
  have ht : Tendsto (fun p => p.2 + p.1 • v) (𝓝 ((0:ℝ),x)) (𝓝 x) := by
    have hc : Continuous (fun p : ℝ × X => p.2 + p.1 • v) := by fun_prop
    simpa using hc.tendsto ((0:ℝ),x)
  exact ht.eventually (mem_nhdsSet_iff_forall.1 hp x hx)

theorem HasD.deriv_near (h : μ.HasD v T) {f : X → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ μ.supp, ContinuousAt f x) :
    HasDerivAt (fun t : ℝ => μ.mean fun x => f (x + t • v)) (T f) 0 := by
  obtain ⟨g,hg,he⟩ := exists_continuous_nhds μ.compact hf
  rw [h.bound.congr he.self_of_nhdsSet]
  refine (h.deriv hg).congr_of_eventuallyEq ?_
  exact (shift_mem v μ.compact he).mono fun _ ht => μ.congr ht

theorem HasD.tendsto_near (h : μ.HasD v T) {f : X → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ μ.supp, ContinuousAt f x) :
    Tendsto (fun t : ℝ => μ.mean (fun x => (f (x + t • v) - f x)/t))
      (𝓝[>] 0) (𝓝 (T f)) := by
  simpa only [SFunc.const_mul, SFunc.sub, div_eq_inv_mul, smul_eq_mul,
    zero_add, zero_smul, add_zero] using (h.deriv_near hf).tendsto_slope_zero_right

/-- Differentiate along a fixed direction, uniformly on a compact set,
when the line derivative exists nearby and is continuous there at each point
of the compact set. Stated for right limits. -/
theorem uniform_diff (v : X) {s : Set X} (hs : IsCompact s) {f g : X → ℝ}
    (hg : ∀ x ∈ s, ContinuousAt g x)
    (hd : ∀ᶠ x in 𝓝ˢ s, HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0) :
    TendstoUniformlyOn (fun (t : ℝ) x => (f (x + t • v) - f x)/t) g (𝓝[>] 0) s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hc : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ s, dist (g x) (g (x + t • v)) < ε := by
    refine hs.eventually_forall_of_forall_eventually fun x hx => ?_
    have ha : Tendsto (fun p => p.2 + p.1 • v) (𝓝 ((0:ℝ),x)) (𝓝 x) := by
      have h : Continuous (fun p : ℝ × X => p.2 + p.1 • v) := by fun_prop
      simpa using h.tendsto ((0:ℝ),x)
    have h := hg x hx
    exact ((h.tendsto.comp (continuous_snd.tendsto _)).dist (h.tendsto.comp ha)).eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hc.and (shift_mem v hs hd))
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht x hx
  have hr' (u : ℝ) (hu : u ∈ Icc 0 t) : dist u 0 < r := by
    simpa [Real.dist_eq, abs_of_nonneg hu.1] using lt_of_le_of_lt hu.2 ht.2
  have hd' (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (fun w : ℝ => f (x + w • v)) (g (x + u • v)) u := by
    have hd₀ : HasDerivAt (fun w : ℝ => f (x + u • v + w • v)) (g (x + u • v)) (u-u) := by
      rw [sub_self]
      exact (h (hr' u hu)).2 x hx
    simpa only [add_assoc, ← add_smul, add_sub_cancel] using hd₀.comp_sub_const u u
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope (fun w => f (x + w • v))
    (fun w => g (x + w • v)) ht.1
    (fun w hw => (hd' w hw).continuousAt.continuousWithinAt)
    (fun w hw => hd' w (Ioo_subset_Icc_self hw))
  simp only [zero_smul, add_zero, sub_zero] at eq
  rw [← eq]
  exact (h (hr' _ (Ioo_subset_Icc_self hu))).1 x hx

/-- For tests admitting a continuous line derivative, the sampler's derivative is
evaluation of the average on that line derivative. -/
theorem Derivable.D_eq_mean (h : μ.Derivable v) {f g : X → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ μ.supp, ContinuousAt f x)
    (hg : ∀ x ∈ μ.supp, ContinuousAt g x)
    (hd : ∀ᶠ x in 𝓝ˢ μ.supp, HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0) :
    μ.D v f = μ.mean g :=
  tendsto_nhds_unique (h.hasD.tendsto_near hf)
    (μ.bound.tendsto (uniform_diff v μ.compact hg hd))

theorem Derivable.D_eq_mean_of_continuous (h : μ.Derivable v) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0) :
    μ.D v f = μ.mean g :=
  h.D_eq_mean (Eventually.of_forall fun _ => hf.continuousAt)
    (fun _ _ => hg.continuousAt) (Eventually.of_forall hd)

end Sampler

/-! ## Functoriality and finite averages -/

theorem SFunc.Bound.sum {X ι : Type*} {K : Set X} {s : Finset ι} {T : ι → SFunc X}
    (h : ∀ i ∈ s, (T i).Bound K) :
    SFunc.Bound (∑ i ∈ s, T i) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact SFunc.bound_zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

namespace Sampler

variable {X Y Z : Type*}
variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

section Topology
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem ext {μ ν : Sampler X} (hs : μ.supp = ν.supp)
    (h : ∀ f, μ.mean f = ν.mean f) : μ = ν := by
  have hm : μ.mean = ν.mean := LinearMap.ext h
  cases μ; cases ν; cases hs; cases hm; rfl

theorem push_comp (μ : Sampler X)
    {φ : X → Y} (hc : Continuous φ) {ψ : Y → Z} (hd : Continuous ψ)
    {ρ : X → Z} (he : Continuous ρ) (h : ∀ x, ψ (φ x) = ρ x) :
    (μ.push φ hc).push ψ hd = μ.push ρ he := by
  have heq : ρ = ψ ∘ φ := funext fun x => (h x).symm
  subst ρ
  exact ext (image_image _ _ _) fun _ => rfl

/-- Uniformly average finitely many samplers. -/
def average (m : ι → Sampler X) : Sampler X where
  supp := ⋃ i, (m i).supp
  compact := isCompact_iUnion fun i => (m i).compact
  mean := (Fintype.card ι : ℝ)⁻¹ • ∑ i, (m i).mean
  range_bound {f a b} h := by
    have hm (i : ι) : (m i).mean f ∈ Icc a b :=
      (m i).range_bound fun x hx => h x (mem_iUnion.mpr ⟨i,hx⟩)
    have hn : 0 < (Fintype.card ι : ℝ) := by positivity
    rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    constructor
    · rw [le_inv_mul_iff₀ hn]
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hm i).1
    · rw [inv_mul_le_iff₀ hn]
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hm i).2

theorem average_supp (m : ι → Sampler X) : (average m).supp = ⋃ i, (m i).supp := by
  rfl

theorem average_mean (m : ι → Sampler X) (f : X → ℝ) :
    (average m).mean f = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (m i).mean f := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

theorem average_equiv {m : ι → Sampler X} {n : κ → Sampler X}
    (e : ι ≃ κ) (h : ∀ i, m i = n (e i)) : average m = average n := by
  refine ext ?_ fun f => ?_
  · simp only [average_supp, h]
    exact e.surjective.iUnion_comp (fun j => (n j).supp)
  · rw [average_mean, average_mean, Fintype.card_congr e]
    exact congrArg _ (Fintype.sum_equiv e _ _ fun i => by rw [h])

theorem push_average (m : ι → Sampler X) {φ : X → Y} (hc : Continuous φ) :
    (average m).push φ hc = average (fun i => (m i).push φ hc) := by
  refine ext ?_ fun f => ?_
  · simp only [average_supp, push_supp, image_iUnion]
  · simp only [average_mean, push_mean]

end Topology

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem HasD.average {m : ι → Sampler X} {T : ι → SFunc X} {v : X}
    (h : ∀ i, (m i).HasD v (T i)) :
    (Sampler.average m).HasD v ((Fintype.card ι : ℝ)⁻¹ • ∑ i, T i) where
  bound :=
    (SFunc.Bound.sum (fun i _ => (h i).bound.mono (subset_iUnion (fun j => (m j).supp) i))).smul _
  deriv {f} hf := by
    simp only [average_mean, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    exact (HasDerivAt.fun_sum fun i _ => (h i).deriv hf).const_mul _

theorem derivable_average {m : ι → Sampler X} {v : X}
    (h : ∀ i, (m i).Derivable v) : (average m).Derivable v :=
  (HasD.average fun i => (h i).hasD).derivable

omit [NormedSpace ℝ X] in
theorem push_conv [NormedAddCommGroup Y]
    (μ ν : Sampler X) {φ : X → Y} (hc : Continuous φ)
    (ha : ∀ x y, φ (x+y) = φ x + φ y) :
    (μ.conv ν).push φ hc = (μ.push φ hc).conv (ν.push φ hc) := by
  refine ext ?_ fun f => ?_
  · simp only [push_supp, conv_supp, image_image, ha]
    apply Subset.antisymm
    · rintro _ ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
      exact ⟨(φ x,φ y), ⟨⟨x,hx,rfl⟩, ⟨y,hy,rfl⟩⟩, rfl⟩
    · rintro _ ⟨⟨x',y'⟩, ⟨hx,hy⟩, rfl⟩
      change x' ∈ _ at hx
      change y' ∈ _ at hy
      obtain ⟨x,hx,rfl⟩ := hx
      obtain ⟨y,hy,rfl⟩ := hy
      exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩
  · simp only [push_mean, conv_mean, ha]

end Sampler
end OAI.NumberTheory.BSD.C10
