module

public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C10

abbrev SFunc (X : Type*) := (X → ℝ) →ₗ[ℝ] ℝ

namespace SFunc

variable {X Y : Type*}

theorem add (T : SFunc X) (f g : X → ℝ) :
    T (fun x => f x + g x) = T f + T g :=
  map_add T f g

theorem sub (T : SFunc X) (f g : X → ℝ) :
    T (fun x => f x - g x) = T f - T g :=
  map_sub T f g

theorem zero (T : SFunc X) :
    T (fun _ => 0) = 0 :=
  map_zero T

theorem neg (T : SFunc X) (f : X → ℝ) :
    T (fun x => -f x) = -T f :=
  map_neg T f

theorem const_mul (T : SFunc X) (c : ℝ) (f : X → ℝ) :
    T (fun x => c * f x) = c * T f :=
  map_smul T c f

theorem mul_const (T : SFunc X) (c : ℝ) (f : X → ℝ) :
    T (fun x => f x * c) = T f * c := by
  simpa only [mul_comm c] using T.const_mul c f

theorem div_const (T : SFunc X) (c : ℝ) (f : X → ℝ) :
    T (fun x => f x / c) = T f / c := by
  simp only [div_eq_mul_inv, mul_const]

theorem sum (T : SFunc X) {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    T (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, T (f i) := by
  simpa only [← Finset.sum_apply] using map_sum T f s

theorem congr (T : SFunc X) {f g : X → ℝ} (h : ∀ x, f x = g x) :
    T f = T g :=
  congrArg T (funext h)

/-- Transport a functional by a map. -/
def push (T : SFunc X) (φ : X → Y) : SFunc Y where
  toFun f := T fun x => f (φ x)
  map_add' f g := T.add (fun x => f (φ x)) (fun x => g (φ x))
  map_smul' c f := T.const_mul c fun x => f (φ x)

/-- Two-stage functional, left outside, right inside. -/
def prod (S : SFunc X) (T : SFunc Y) : SFunc (X × Y) where
  toFun f := S fun x => T fun y => f (x,y)
  map_add' := by simp only [Pi.add_apply, add, implies_true]
  map_smul' := by simp [const_mul]

theorem push_apply (T : SFunc X) (φ : X → Y) (f : Y → ℝ) :
    T.push φ f = T fun x => f (φ x) :=
  rfl

theorem prod_apply (S : SFunc X) (T : SFunc Y) (f : X × Y → ℝ) :
    S.prod T f = S fun x => T fun y => f (x,y) :=
  rfl

/-- The functional is supported in K and bounded on the unit sup ball there. -/
def Bound (T : SFunc X) (K : Set X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ⦃r : ℝ⦄ ⦃f : X → ℝ⦄,
    0 ≤ r → (∀ x ∈ K, |f x| ≤ r) → |T f| ≤ C * r

variable {S T : SFunc X} {K K' : Set X}

theorem bound_zero (K : Set X) : Bound 0 K := by
  refine ⟨1, one_pos, fun _ _ hr _ => ?_⟩
  simpa only [LinearMap.zero_apply, abs_zero, one_mul]

theorem Bound.mono (h : T.Bound K) (hk : K ⊆ K') : T.Bound K' := by
  obtain ⟨C, hc, hC⟩ := h
  exact ⟨C, hc, fun _ _ hr hf => hC hr fun x hx => hf x (hk hx)⟩

theorem Bound.congr (h : T.Bound K) {f g : X → ℝ}
    (hf : ∀ x ∈ K, f x = g x) : T f = T g := by
  obtain ⟨C, _, hC⟩ := h
  simpa [sub_eq_zero] using hC (f := f - g) (le_refl 0) (fun x hx => by simp [hf x hx])

theorem Bound.add (h : S.Bound K) (k : T.Bound K) : Bound (S + T) K := by
  obtain ⟨C, hc, hC⟩ := h
  obtain ⟨D, hd, hD⟩ := k
  refine ⟨C + D, add_pos hc hd, fun _ _ hr hf => ?_⟩
  rw [LinearMap.add_apply, add_mul]
  exact (abs_add_le ..).trans (add_le_add (hC hr hf) (hD hr hf))

theorem Bound.smul (h : T.Bound K) (c : ℝ) : Bound (c • T) K := by
  obtain ⟨C, hc, hC⟩ := h
  refine ⟨|c| * C + 1, by positivity, fun _ _ hr hf => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, add_mul, one_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hC hr hf) (abs_nonneg c)).trans
    (le_add_of_nonneg_right hr)

theorem Bound.push (h : T.Bound K) (φ : X → Y) : (T.push φ).Bound (φ '' K) := by
  obtain ⟨C, hc, hC⟩ := h
  exact ⟨C, hc, fun r f hr hf =>
    hC (f := fun x => f (φ x)) hr fun x hx => hf _ ⟨x, hx, rfl⟩⟩

theorem Bound.prod {U : SFunc Y} {L : Set Y} (h : S.Bound K) (k : U.Bound L) :
    (S.prod U).Bound (K ×ˢ L) := by
  obtain ⟨C, hc, hC⟩ := h
  obtain ⟨D, hd, hD⟩ := k
  refine ⟨C * D, mul_pos hc hd, fun _ _ hr hf => ?_⟩
  rw [prod_apply, mul_assoc]
  exact hC (mul_nonneg hd.le hr) fun x hx => hD hr fun y hy => hf _ ⟨hx, hy⟩

theorem Bound.tendsto (h : T.Bound K)
    {F : Y → X → ℝ} {f : X → ℝ} {l : Filter Y}
    (hf : TendstoUniformlyOn F f l K) :
    Tendsto (fun i => T (F i)) l (𝓝 (T f)) := by
  obtain ⟨C, hc, hC⟩ := h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr, hr'⟩ := exists_between (div_pos hε hc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf r hr] with i hi
  rw [dist_comm, Real.dist_eq, ← map_sub]
  exact lt_of_le_of_lt (hC hr.le fun x hx => (hi x hx).le)
    ((lt_div_iff₀' hc).1 hr')

variable [TopologicalSpace X]

/-- Around each point of a compact set, to uniform on that set. -/
theorem patch {l : Filter Y} (hK : IsCompact K) {P : Y → X → Prop}
    (hp : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝[K] x, P p.1 p.2) :
    ∀ᶠ y in l, ∀ x ∈ K, P y x := by
  suffices h : ∀ᶠ p in l ×ˢ 𝓝ˢ K, p.2 ∈ K → P p.1 p.2 from
    h.curry.mono fun _ hx _ hy => hx.self_of_nhdsSet _ hy hy
  refine hK.mem_prod_nhdsSet_of_forall fun x hx => ?_
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 (hp x hx)
  obtain ⟨u, hu, hut⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ht
  exact mem_prod_iff.2 ⟨s, hs, u, hu, fun _ hp hx => hst ⟨hp.1, hut ⟨hp.2, hx⟩⟩⟩

theorem uniform {Z : Type*} [PseudoMetricSpace Z] {F : Y → X → Z} {f : X → Z}
    {l : Filter Y} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hF : ∀ x ∈ K, Tendsto (fun p => F p.1 p.2) (l ×ˢ 𝓝[K] x) (𝓝 (f x))) :
    TendstoUniformlyOn F f l K := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => patch hK fun x hx => ?_
  have h : Tendsto (fun p => f p.2) (l ×ˢ 𝓝[K] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  exact (h.dist (hF x hx)).eventually (gt_mem_nhds (by simpa))

variable [TopologicalSpace Y]

theorem uniform_of_continuousOn {Z : Type*} [PseudoMetricSpace Z] {F : Y → X → Z}
    {s : Set Y} {y : Y} (hK : IsCompact K)
    (hF : ContinuousOn (fun p => F p.1 p.2) (s ×ˢ K)) (hy : y ∈ s) :
    TendstoUniformlyOn F (F y) (𝓝[s] y) K := by
  refine uniform hK ?_ fun x hx => ?_
  · exact hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hy, hx⟩)
  · rw [← nhdsWithin_prod_eq]
    exact hF (y,x) ⟨hy, hx⟩

theorem Bound.continuousOn (h : T.Bound K) (hK : IsCompact K)
    {F : Y → X → ℝ} {s : Set Y}
    (hF : ContinuousOn (fun p => F p.1 p.2) (s ×ˢ K)) :
    ContinuousOn (fun y => T (F y)) s :=
  fun _ hy => h.tendsto (uniform_of_continuousOn hK hF hy)

theorem Bound.continuous (h : T.Bound K) (hK : IsCompact K)
    {F : Y → X → ℝ} (hF : Continuous (fun p : Y × X => F p.1 p.2)) :
    Continuous (fun y => T (F y)) :=
  continuousOn_univ.mp (h.continuousOn hK hF.continuousOn)

end SFunc

/-- A positive normalized average (on functions bounded on the support), extended
linearly to all functions. The named support may be any compact set guaranteed
sufficient; no minimality. -/
structure Sampler (X : Type*) [TopologicalSpace X] where
  supp : Set X
  compact : IsCompact supp
  mean : SFunc X
  range_bound {f : X → ℝ} {a b : ℝ} :
    (∀ x ∈ supp, f x ∈ Icc a b) → mean f ∈ Icc a b

namespace Sampler

variable {X Y : Type*}

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] (μ : Sampler X) (ν : Sampler Y)

theorem supp_nonempty : μ.supp.Nonempty := by
  by_contra h
  obtain ⟨hl, hu⟩ := μ.range_bound (f := fun _ => 0) (a := 1) (b := 0)
    (fun x hx => (h ⟨x,hx⟩).elim)
  exact one_pos.not_ge (hl.trans hu)

theorem abs_mean_le {f : X → ℝ} {r : ℝ}
    (h : ∀ x ∈ μ.supp, |f x| ≤ r) : |μ.mean f| ≤ r :=
  abs_le.mpr (μ.range_bound fun x hx => abs_le.mp (h x hx))

theorem bound : μ.mean.Bound μ.supp :=
  ⟨1, one_pos, fun _ _ _ h => (μ.abs_mean_le h).trans (one_mul _).ge⟩

theorem congr {f g : X → ℝ} (h : ∀ x ∈ μ.supp, f x = g x) :
    μ.mean f = μ.mean g :=
  μ.bound.congr h

@[simp] theorem mean_const (c : ℝ) : μ.mean (fun _ => c) = c := by
  have h := μ.range_bound (f := fun _ => c) fun _ _ => ⟨le_rfl, le_rfl⟩
  exact h.2.antisymm h.1

theorem mean_mono_of_sub {f g : X → ℝ} {b : ℝ}
    (hfg : ∀ x ∈ μ.supp, g x - f x ≤ b) (h : ∀ x ∈ μ.supp, f x ≤ g x) :
    μ.mean f ≤ μ.mean g := by
  rw [← sub_nonneg, ← map_sub]
  exact (μ.range_bound fun x hx => ⟨sub_nonneg.mpr (h x hx), hfg x hx⟩).1

theorem mean_mono {f g : X → ℝ} (hf : ContinuousOn f μ.supp)
    (hg : ContinuousOn g μ.supp) (h : ∀ x ∈ μ.supp, f x ≤ g x) :
    μ.mean f ≤ μ.mean g := by
  obtain ⟨b, hb⟩ := (μ.compact.image_of_continuousOn (hg.sub hf)).bddAbove
  exact μ.mean_mono_of_sub (fun x hx => hb ⟨x,hx,rfl⟩) h

theorem continuous {F : Y → X → ℝ} (hF : Continuous (fun p : Y × X => F p.1 p.2)) :
    Continuous (fun y => μ.mean (F y)) :=
  μ.bound.continuous μ.compact hF

theorem continuousOn {F : Y → X → ℝ} {s : Set Y}
    (hF : ContinuousOn (fun p => F p.1 p.2) (s ×ˢ μ.supp)) :
    ContinuousOn (fun y => μ.mean (F y)) s :=
  μ.bound.continuousOn μ.compact hF

def dirac (x : X) : Sampler X where
  supp := {x}
  compact := isCompact_singleton
  mean := LinearMap.proj x
  range_bound h := h x rfl

@[simp] theorem dirac_supp (x : X) : (dirac x).supp = {x} := rfl

@[simp] theorem dirac_mean (x : X) (f : X → ℝ) : (dirac x).mean f = f x := rfl

def prod : Sampler (X × Y) where
  supp := μ.supp ×ˢ ν.supp
  compact := μ.compact.prod ν.compact
  mean := μ.mean.prod ν.mean
  range_bound {f} _ _ h :=
    μ.range_bound (f := fun x => ν.mean (fun y => f (x,y))) fun x hx =>
      ν.range_bound fun y hy => h (x,y) ⟨hx,hy⟩

theorem prod_supp : (μ.prod ν).supp = μ.supp ×ˢ ν.supp := rfl

theorem prod_mean (f : X × Y → ℝ) :
    (μ.prod ν).mean f = μ.mean fun x => ν.mean fun y => f (x,y) :=
  rfl

def push (φ : X → Y) (hc : Continuous φ := by fun_prop) : Sampler Y where
  supp := φ '' μ.supp
  compact := μ.compact.image hc
  mean := μ.mean.push φ
  range_bound {f} _ _ h :=
    μ.range_bound (f := fun x => f (φ x)) fun x hx => h _ ⟨x,hx,rfl⟩

theorem push_supp (φ : X → Y) (hc : Continuous φ) :
    (μ.push φ hc).supp = φ '' μ.supp :=
  rfl

theorem push_mean (φ : X → Y) (hc : Continuous φ) (f : Y → ℝ) :
    (μ.push φ hc).mean f = μ.mean fun x => f (φ x) :=
  rfl

end Topology

variable [NormedAddCommGroup X] (μ ν : Sampler X)

def conv : Sampler X :=
  (μ.prod ν).push fun p => p.1 + p.2

theorem conv_supp : (μ.conv ν).supp = (fun p => p.1 + p.2) '' (μ.supp ×ˢ ν.supp) :=
  rfl

theorem conv_mean (f : X → ℝ) :
    (μ.conv ν).mean f = μ.mean fun x => ν.mean fun y => f (x + y) :=
  rfl

variable [NormedSpace ℝ X]

/-- Translation of the sampler along v has derivative T, tested on continuous
functions. Sign convention: forward translation of the points, so on smooth tests
we average the directional derivative with **positive** sign. -/
structure HasD (v : X) (T : SFunc X) : Prop where
  bound : T.Bound μ.supp
  deriv {f : X → ℝ} : Continuous f →
    HasDerivAt (fun t : ℝ => μ.mean fun x => f (x + t • v)) (T f) 0

def Derivable (v : X) : Prop :=
  ∃ T, μ.HasD v T

theorem hasD_zero : μ.HasD 0 0 where
  bound := SFunc.bound_zero _
  deriv {f} _ := by
    simp only [smul_zero, add_zero, LinearMap.zero_apply]
    exact hasDerivAt_const _ _

theorem derivable_zero : μ.Derivable 0 := ⟨0, μ.hasD_zero⟩

open Classical in
/-- A bounded functional giving the translation derivative (when it exists).
The value on a continuous test then depends on no choice. -/
@[no_expose] def D (v : X) : SFunc X :=
  if v = 0 then 0 else if h : μ.Derivable v then h.choose else 0

@[simp] theorem D_zero : μ.D 0 = 0 := by simp [D]

variable {μ} {v : X} {T : SFunc X}

theorem HasD.derivable (h : μ.HasD v T) : μ.Derivable v :=
  ⟨T,h⟩

theorem Derivable.hasD (h : μ.Derivable v) : μ.HasD v (μ.D v) := by
  by_cases hv : v = 0
  · rw [hv, D_zero]
    exact μ.hasD_zero
  · rw [D, ite_eq_right hv, dite_eq_left h]
    exact h.choose_spec

theorem Derivable.deriv (h : μ.Derivable v) {f : X → ℝ} (hf : Continuous f) :
    HasDerivAt (fun t : ℝ => μ.mean fun x => f (x + t • v)) (μ.D v f) 0 :=
  h.hasD.deriv hf

theorem HasD.eq (h : μ.HasD v T) {f : X → ℝ} (hf : Continuous f) : μ.D v f = T f :=
  (h.derivable.deriv hf).unique (h.deriv hf)

theorem D_of_not_derivable (h : ¬ μ.Derivable v) : μ.D v = 0 := by simp [D,h]

variable (μ)

theorem bound_D (v : X) : (μ.D v).Bound μ.supp := by
  by_cases h : μ.Derivable v
  · exact h.hasD.bound
  rw [D_of_not_derivable h]
  exact SFunc.bound_zero _

@[simp] theorem D_const (v : X) (c : ℝ) : μ.D v (fun _ => c) = 0 := by
  by_cases h : μ.Derivable v
  · exact (h.deriv (continuous_const (y := c))).unique (hasDerivAt_const _ _)
  rw [D_of_not_derivable h, LinearMap.zero_apply]

variable {μ}
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem HasD.push (h : μ.HasD v T) {φ : X → Y} (hc : Continuous φ) {w : Y}
    (ht : ∀ x (t : ℝ), φ (x + t • v) = φ x + t • w) :
    (μ.push φ hc).HasD w (T.push φ) where
  bound := h.bound.push φ
  deriv {f} hf := by
    simpa only [push_mean, SFunc.push_apply, ht] using h.deriv (hf.comp' hc)

theorem Derivable.push (h : μ.Derivable v) {φ : X → Y} (hc : Continuous φ) {w : Y}
    (ht : ∀ x (t : ℝ), φ (x + t • v) = φ x + t • w) :
    (μ.push φ hc).Derivable w :=
  (h.hasD.push hc ht).derivable

theorem Derivable.push_D (h : μ.Derivable v) {φ : X → Y} (hc : Continuous φ) {w : Y}
    (ht : ∀ x (t : ℝ), φ (x + t • v) = φ x + t • w) {f : Y → ℝ} (hf : Continuous f) :
    (μ.push φ hc).D w f = μ.D v fun x => f (φ x) :=
  (h.hasD.push hc ht).eq hf

end Sampler

end OAI.NumberTheory.BSD.C10
