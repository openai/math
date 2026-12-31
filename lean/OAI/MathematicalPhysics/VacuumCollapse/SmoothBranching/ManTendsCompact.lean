module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniformizing local convergence on compact sets and linear estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

section

variable {ι X : Type*} {l : Filter ι} [TopologicalSpace X] {K : Set X}

lemma Extensions.Filter.Eventually.all_of_nhdsSet {p : ι × X → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z) :
    ∀ᶠ i in l, ∀ x ∈ K, p (i, x) :=
  h.curry.mono fun _ h => h.self_of_nhdsSet

open Extensions

lemma Extensions.IsCompact.eventually_all (hK : IsCompact K) {p : ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, p i x := by
  have h' : ∀ᶠ z in l ×ˢ 𝓝ˢ K, p z.1 z.2 := hK.mem_prod_nhdsSet_of_forall h
  exact h'.all_of_nhdsSet

/-- Uniform eventual conclusion on a compact set, from local uniformity within. -/
lemma Extensions.IsCompact.eventually_forall_within (hK : IsCompact K) {P : ι → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p in l ×ˢ 𝓝[K] x, P p.1 p.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  have : ∀ᶠ i in l, ∀ x ∈ K, x ∈ K → P i x := by
    refine hK.eventually_all fun x hx => ?_
    obtain ⟨u, hu, v, hv, he⟩ := eventually_prod_iff.mp (h x hx)
    exact eventually_prod_iff.mpr
      ⟨_, hu, _, eventually_nhdsWithin_iff.mp hv, fun {_} hi {_} hx ht => he hi (hx ht)⟩
  exact this.mono fun _ hi x hx => hi x hx hx

variable {B : Type*} [Preorder B] [Nonempty B] [IsDirectedOrder B]

lemma Extensions.IsCompact.exists_uniform_bound (hK : IsCompact K) {p : B → ι × X → Prop}
    (hp : Monotone p)
    (h : ∀ x ∈ K, ∃ b, ∀ᶠ z in l ×ˢ 𝓝 x, p b z) :
    ∃ b, ∀ᶠ z in l ×ˢ 𝓝ˢ K, p b z := by
  have H : ∀ᶠ w in (atTop ×ˢ l) ×ˢ 𝓝ˢ K, p w.1.1 (w.1.2, w.2) := by
    refine hK.mem_prod_nhdsSet_of_forall (fun x hx => ?_)
    obtain ⟨b, hb⟩ := h x hx
    have : ∀ᶠ w in atTop ×ˢ l ×ˢ 𝓝 x, p w.1 w.2 :=
      eventually_prod_iff.mpr
        ⟨_, eventually_ge_atTop b, _, hb, fun {_} hb {_} hz => hp hb _ hz⟩
    exact tendsto_prodAssoc.eventually this
  have H' : ∀ᶠ w in atTop ×ˢ l ×ˢ 𝓝ˢ K, p w.1 w.2 := tendsto_prodAssoc_symm.eventually H
  exact H'.curry.exists

lemma Extensions.IsCompact.exists_uniform_le (hK : IsCompact K) {f : ι × X → B}
    (h : ∀ x ∈ K, ∃ b, ∀ᶠ z in l ×ˢ 𝓝 x, f z ≤ b) :
    ∃ b, ∀ᶠ z in l ×ˢ 𝓝ˢ K, f z ≤ b :=
  hK.exists_uniform_bound (fun _ _ hb _ hz => hz.trans hb) h

end

section

section

variable {ι X Y : Type*} {l : Filter ι} [UniformSpace Y]
  {f : ι → X → Y} {f₀ : X → Y}

lemma tendstoUniformlyOnFilter_iff {a : Filter X} {b : Y}
    (h : Tendsto f₀ a (𝓝 b)) :
    TendstoUniformlyOnFilter f f₀ l a ↔
      Tendsto (fun z => f z.1 z.2) (l ×ˢ a) (𝓝 b) := by
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  have h' := h.comp (tendsto_snd (f := l))
  exact ⟨h'.congr_uniformity, fun hf =>
    (h'.prodMk_nhds hf).mono_right (nhds_le_uniformity _)⟩

variable [TopologicalSpace X] {K : Set X}

lemma tendstoUniformlyOnFilter_nhdsSet_iff (hK : IsCompact K)
    (h : ∀ x ∈ K, ContinuousAt f₀ x) :
    TendstoUniformlyOnFilter f f₀ l (𝓝ˢ K) ↔
      ∀ x ∈ K, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)) := by
  simp only [tendstoUniformlyOnFilter_iff_tendsto, hK.prod_nhdsSet_eq_biSup, tendsto_iSup]
  exact forall₂_congr fun x hx => tendstoUniformlyOnFilter_iff_tendsto.symm.trans
    (tendstoUniformlyOnFilter_iff (h x hx))

end

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ι : Type*} {l : Filter ι} {n m : ℕ∞ω}
  {f : ι → E → F} {f₀ : E → F} {x : E}

variable {K s : Set E}

lemma TendsCAt.uniform (h : TendsCAt n l f f₀ x) :
    TendstoUniformlyOnFilter f f₀ l (𝓝 x) :=
  (tendstoUniformlyOnFilter_iff h.contDiffAt.continuousAt).mpr h.tendsto

lemma TendsCAt.uniform_jet (h : TendsCAt n l f f₀ x) {k : ℕ} (hk : k ≤ n) :
    TendstoUniformlyOnFilter (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k f₀) l (𝓝 x) :=
  (tendstoUniformlyOnFilter_iff
    (h.contDiffAt.continuousAt_iteratedFDeriv hk)).mpr (h.tendsto_jet _ hk)

namespace TendsCOn
open Extensions

lemma mono (h : TendsCOn n l f f₀ s) (hK : K ⊆ s) :
    TendsCOn n l f f₀ K :=
  fun x hx => h x (hK hx)

lemma of_le (h : TendsCOn n l f f₀ s) (hm : m ≤ n) :
    TendsCOn m l f f₀ s :=
  fun x hx => (h x hx).of_le hm

lemma reindex {ι' : Type*} {k : Filter ι'} {a : ι' → ι}
    (h : TendsCOn n l f f₀ s) (ha : Tendsto a k l) :
    TendsCOn n k (fun i => f (a i)) f₀ s :=
  fun x hx => (h x hx).reindex ha

lemma contDiffOn (h : TendsCOn n l f f₀ s) :
    ContDiffOn ℝ n f₀ s :=
  fun x hx => (h x hx).contDiffAt.contDiffWithinAt

lemma eventually_contDiffAt (h : TendsCOn n l f f₀ K) (hK : IsCompact K)
    (hm : m ≤ n) (hfin : m ≠ ∞) :
    ∀ᶠ z in l ×ˢ 𝓝ˢ K, ContDiffAt ℝ m (f z.1) z.2 :=
  hK.mem_prod_nhdsSet_of_forall fun x hx => (h x hx).eventually_contDiffAt hm hfin

lemma eventually_contDiffOn (h : TendsCOn n l f f₀ K) (hK : IsCompact K)
    (hm : m ≤ n) (hfin : m ≠ ∞) :
    ∀ᶠ i in l, ContDiffOn ℝ m (f i) K :=
  (h.eventually_contDiffAt hK hm hfin).all_of_nhdsSet.mono
    fun _ hi x hx => (hi x hx).contDiffWithinAt

lemma uniform (h : TendsCOn n l f f₀ K) (hK : IsCompact K) :
    TendstoUniformlyOnFilter f f₀ l (𝓝ˢ K) :=
  (tendstoUniformlyOnFilter_nhdsSet_iff hK
    (fun x hx => (h x hx).contDiffAt.continuousAt)).mpr fun x hx => (h x hx).tendsto

lemma uniform_jet (h : TendsCOn n l f f₀ K) (hK : IsCompact K) {k : ℕ} (hk : k ≤ n) :
    TendstoUniformlyOnFilter (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k f₀) l (𝓝ˢ K) :=
  (tendstoUniformlyOnFilter_nhdsSet_iff hK
    (fun x hx => (h x hx).contDiffAt.continuousAt_iteratedFDeriv hk)).mpr
      fun x hx => (h x hx).tendsto_jet _ hk

lemma tendstoUniformlyOn (h : TendsCOn n l f f₀ K) (hK : IsCompact K) :
    TendstoUniformlyOn f f₀ l K :=
  ((h.uniform hK).mono_right principal_le_nhdsSet).tendstoUniformlyOn

lemma tendstoUniformlyOn_jet (h : TendsCOn n l f f₀ K) (hK : IsCompact K)
    {k : ℕ} (hk : k ≤ n) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k f₀) l K :=
  ((h.uniform_jet hK hk).mono_right principal_le_nhdsSet).tendstoUniformlyOn

lemma tendstoLocallyUniformlyOn (h : TendsCOn n l f f₀ s) :
    TendstoLocallyUniformlyOn f f₀ l s :=
  tendstoLocallyUniformlyOn_iff_filter.mpr
    fun x hx => (h x hx).uniform.mono_right nhdsWithin_le_nhds

lemma tendstoLocallyUniformlyOn_jet (h : TendsCOn n l f f₀ s) {k : ℕ} (hk : k ≤ n) :
    TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k f₀) l s :=
  tendstoLocallyUniformlyOn_iff_filter.mpr
    fun x hx => ((h x hx).uniform_jet hk).mono_right nhdsWithin_le_nhds

end TendsCOn

lemma TendsCAt.of_uniform (hK : K ∈ 𝓝 x) (h₀ : ContDiffAt ℝ n f₀ x)
    (hd : ∀ m : ℕ∞ω, m ≤ n → m ≠ ∞ → ∀ᶠ i in l, ContDiffOn ℝ m (f i) K)
    (hu : ∀ k : ℕ, k ≤ n →
      TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
        (iteratedFDeriv ℝ k f₀) l K) :
    TendsCAt n l f f₀ x := by
  refine ⟨h₀, fun hm hfin => ?_, fun k hk => ?_⟩
  · filter_upwards [tendsto_fst.eventually (hd _ hm hfin),
      tendsto_snd.eventually (eventually_eventually_nhds.mpr hK)] with z hi hz
    exact hi.contDiffAt hz
  · exact (tendstoUniformlyOnFilter_iff (h₀.continuousAt_iteratedFDeriv hk)).mp
      ((hu _ hk).tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hK))

/-- Compact-open criterion on open sets with locally compact domain. -/
lemma tendsCOn_iff_compact [LocallyCompactSpace E] (hs : IsOpen s) :
    TendsCOn n l f f₀ s ↔
      ContDiffOn ℝ n f₀ s ∧
      ∀ K : Set E, K ⊆ s → IsCompact K →
        (∀ m : ℕ∞ω, m ≤ n → m ≠ ∞ → ∀ᶠ i in l, ContDiffOn ℝ m (f i) K) ∧
        ∀ k : ℕ, k ≤ n →
          TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
            (iteratedFDeriv ℝ k f₀) l K := by
  constructor
  · intro h
    refine ⟨h.contDiffOn, fun K hKs hK => ?_⟩
    exact ⟨fun _ => (h.mono hKs).eventually_contDiffOn hK,
      fun _ => (h.mono hKs).tendstoUniformlyOn_jet hK⟩
  · rintro ⟨h₀, h⟩ x hx
    obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_between isCompact_singleton hs
      (Set.singleton_subset_iff.mpr hx)
    obtain ⟨hd, hu⟩ := h K hKs hK
    exact .of_uniform (mem_interior_iff_mem_nhds.mp (hxK rfl))
      (h₀.contDiffAt (hs.mem_nhds hx)) hd hu

end

/-! ## Linear estimates for converging maps
Auxiliary results particularly useful when passing strict first-variation inequalities
to nearby metrics. See e.g. Crease.Guide's timelike displacement lemma (Id3.1).
-/

open Set Metric

section
namespace TendsCAt

variable {E F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {f : ι → E → F} {g : E → F} {x : E}

/-- On a small ball, maps are uniformly approximated by the derivative of the limit. -/
theorem approximatesLinear (h : TendsCAt 1 l f g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ᶠ i in l, ∀ y ∈ closedBall x R, ∀ z ∈ closedBall x R,
      ‖f i z - f i y - fderiv ℝ g x (z - y)‖ ≤ ε * ‖z - y‖ := by
  have hl := (h.fderiv_right (m := 0) (by simp)).tendsto
  have he := hl.eventually (closedBall_mem_nhds _ hε)
  obtain ⟨_, hi, _, hy, hp⟩ := eventually_prod_iff.mp
    ((h.eventually_contDiffAt le_rfl (by simp)).and he)
  obtain ⟨R, hR, hr⟩ := nhds_basis_closedBall.mem_iff.mp hy
  refine ⟨R, hR, hi.mono fun i hi' y hy' z hz =>
    (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le'
      (fun _ hw => (hp hi' (hr hw)).1.differentiableAt one_ne_zero)
      (fun _ hw => ?_) hy' hz⟩
  rw [← dist_eq_norm_sub]
  exact (hp hi' (hr hw)).2

open Asymptotics

theorem isLittleO (h : TendsCAt 1 l f g x)
    {y z : ι → E} (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x)) :
    (fun i => f i (z i) - f i (y i) - fderiv ℝ g x (z i - y i)) =o[l] (fun i => z i - y i) := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨R, hR, he⟩ := h.approximatesLinear hε
  have hR' := closedBall_mem_nhds x hR
  filter_upwards [he, hy.eventually hR', hz.eventually hR'] with i hi yi zi
  exact hi _ yi _ zi

/-- First-order blowup of a difference (the inputs need not approach `x` on the same scale
as their difference). -/
theorem tendsto_smul_sub (h : TendsCAt 1 l f g x)
    {y z : ι → E} {c : ι → ℝ} {v : E}
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hv : Tendsto (fun i => c i • (z i - y i)) l (𝓝 v)) :
    Tendsto (fun i => c i • (f i (z i) - f i (y i))) l (𝓝 (fderiv ℝ g x v)) := by
  have herr := (isBigO_refl c l).smul_isLittleO (h.isLittleO hy hz)
  have hzero := herr.norm_right.tendsto_zero_of_tendsto hv.norm
  have hlin := ((fderiv ℝ g x).continuous.tendsto _).comp hv
  simpa only [Function.comp_apply, map_smul, map_sub, smul_sub, sub_add_cancel, zero_add] using
    hzero.add hlin

/-- First-order displacement variant. -/
theorem tendsto_slope (h : TendsCAt 1 l f g x)
    {y v : ι → E} {t : ι → ℝ} {w : E}
    (hy : Tendsto y l (𝓝 x)) (hv : Tendsto v l (𝓝 w)) (ht : Tendsto t l (𝓝[≠] 0)) :
    Tendsto (fun i => (t i)⁻¹ • (f i (y i + t i • v i) - f i (y i))) l
      (𝓝 (fderiv ℝ g x w)) := by
  refine h.tendsto_smul_sub (c := fun i => (t i)⁻¹) hy ?_ (hv.congr' ?_)
  · simpa only [zero_smul, add_zero] using
      hy.add ((ht.mono_right nhdsWithin_le_nhds).smul hv)
  · filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    rw [add_sub_cancel_left, inv_smul_smul₀ (show t i ≠ 0 from hi)]

end TendsCAt
end

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- To verify a continuous derivative, one can test through a norming family. -/
lemma hasFDerivAt_of_norming {ι : Type*} (p : ι → F →L[ℝ] G) (hp : ∀ i, ‖p i‖ ≤ 1)
    (hn : ∀ v c, 0 ≤ c → (∀ i, ‖p i v‖ ≤ c) → ‖v‖ ≤ c)
    {f : E → F} {D : E → E →L[ℝ] F} {x : E}
    (hc : ContinuousAt D x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ i, HasFDerivAt (p i ∘ f) (p i ∘L D y) y) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (hd.and (Metric.tendsto_nhds.mp hc ε hε))
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply hn _ _ (mul_nonneg hε.le (norm_nonneg _))
  intro i
  rw [map_sub, map_sub]
  refine (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := p i ∘L D x)
    (fun z hz => ((h hz).1 i).hasFDerivWithinAt)
    ?_ (mem_ball_self hr) hy
  intro z hz
  rw [← ContinuousLinearMap.comp_sub]
  refine ((p i).opNorm_comp_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hp i)).trans ?_)
  rw [← dist_eq_norm]
  exact (h hz).2.le

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
