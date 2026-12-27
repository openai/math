module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Surface
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Lipschitz API, good metrics -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology Metric
open scoped NNReal

variable {M N P : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]

section
variable {f : M → N} {g : N → P} {x : M} {K : ℝ≥0}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.LipschitzWith.lipAt (hf : LipschitzWith K f) : LipAt f x :=
  ⟨K,univ,univ_mem,hf.lipschitzOnWith⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.LipschitzOnWith.lipAt {s : Set M} (hf : LipschitzOnWith K f s) (h : s ∈ 𝓝 x) :
    LipAt f x := ⟨K,s,h,hf⟩


lemma lipAt_id : LipAt id x := LipschitzWith.id.lipAt

lemma lipAt_const {y : N} : LipAt (fun _ ↦ y) x := (LipschitzWith.const y).lipAt

lemma locallyLipschitz_iff_lipAt : LocallyLipschitz f ↔ ∀ x, LipAt f x := Iff.rfl

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.LocallyLipschitz.lipAt (h : LocallyLipschitz f) (x : M) : LipAt f x := h x

lemma locallyLipschitzOn_of_lipAt {s : Set M} (hf : ∀ x ∈ s, LipAt f x) :
    LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨K,t,ht,h⟩ := hf x hx
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,h⟩

lemma lipschitz_compact {s : Set M} (hs : IsCompact s) (hf : ∀ x ∈ s, LipAt f x) :
    ∃ K, LipschitzOnWith K f s :=
  (locallyLipschitzOn_of_lipAt hf).exists_lipschitzOnWith_of_compact hs

lemma lipschitz_compactSpace [CompactSpace M] (hf : ∀ x, LipAt f x) :
    ∃ K, LipschitzWith K f := by
  simpa using lipschitz_compact isCompact_univ (fun x _ ↦ hf x)

lemma LipAt.continuousAt (h : LipAt f x) : ContinuousAt f x := by
  obtain ⟨K,s,hs,h⟩ := h
  exact h.continuousOn.continuousAt hs

lemma LipAt.eventually (h : LipAt f x) : ∀ᶠ y in 𝓝 x, LipAt f y := by
  obtain ⟨K,s,hs,h⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy using h.lipAt hy

lemma isOpen_lipAt : IsOpen {x | LipAt f x} := isOpen_iff_mem_nhds.mpr fun _ ↦ LipAt.eventually

lemma LipAt.congr {f' : M → N} (hf : LipAt f x) (h : f =ᶠ[𝓝 x] f') : LipAt f' x := by
  obtain ⟨K,s,hs,hf⟩ := hf
  refine ⟨K, s ∩ {y | f y = f' y}, inter_mem hs h, fun _ hx _ hy ↦ ?_⟩
  rw [← (show _ = _ from hx.2), ← (show _ = _ from hy.2)]
  exact hf hx.1 hy.1

lemma LipAt.comp (hg : LipAt g (f x)) (hf : LipAt f x) : LipAt (g ∘ f) x := by
  obtain ⟨K,s,hs,hg⟩ := hg
  have hs' := hf.continuousAt hs
  obtain ⟨L,t,ht,hf⟩ := hf
  exact ⟨K*L, t ∩ f ⁻¹' s, inter_mem ht hs',
    hg.comp (hf.mono inter_subset_left) (fun _ hx ↦ hx.2)⟩

lemma LipAt.comp_of_eq {y : N} (hg : LipAt g y) (hf : LipAt f x) (h : f x = y) :
    LipAt (g ∘ f) x := by subst y; exact hg.comp hf


lemma LipAt.prodMk {g : M → P} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y ↦ (f y,g y)) x := by
  obtain ⟨K,s,hs,hf⟩ := hf
  obtain ⟨L,t,ht,hg⟩ := hg
  exact ⟨max K L,s ∩ t,inter_mem hs ht,(hf.mono inter_subset_left).prodMk (hg.mono inter_subset_right)⟩

protected lemma LipAt.dist {g : M → N} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y ↦ dist (f y) (g y)) x :=
  (LipschitzWith.dist (α:=N)).lipAt.comp (hf.prodMk hg)

lemma LipAt.of_dist_le {g : M → P} (hf : LipAt f x) {C : ℝ}
    (h : ∀ᶠ z : M × M in 𝓝 (x,x), dist (g z.1) (g z.2) ≤ C * dist (f z.1) (f z.2)) :
    LipAt g x := by
  obtain ⟨K,s,hs,hf⟩ := hf
  rw [nhds_prod_eq] at h
  obtain ⟨t,ht,u,hu,h⟩ := mem_prod_iff.mp h
  refine ⟨C.toNNReal * K, s ∩ t ∩ u, inter_mem (inter_mem hs ht) hu,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  refine le_trans (@h (y,z) ⟨hy.1.2,hz.2⟩) ?_
  rw [NNReal.coe_mul,mul_assoc]
  exact mul_le_mul (show C ≤ ↑C.toNNReal by simp) (hf.dist_le_mul _ hy.1.1 _ hz.1.1)
    dist_nonneg (by positivity)


section
variable {ι : Type*} [Fintype ι] {Q : ι → Type*} [∀ i, PseudoMetricSpace (Q i)]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.LipschitzOnWith.pi {f : M → ∀ i, Q i} {s : Set M}
    (hf : ∀ i, LipschitzOnWith K (fun y ↦ f y i) s) : LipschitzOnWith K f s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact (dist_pi_le_iff (by positivity)).mpr fun i ↦ (hf i).dist_le_mul x hx y hy

lemma lipAt_pi {f : M → ∀ i, Q i} : LipAt f x ↔ ∀ i, LipAt (fun y ↦ f y i) x := by
  refine ⟨fun hf i ↦ (LipschitzWith.eval (α:=Q) i).lipAt.comp hf, fun h ↦ ?_⟩
  choose K s hs hf using h
  exact ⟨Finset.univ.sup K, ⋂ i, s i, iInter_mem.mpr hs, LipschitzOnWith.pi fun i ↦
    ((hf i).mono (iInter_subset _ i)).weaken (Finset.le_sup (f:=K) (Finset.mem_univ i))⟩
end
end

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.ContDiffAt.lipAt {𝕂 E F : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E] [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    {f : E → F} {x : E} (hf : ContDiffAt 𝕂 1 f x) : LipAt f x :=
  hf.exists_lipschitzOnWith


section
variable {E : Type*} [SeminormedAddCommGroup E] {f g : M → E} {x : M}

lemma LipAt.add (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (f + g) x := by
  obtain ⟨K,s,hs,hf⟩ := hf
  obtain ⟨L,t,ht,hg⟩ := hg
  exact ⟨K+L,s ∩ t,inter_mem hs ht,(hf.mono inter_subset_left).add (hg.mono inter_subset_right)⟩

lemma LipAt.sub (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (f - g) x := by
  obtain ⟨K,s,hs,hf⟩ := hf
  obtain ⟨L,t,ht,hg⟩ := hg
  exact ⟨K+L,s ∩ t,inter_mem hs ht,(hf.mono inter_subset_left).sub (hg.mono inter_subset_right)⟩

end

lemma LipAt.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → ℝ} {g : M → E} {x : M} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun y ↦ f y • g y) x :=
  (show ContDiffAt ℝ 1 (fun p : ℝ × E ↦ p.1 • p.2) (f x,g x) by fun_prop).lipAt.comp
    (f:= fun y ↦ (f y,g y)) (hf.prodMk hg)

lemma LipAt.mul {f g : M → ℝ} {x : M} (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (f * g) x := hf.smul hg

instance : GoodMetric ℂ where
  to_chart c _ hx := (holAt_complex.mp (c.symm.holAt hx)).contDiffAt.lipAt
  of_chart c _ hx := (holAt_complex.mp (c.holAt hx)).contDiffAt.lipAt


section
variable {X Y : Type} [TopologicalSpace X] [Surface X] [TopologicalSpace Y] [Surface Y]
  {f : X → M} {x : X}

lemma NiceAt.lipAt_chart (hf : NiceAt f x) (c : Chart X) {z : ℂ} (hz : z ∈ c.source)
    (he : c z = x) : LipAt (f ∘ c) z := by
  subst x; simpa only [c.left_inv hz] using hf c (c.map_source hz)

lemma niceAt_chart (c : Chart X) {z : ℂ} (hz : z ∈ c.source) :
    NiceAt f (c z) ↔ LipAt (f ∘ c) z := by
  refine ⟨fun h ↦ h.lipAt_chart c hz rfl, fun h d hx ↦ ?_⟩
  let w := d.symm (c z)
  have hw : w ∈ d.source := d.map_target hx
  have he : d w = c z := d.right_inv hx
  have hc : d w ∈ c.target := he.symm ▸ c.map_source hz
  have ht : LipAt (c.symm ∘ d) w := GoodMetric.of_chart (d.trans c.symm) w ⟨hw,hc⟩
  refine (h.comp_of_eq ht (by rw [Function.comp_apply,he,c.left_inv hz])).congr ?_
  filter_upwards [(d.continuousAt hw).eventually (c.target_mem_nhds hc)] with y hy using congrArg f (c.right_inv hy)

lemma niceAt_chart_symm (c : Chart X) (hx : x ∈ c.target) :
    NiceAt f x ↔ LipAt (f ∘ c) (c.symm x) := by
  rw [← niceAt_chart c (c.map_target hx), c.right_inv hx]


lemma NiceAt.continuousAt (h : NiceAt f x) : ContinuousAt f x := by
  obtain ⟨c,hx⟩ := exists_chart x
  refine ((h c hx).continuousAt.comp (c.symm.continuousAt hx)).congr ?_
  exact (c.right_eventually hx).mono fun _ ↦ congrArg f

lemma continuous_of_nice (h : ∀ x, NiceAt f x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (h x).continuousAt

lemma NiceAt.eventually (h : NiceAt f x) : ∀ᶠ y in 𝓝 x, NiceAt f y := by
  obtain ⟨c,hx⟩ := exists_chart x
  filter_upwards [c.target_mem_nhds hx,
    (c.symm.continuousAt hx).eventually (h c hx).eventually] with y hy h
  exact (niceAt_chart_symm c hy).mpr h

lemma isOpen_niceAt : IsOpen {x | NiceAt f x} := isOpen_iff_mem_nhds.mpr fun _ ↦ NiceAt.eventually

lemma niceAt_const {y : M} : NiceAt (fun _ ↦ y) x := fun _ _ ↦ lipAt_const

lemma NiceAt.congr {f' : X → M} (hf : NiceAt f x) (h : f =ᶠ[𝓝 x] f') : NiceAt f' x := by
  obtain ⟨c,hz,rfl⟩ := exists_chart_zero x
  exact (niceAt_chart c hz).mpr (((niceAt_chart c hz).mp hf).congr
    ((c.continuousAt hz).eventually h))

lemma NiceAt.comp {f : X → Y} {g : Y → M} (hg : NiceAt g (f x)) (hf : HolAt f x) :
    NiceAt (g ∘ f) x := by
  obtain ⟨c,hz,rfl⟩ := exists_chart_zero x
  obtain ⟨d,hy⟩ := exists_chart (f (c 0))
  have hf' := hf.comp (c.holAt hz)
  have ha := (d.symm.holAt hy).comp (f:=f ∘ c) hf'
  refine (niceAt_chart c hz).mpr (((hg d hy).comp (f:=d.symm ∘ f ∘ c)
    (holAt_complex.mp ha).contDiffAt.lipAt).congr ?_)
  filter_upwards [hf'.continuousAt.eventually (d.target_mem_nhds hy)]
    with y hy using congrArg g (d.right_inv hy)

lemma ÉtAt.niceAt_comp_iff {f : X → Y} {g : Y → M} (hf : ÉtAt f x) :
    NiceAt (g ∘ f) x ↔ NiceAt g (f x) := by
  refine ⟨fun h ↦ ?_, (·.comp hf.holAt)⟩
  obtain ⟨p,hx,rfl⟩ := hf
  rw [← p.left_inv hx] at h
  refine (h.comp (p.symm.holAt (p.map_source hx))).congr ?_
  exact (p.right_eventually (p.map_source hx)).mono fun _ ↦ congrArg g

lemma LipAt.comp_nice {g : M → N} (hg : LipAt g (f x)) (hf : NiceAt f x) :
    NiceAt (g ∘ f) x := fun c hx ↦
  hg.comp_of_eq (hf c hx) (congrArg f (c.right_inv hx))

lemma LipAt.comp_nice_of_eq {g : M → N} {y : M} (hg : LipAt g y) (hf : NiceAt f x)
    (he : f x = y) : NiceAt (g ∘ f) x := by subst y; exact hg.comp_nice hf


lemma NiceAt.prodMk {g : X → N} (hf : NiceAt f x) (hg : NiceAt g x) :
    NiceAt (fun y ↦ (f y, g y)) x := fun c hx ↦ (hf c hx).prodMk (hg c hx)

protected lemma NiceAt.dist {g : X → M} (hf : NiceAt f x) (hg : NiceAt g x) :
    NiceAt (fun y ↦ dist (f y) (g y)) x := fun c hx ↦ (hf c hx).dist (hg c hx)

lemma NiceAt.of_dist_le {g : X → P} (hf : NiceAt f x) {C : ℝ}
    (h : ∀ᶠ z : X × X in 𝓝 (x,x), dist (g z.1) (g z.2) ≤ C * dist (f z.1) (f z.2)) :
    NiceAt g x := by
  obtain ⟨c,hz,rfl⟩ := exists_chart_zero x
  rw [niceAt_chart c hz] at hf ⊢
  exact hf.of_dist_le (((c.continuousAt hz).prodMap_nhds (c.continuousAt hz)).eventually h)

lemma niceAt_pi {ι : Type*} [Fintype ι] {Q : ι → Type*} [∀ i, PseudoMetricSpace (Q i)]
    {f : X → ∀ i, Q i} : NiceAt f x ↔ ∀ i, NiceAt (fun y ↦ f y i) x :=
  ⟨fun h i c hx ↦ lipAt_pi.mp (h c hx) i, fun h c hx ↦ lipAt_pi.mpr fun i ↦ h i c hx⟩


lemma NiceAt.add {E : Type*} [SeminormedAddCommGroup E] {f g : X → E}
    (hf : NiceAt f x) (hg : NiceAt g x) : NiceAt (f + g) x := fun c hx ↦ (hf c hx).add (hg c hx)

lemma NiceAt.sub {E : Type*} [SeminormedAddCommGroup E] {f g : X → E}
    (hf : NiceAt f x) (hg : NiceAt g x) : NiceAt (f - g) x := fun c hx ↦ (hf c hx).sub (hg c hx)

lemma NiceAt.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → ℝ} {g : X → E} (hf : NiceAt f x) (hg : NiceAt g x) :
    NiceAt (fun y ↦ f y • g y) x := fun c hx ↦ (hf c hx).smul (hg c hx)

lemma NiceAt.mul {f g : X → ℝ} (hf : NiceAt f x) (hg : NiceAt g x) :
    NiceAt (f * g) x := hf.smul hg

end

variable {X Y : Type} [MetricSpace X] [Surface X] {f : X → M} {x : X}

lemma NiceAt.lipAt_of_chart (hf : NiceAt f x) (c : Chart X) (hx : x ∈ c.target)
    (hc : LipAt c.symm x) : LipAt f x :=
  ((hf c hx).comp hc).congr ((c.right_eventually hx).mono fun _ ↦ congrArg f)

lemma niceAt_id [GoodMetric X] : NiceAt id x :=
  fun c hx ↦ GoodMetric.of_chart c _ (c.map_target hx)

lemma HolAt.niceAt [TopologicalSpace Y] [Surface Y] [GoodMetric X] {f : Y → X} {y : Y}
    (hf : HolAt f y) : NiceAt f y := niceAt_id.comp hf

lemma goodMetric_of_cover
    (h : ∀ x : X, ∃ c : Chart X, x ∈ c.target ∧ LipAt c.symm x ∧ LipAt c (c.symm x)) :
    GoodMetric X where
  to_chart c x hx := by
    obtain ⟨d,hy,h₁,_⟩ := h x
    refine NiceAt.lipAt_of_chart ?_ d hy h₁
    exact (c.symm.holAt hx).niceAt
  of_chart c z hz := by
    obtain ⟨d,hy,_,h₂⟩ := h (c z)
    exact (niceAt_chart (f:=id) c hz).mp ((niceAt_chart_symm d hy).mpr h₂)


variable [GoodMetric X]

lemma NiceAt.lipAt (hf : NiceAt f x) : LipAt f x := by
  obtain ⟨c,hx⟩ := exists_chart x
  exact hf.lipAt_of_chart c hx (GoodMetric.to_chart c x hx)

lemma LipAt.niceAt (hf : LipAt f x) : NiceAt f x := hf.comp_nice (f:=id) niceAt_id

lemma niceAt_iff_lipAt : NiceAt f x ↔ LipAt f x := ⟨NiceAt.lipAt, LipAt.niceAt⟩

lemma locallyLipschitz_iff_nice : LocallyLipschitz f ↔ ∀ x, NiceAt f x := by
  simp only [locallyLipschitz_iff_lipAt, niceAt_iff_lipAt]

variable [MetricSpace Y] [Surface Y] [GoodMetric Y]

lemma HolAt.lipAt {f : X → Y} (hf : HolAt f x) : LipAt f x := hf.niceAt.lipAt

lemma Patch.lipAt (p : Patch X Y) (hx : x ∈ p.source) : LipAt p x := (p.holAt hx).lipAt

lemma HolOn.lipschitz {s : Set X} {f : X → Y} (hf : HolOn f s) (hs : IsCompact s) :
    ∃ K, LipschitzOnWith K f s := lipschitz_compact hs fun x hx ↦ (hf x hx).lipAt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
