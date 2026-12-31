module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations

-- internal

/-!
# Smoothness by local extension

See `Atlas.Basic` for definitions. `CNearAt k f s x` is intended when
`x ∈ s` only. For finite k it means a `CAt k` extension at x. For `k = ⊤`
we require a **common** extension of class `CAt ⊤` at the points of s
near x (not just a `CAt ⊤` extension at x). This is because `CAt ⊤` at x
does not imply `CAt ⊤` in a neighborhood in Mathlib's convention; we
want `CNearAt k` to persist on a neighborhood.

For thick s (s contained in closure of its interior), the jets of a
sufficiently regular extension are uniquely determined by f by continuity,
without a tangent cone condition. Here we do this for first derivatives.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s s' : Set E} {t : Set F} {x : E} {f f' : E → F} {k j : ℕ∞}

theorem one_le_step (k : ℕ∞) : 1 ≤ k+1 := /-impl-/
  le_add_self

/-! ## Localization -/

namespace CNearAt

variable (hf : CNearAt k f s x)
include hf

theorem of_le (h : j ≤ k) : CNearAt j f s x := /-impl-/ by
  obtain ⟨g, hg, hreg⟩ := hf
  exact ⟨g, hg, hreg.mono fun _ hy => hy.of_le (WithTop.coe_le_coe.mpr h)⟩

theorem mono_of_mem_nhdsWithin (h : s ∈ 𝓝[s'] x) : CNearAt k f s' x := /-impl-/ by
  have hm := nhdsWithin_le_of_mem h
  obtain ⟨g, hg, hreg⟩ := hf
  exact ⟨g, hg.filter_mono hm, hreg.filter_mono hm⟩

theorem mono (h : s' ⊆ s) : CNearAt k f s' x := /-impl-/
  hf.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin h)

theorem congr (h : f' =ᶠ[𝓝[s] x] f) : CNearAt k f' s x := /-impl-/ by
  obtain ⟨g, hg, hreg⟩ := hf
  exact ⟨g, hg.trans h.symm, hreg⟩

theorem eventually : ∀ᶠ y in 𝓝[s] x, CNearAt k f s y := /-impl-/ by
  obtain ⟨g, hg, hreg⟩ := hf
  filter_upwards [eventually_eventually_nhdsWithin.mpr hg,
    eventually_eventually_nhdsWithin.mpr hreg] with y he hr
  exact ⟨g, he, hr⟩

theorem extension (hx : x ∈ s) : ∃ g, g =ᶠ[𝓝[s] x] f ∧ CAt k g x := /-impl-/ by
  obtain ⟨g, hg, hreg⟩ := hf
  exact ⟨g, hg, hreg.self_of_nhdsWithin hx⟩

theorem contDiffWithinAt (hx : x ∈ s) : ContDiffWithinAt ℝ k f s x := /-impl-/ by
  obtain ⟨g, hg, hreg⟩ := hf.extension hx
  exact hreg.contDiffWithinAt.congr_of_eventuallyEq_of_mem hg.symm hx

theorem continuousWithinAt (hx : x ∈ s) : ContinuousWithinAt f s x := /-impl-/
  (hf.contDiffWithinAt hx).continuousWithinAt

theorem tendsto (hx : x ∈ s) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    Tendsto f (𝓝[s] x) (𝓝[t] (f x)) := /-impl-/
  tendsto_nhdsWithin_iff.mpr ⟨hf.continuousWithinAt hx, hm⟩

theorem cAt (hs : s ∈ 𝓝 x) : CAt k f x := /-impl-/
  (hf.contDiffWithinAt (mem_of_mem_nhds hs)).contDiffAt hs

end CNearAt

namespace CNear

variable (hf : CNear k f s)
include hf

theorem of_le (h : j ≤ k) : CNear j f s := /-impl-/
  fun x hx => (hf x hx).of_le h

theorem mono (h : s' ⊆ s) : CNear k f s' := /-impl-/
  fun x hx => (hf x (h hx)).mono h

theorem congr (h : EqOn f' f s) : CNear k f' s := /-impl-/
  fun x hx => (hf x hx).congr h.eventuallyEq_nhdsWithin

theorem continuousOn : ContinuousOn f s := /-impl-/
  fun x hx => (hf x hx).continuousWithinAt hx

theorem cOn (hs : IsOpen s) : COn k f s := /-impl-/
  fun x hx => (hf x hx).cAt (hs.mem_nhds hx)

end CNear

theorem CNearAt.of_eventually (hf : ∀ᶠ y in 𝓝[s] x, CAt k f y) : CNearAt k f s x := /-impl-/
  ⟨f, .rfl, hf⟩

theorem CNearAt.of_cAt (hf : CAt k f x) (hk : k ≠ ⊤) : CNearAt k f s x := /-impl-/
  .of_eventually ((hf.eventually (by simpa using hk)).filter_mono nhdsWithin_le_nhds)

theorem COn.cNear (hf : COn k f s) : CNear k f s := /-impl-/
  fun _ _ => .of_eventually (eventually_nhdsWithin_of_forall hf)

theorem cNear_iff_cOn (hs : IsOpen s) : CNear k f s ↔ COn k f s := /-impl-/
  ⟨fun h => h.cOn hs, fun h => h.cNear⟩

theorem cNear_of_contDiff (hf : ContDiff ℝ k f) : CNear k f s := /-impl-/
  COn.cNear fun _ _ => hf.contDiffAt

/-! ## Operations -/

theorem cNearAt_id : CNearAt k (@id E) s x := /-impl-/
  .of_eventually (Eventually.of_forall fun _ => contDiff_id.contDiffAt)

theorem cNear_id : CNear k (@id E) s := /-impl-/
  fun _ _ => cNearAt_id

theorem cNearAt_const {c : F} : CNearAt k (fun _ => c) s x := /-impl-/
  .of_eventually (Eventually.of_forall fun _ => contDiff_const.contDiffAt)

theorem cNear_const {c : F} : CNear k (fun _ => c) s := /-impl-/
  fun _ _ => cNearAt_const

-- begin internal

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem lands {y : F} (ht : Tendsto f (𝓝[s] x) (𝓝[t] y)) (hx : x ∈ s) : f x = y := by
  by_contra ne
  exact ((ht.mono_right nhdsWithin_le_nhds).eventually_ne (Ne.symm ne)).self_of_nhdsWithin hx rfl

-- end internal

namespace CNearAt

theorem post_of_eventually {g : F → G} (hf : CNearAt k f s x)
    (hg : ∀ᶠ y in 𝓝[s] x, CAt k g (f y)) : CNearAt k (g ∘ f) s x := /-impl-/ by
  obtain ⟨f', he, hr⟩ := hf
  refine ⟨g ∘ f', he.fun_comp g, ?_⟩
  filter_upwards [he, hr, hg] with y e h h'
  exact (e.symm ▸ h').comp y h

/-- More general than `chain`: for regularity (not the derivative formula)
we can even compose without a membership condition on `x`. -/
theorem chain' {y : F} {g : F → G} (hg : CNearAt k g t y) (hf : CNearAt k f s x)
    (ht : Tendsto f (𝓝[s] x) (𝓝[t] y)) : CNearAt k (g ∘ f) s x := /-impl-/ by
  obtain ⟨g', he, hr⟩ := hg
  exact (hf.post_of_eventually (ht.eventually hr)).congr (he.symm.comp_tendsto ht)

theorem comp {g : F → G} (hg : CNearAt k g t (f x)) (hf : CNearAt k f s x)
    (hx : x ∈ s) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) : CNearAt k (g ∘ f) s x := /-impl-/
  hg.chain' hf (hf.tendsto hx hm)

/-- Composition in a form particularly convenient for chart transitions:
the basepoint `y` need not be syntactically `f x`. Likewise for derivatives below. -/
theorem chain {k : ℕ∞} {s : Set E} {t : Set F} {x : E} {y : F} {f : E → F} {g : F → G}
    (hg : CNearAt k g t y) (hf : CNearAt k f s x)
    (hx : x ∈ s) (ht : Tendsto f (𝓝[s] x) (𝓝[t] y)) :
    CNearAt k (g ∘ f) s x := /-impl-/ by
  obtain rfl := lands ht hx
  exact hg.comp hf hx (ht self_mem_nhdsWithin)

theorem post_local {g : F → G} (hf : CNearAt k f s x)
    (hx : x ∈ s) (hg : ∀ᶠ y in 𝓝 (f x), CAt k g y) : CNearAt k (g ∘ f) s x := /-impl-/
  hf.post_of_eventually ((hf.continuousWithinAt hx).eventually hg)

theorem post {g : F → G} (hf : CNearAt k f s x) (hg : ContDiff ℝ k g) :
    CNearAt k (g ∘ f) s x := /-impl-/
  hf.post_of_eventually (Eventually.of_forall fun _ => hg.contDiffAt)

theorem prodMk {g : E → G} (hf : CNearAt k f s x) (hg : CNearAt k g s x) :
    CNearAt k (fun x => (f x, g x)) s x := /-impl-/ by
  obtain ⟨f', he, hr⟩ := hf
  obtain ⟨g', he', hr'⟩ := hg
  refine ⟨fun y => (f' y, g' y), he.prodMk he', ?_⟩
  exact (hr.and hr').mono fun _ h => h.1.prodMk h.2

theorem fst {f : E → F × G} (hf : CNearAt k f s x) :
    CNearAt k (fun x => (f x).1) s x := /-impl-/
  hf.post contDiff_fst

theorem snd {f : E → F × G} (hf : CNearAt k f s x) :
    CNearAt k (fun x => (f x).2) s x := /-impl-/
  hf.post contDiff_snd

theorem add (hf : CNearAt k f s x) (hf' : CNearAt k f' s x) :
    CNearAt k (fun x => f x + f' x) s x := /-impl-/
  (hf.prodMk hf').post (contDiff_fst.add contDiff_snd)

theorem neg (hf : CNearAt k f s x) : CNearAt k (fun x => - f x) s x := /-impl-/
  hf.post contDiff_id.neg

theorem sub (hf : CNearAt k f s x) (hf' : CNearAt k f' s x) :
    CNearAt k (fun x => f x - f' x) s x := /-impl-/
  (hf.prodMk hf').post (contDiff_fst.sub contDiff_snd)

theorem smul {a : E → ℝ} (ha : CNearAt k a s x) (hf : CNearAt k f s x) :
    CNearAt k (fun x => a x • f x) s x := /-impl-/
  (ha.prodMk hf).post (contDiff_fst.smul contDiff_snd)

theorem mul {f f' : E → ℝ} (hf : CNearAt k f s x) (hf' : CNearAt k f' s x) :
    CNearAt k (fun x => f x * f' x) s x := /-impl-/
  hf.smul hf'

theorem div {f f' : E → ℝ} (hf : CNearAt k f s x) (hf' : CNearAt k f' s x)
    (hx : x ∈ s) (h : f' x ≠ 0) : CNearAt k (fun x => f x / f' x) s x := /-impl-/ by
  refine (hf.prodMk hf').post_of_eventually (g := fun p => p.1 / p.2) ?_
  filter_upwards [(hf'.continuousWithinAt hx).eventually (eventually_ne_nhds h)] with y hy
  exact contDiffAt_fst.div contDiffAt_snd hy

theorem clm_apply {A : E → F →L[ℝ] G} (hA : CNearAt k A s x) (hf : CNearAt k f s x) :
    CNearAt k (fun x => A x (f x)) s x := /-impl-/
  (hA.prodMk hf).post (contDiff_fst.clm_apply contDiff_snd)

theorem pi {ι : Type} [Fintype ι] {v : E → ι → F} (h : ∀ i, CNearAt k (fun x => v x i) s x) :
    CNearAt k v s x := /-impl-/ by
  choose g he hr using h
  refine ⟨fun y i => g i y, ?_, ?_⟩
  · exact (eventually_all.mpr he).mono fun _ hy => funext hy
  · exact (eventually_all.mpr hr).mono fun _ hy => contDiffAt_pi.mpr hy

theorem apply {ι : Type} [Fintype ι] {f : E → ι → F} (hf : CNearAt k f s x) (i : ι) :
    CNearAt k (fun x => f x i) s x := /-impl-/
  hf.post (contDiff_apply ℝ F i)

end CNearAt

namespace CNear

theorem comp {g : F → G} (hg : CNear k g t) (hf : CNear k f s)
    (hm : MapsTo f s t) : CNear k (g ∘ f) s := /-impl-/
  fun x hx => (hg _ (hm hx)).comp (hf x hx) hx hm.preimage_mem_nhdsWithin

theorem post_local {g : F → G} (hf : CNear k f s)
    (hg : ∀ x ∈ s, CAt k g (f x)) : CNear k (g ∘ f) s := /-impl-/
  fun x hx => (hf x hx).post_of_eventually (eventually_nhdsWithin_of_forall hg)

theorem post {g : F → G} (hf : CNear k f s) (hg : ContDiff ℝ k g) :
    CNear k (g ∘ f) s := /-impl-/
  fun x hx => (hf x hx).post hg

theorem prodMk {g : E → G} (hf : CNear k f s) (hg : CNear k g s) :
    CNear k (fun x => (f x, g x)) s := /-impl-/
  fun x hx => (hf x hx).prodMk (hg x hx)

theorem fst {f : E → F × G} (hf : CNear k f s) : CNear k (fun x => (f x).1) s := /-impl-/
  fun x hx => (hf x hx).fst

theorem snd {f : E → F × G} (hf : CNear k f s) : CNear k (fun x => (f x).2) s := /-impl-/
  fun x hx => (hf x hx).snd

theorem add (hf : CNear k f s) (hf' : CNear k f' s) :
    CNear k (fun x => f x + f' x) s := /-impl-/
  fun x hx => (hf x hx).add (hf' x hx)

theorem neg (hf : CNear k f s) : CNear k (fun x => - f x) s := /-impl-/
  fun x hx => (hf x hx).neg

theorem sub (hf : CNear k f s) (hf' : CNear k f' s) :
    CNear k (fun x => f x - f' x) s := /-impl-/
  fun x hx => (hf x hx).sub (hf' x hx)

theorem smul {a : E → ℝ} (ha : CNear k a s) (hf : CNear k f s) :
    CNear k (fun x => a x • f x) s := /-impl-/
  fun x hx => (ha x hx).smul (hf x hx)

theorem mul {f f' : E → ℝ} (hf : CNear k f s) (hf' : CNear k f' s) :
    CNear k (fun x => f x * f' x) s := /-impl-/
  hf.smul hf'

theorem div {f f' : E → ℝ} (hf : CNear k f s) (hf' : CNear k f' s)
    (h : ∀ x ∈ s, f' x ≠ 0) : CNear k (fun x => f x / f' x) s := /-impl-/
  fun x hx => (hf x hx).div (hf' x hx) hx (h x hx)

theorem clm_apply {A : E → F →L[ℝ] G} (hA : CNear k A s) (hf : CNear k f s) :
    CNear k (fun x => A x (f x)) s := /-impl-/
  fun x hx => (hA x hx).clm_apply (hf x hx)

theorem pi {ι : Type} [Fintype ι] {v : E → ι → F} (h : ∀ i, CNear k (fun x => v x i) s) :
    CNear k v s := /-impl-/
  fun x hx => .pi fun i => h i x hx

theorem apply {ι : Type} [Fintype ι] {f : E → ι → F} (hf : CNear k f s) (i : ι) :
    CNear k (fun x => f x i) s := /-impl-/
  fun x hx => (hf x hx).apply i

end CNear

/-! ## Derivatives -/

theorem eDeriv_congr (h : f =ᶠ[𝓝[s] x] f') : eDeriv s f x = eDeriv s f' x := /-impl-/ by
  have he (g : E → F) : (g =ᶠ[𝓝[s] x] f) = (g =ᶠ[𝓝[s] x] f') :=
    propext ⟨(·.trans h), (·.trans h.symm)⟩
  unfold eDeriv
  simp only [he]

theorem eDeriv_congr_set (h : 𝓝[s] x = 𝓝[s'] x) : eDeriv s f x = eDeriv s' f x := /-impl-/ by
  unfold eDeriv
  rw [h]

theorem Thick.frequently_interior {E : Type*} [TopologicalSpace E] {s : Set E} {x : E}
    (hs : Thick s) (hx : x ∈ s) :
    ∃ᶠ y in 𝓝[s] x, y ∈ interior s := /-impl-/ by
  rw [frequently_nhdsWithin_iff]
  exact (mem_closure_iff_frequently.mp (hs hx)).mono fun _ hy => ⟨hy, interior_subset hy⟩

theorem Thick.fderiv_eq (hs : Thick s) (hx : x ∈ s) (hf : CAt 1 f x) (hf' : CAt 1 f' x)
    (h : f =ᶠ[𝓝[s] x] f') : fderiv ℝ f x = fderiv ℝ f' x := /-impl-/ by
  have c : ContinuousWithinAt (fderiv ℝ f) s x :=
    (hf.continuousAt_fderiv (by simp)).continuousWithinAt
  have c' : ContinuousWithinAt (fderiv ℝ f') s x :=
    (hf'.continuousAt_fderiv (by simp)).continuousWithinAt
  refine tendsto_nhds_unique_of_frequently_eq c c' ?_
  apply ((hs.frequently_interior hx).and_eventually
    (eventually_eventually_nhdsWithin.mpr h)).mono
  rintro y ⟨hy, he⟩
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hy)] at he
  exact EventuallyEq.fderiv_eq he

-- begin internal

private theorem eDeriv_witness
    (h : ∃ g, g =ᶠ[𝓝[s] x] f ∧ CAt 1 g x) :
    ∃ g, g =ᶠ[𝓝[s] x] f ∧ CAt 1 g x ∧ eDeriv s f x = fderiv ℝ g x :=
  ⟨_, (Classical.epsilon_spec h).1, (Classical.epsilon_spec h).2, rfl⟩

-- end internal

/-- Derivative via **any** local extension. -/
theorem eDeriv_eq (hs : Thick s) (hx : x ∈ s) (hf' : CAt 1 f' x) (h : f' =ᶠ[𝓝[s] x] f) :
    eDeriv s f x = fderiv ℝ f' x := /-impl-/ by
  obtain ⟨g, he, hr, hd⟩ := eDeriv_witness ⟨_, h, hf'⟩
  exact hd.trans (hs.fderiv_eq hx hr hf' (he.trans h.symm))

theorem eDeriv_of_cAt (hs : Thick s) (hx : x ∈ s) (hf : CAt 1 f x) :
    eDeriv s f x = fderiv ℝ f x := /-impl-/
  eDeriv_eq hs hx hf .rfl

theorem eventually_eDeriv_eq (hs : Thick s) (hf' : CAt 1 f' x) (h : f' =ᶠ[𝓝[s] x] f) :
    eDeriv s f =ᶠ[𝓝[s] x] fderiv ℝ f' := /-impl-/ by
  filter_upwards [eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr h,
    (hf'.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with y hy he hr
  exact eDeriv_eq hs hy hr he

theorem CNearAt.hasFDerivWithinAt (hf : CNearAt 1 f s x) (hx : x ∈ s) :
    HasFDerivWithinAt f (eDeriv s f x) s x := /-impl-/ by
  obtain ⟨g, he, hr, hd⟩ := eDeriv_witness (hf.extension hx)
  rw [hd]
  exact hr.differentiableAt_one.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    he.symm (he.symm.eq_of_nhdsWithin hx)

theorem CNearAt.eDeriv_mono (hf : CNearAt 1 f s x) (h : s' ⊆ s) (hs' : Thick s')
    (hx : x ∈ s') : eDeriv s' f x = eDeriv s f x := /-impl-/ by
  obtain ⟨g, he, hr, hd⟩ := eDeriv_witness (hf.extension (h hx))
  rw [hd]
  exact eDeriv_eq hs' hx hr (he.filter_mono (nhdsWithin_mono _ h))

theorem CNearAt.eDeriv_post {g : F → G} (hf : CNearAt 1 f s x)
    (hs : Thick s) (hx : x ∈ s) (hg : CAt 1 g (f x)) :
    eDeriv s (g ∘ f) x = (fderiv ℝ g (f x)).comp (eDeriv s f x) := /-impl-/ by
  obtain ⟨f', he, hr⟩ := hf.extension hx
  have e := he.eq_of_nhdsWithin hx
  rw [← e] at hg
  rw [eDeriv_eq hs hx (hg.comp x hr) (he.fun_comp g), eDeriv_eq hs hx hr he, ← e]
  exact fderiv_comp x hg.differentiableAt_one hr.differentiableAt_one

/-- Chain rule. Only source thickness needed: we can compose
with any extension for the outer derivative. -/
theorem CNearAt.eDeriv_comp {g : F → G} (hg : CNearAt 1 g t (f x)) (hf : CNearAt 1 f s x)
    (hs : Thick s) (hx : x ∈ s) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    eDeriv s (g ∘ f) x = (eDeriv t g (f x)).comp (eDeriv s f x) := /-impl-/ by
  obtain ⟨g', he, hr, hd⟩ := eDeriv_witness (hg.extension (hm.self_of_nhdsWithin hx))
  rw [eDeriv_congr (he.symm.comp_tendsto (hf.tendsto hx hm)), hd]
  exact hf.eDeriv_post hs hx hr

theorem CNearAt.eDeriv_chain {s : Set E} {t : Set F} {x : E} {y : F} {f : E → F} {g : F → G}
    (hg : CNearAt 1 g t y) (hf : CNearAt 1 f s x)
    (hs : Thick s) (hx : x ∈ s) (ht : Tendsto f (𝓝[s] x) (𝓝[t] y)) :
    eDeriv s (g ∘ f) x = (eDeriv t g y).comp (eDeriv s f x) := /-impl-/ by
  obtain rfl := lands ht hx
  exact hg.eDeriv_comp hf hs hx (ht self_mem_nhdsWithin)

theorem eDeriv_id (hs : Thick s) (hx : x ∈ s) :
    eDeriv s id x = ContinuousLinearMap.id ℝ E := /-impl-/ by
  rw [eDeriv_of_cAt hs hx contDiffAt_id, fderiv_id]

theorem eDeriv_const (hs : Thick s) (hx : x ∈ s) (c : F) :
    eDeriv s (fun _ => c) x = 0 := /-impl-/ by
  rw [eDeriv_of_cAt hs hx contDiffAt_const, fderiv_const_apply]

theorem CNearAt.eDeriv_prodMk {g : E → G} (hf : CNearAt 1 f s x) (hg : CNearAt 1 g s x)
    (hs : Thick s) (hx : x ∈ s) :
    eDeriv s (fun x => (f x, g x)) x = (eDeriv s f x).prod (eDeriv s g x) := /-impl-/ by
  obtain ⟨f', he, hr⟩ := hf.extension hx
  obtain ⟨g', he', hr'⟩ := hg.extension hx
  rw [eDeriv_eq hs hx (hr.prodMk hr') (he.prodMk he'),
    eDeriv_eq hs hx hr he, eDeriv_eq hs hx hr' he']
  exact (hr.differentiableAt_one.hasFDerivAt.prodMk hr'.differentiableAt_one.hasFDerivAt).fderiv

theorem CNearAt.eDeriv_reg (hf : CNearAt (k+1) f s x) (hs : Thick s) :
    CNearAt k (eDeriv s f) s x := /-impl-/ by
  obtain ⟨g, he, hr⟩ := hf
  refine ⟨fderiv ℝ g, ?_, ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr he,
      hr] with y hy e h
    exact (eDeriv_eq hs hy (h.of_le (WithTop.coe_le_coe.mpr (one_le_step k))) e).symm
  · exact hr.mono fun _ h => h.fderiv_right (by simp)

theorem CNear.eDeriv_reg (hf : CNear (k+1) f s) (hs : Thick s) :
    CNear k (eDeriv s f) s := /-impl-/
  fun x hx => (hf x hx).eDeriv_reg hs

/-! ## Jacobians -/

section

variable {d e a : ℕ} {s s' : Set (X d)} {x : X d} {t : Set (X e)}
  {f f' : X d → X e} {g : X e → X a}

theorem eJac_mv (v : X d) : (eJac s f x).mv v = eDeriv s f x v := /-impl-/
  Mat.mv_ofCLM (eDeriv s f x) v

theorem eJac_congr (h : f =ᶠ[𝓝[s] x] f') : eJac s f x = eJac s f' x := /-impl-/
  congrArg Mat.ofCLM (eDeriv_congr h)

theorem eJac_congr_set (h : 𝓝[s] x = 𝓝[s'] x) : eJac s f x = eJac s' f x := /-impl-/
  congrArg Mat.ofCLM (eDeriv_congr_set h)

theorem eJac_eq (hs : Thick s) (hx : x ∈ s) (hf' : CAt 1 f' x) (h : f' =ᶠ[𝓝[s] x] f) :
    eJac s f x = jac f' x := /-impl-/
  congrArg Mat.ofCLM (eDeriv_eq hs hx hf' h)

theorem eJac_of_cAt (hs : Thick s) (hx : x ∈ s) (hf : CAt 1 f x) :
    eJac s f x = jac f x := /-impl-/
  eJac_eq hs hx hf .rfl

theorem eventually_eJac_eq (hs : Thick s) (hf' : CAt 1 f' x) (h : f' =ᶠ[𝓝[s] x] f) :
    eJac s f =ᶠ[𝓝[s] x] jac f' := /-impl-/
  (eventually_eDeriv_eq hs hf' h).mono fun _ he => congrArg Mat.ofCLM he

theorem eJac_id (hs : Thick s) (hx : x ∈ s) : eJac s id x = Mat.one d := /-impl-/ by
  apply Mat.ext_mv
  intro v
  rw [eJac_mv, eDeriv_id hs hx, Mat.one_mv]
  rfl

theorem eJac_const (hs : Thick s) (hx : x ∈ s) (c : X e) :
    eJac s (fun _ => c) x = 0 := /-impl-/ by
  unfold eJac
  rw [eDeriv_const hs hx]
  rfl

theorem CNearAt.eJac_mono (hf : CNearAt 1 f s x) (h : s' ⊆ s) (hs' : Thick s')
    (hx : x ∈ s') : eJac s' f x = eJac s f x := /-impl-/
  congrArg Mat.ofCLM (hf.eDeriv_mono h hs' hx)

theorem CNearAt.eJac_comp (hg : CNearAt 1 g t (f x)) (hf : CNearAt 1 f s x)
    (hs : Thick s) (hx : x ∈ s) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    eJac s (g ∘ f) x = (eJac t g (f x)).mm (eJac s f x) := /-impl-/ by
  apply Mat.ext_mv
  intro v
  rw [Mat.mm_mv, eJac_mv, eJac_mv, eJac_mv, hg.eDeriv_comp hf hs hx hm]
  rfl

theorem CNearAt.eJac_chain {d e r : ℕ} {s : Set (X d)} {t : Set (X e)}
    {x : X d} {y : X e} {f : X d → X e} {g : X e → X r}
    (hg : CNearAt 1 g t y) (hf : CNearAt 1 f s x)
    (hs : Thick s) (hx : x ∈ s) (ht : Tendsto f (𝓝[s] x) (𝓝[t] y)) :
    eJac s (g ∘ f) x = (eJac t g y).mm (eJac s f x) := /-impl-/ by
  obtain rfl := lands ht hx
  exact hg.eJac_comp hf hs hx (ht self_mem_nhdsWithin)

theorem CNear.eJac_comp (hg : CNear 1 g t) (hf : CNear 1 f s)
    (hs : Thick s) (hx : x ∈ s) (hm : MapsTo f s t) :
    eJac s (g ∘ f) x = (eJac t g (f x)).mm (eJac s f x) := /-impl-/
  (hg _ (hm hx)).eJac_comp (hf _ hx) hs hx hm.preimage_mem_nhdsWithin

theorem CNearAt.eJac_reg (hf : CNearAt (k+1) f s x) (hs : Thick s) :
    CNearAt k (eJac s f) s x := /-impl-/
  (hf.eDeriv_reg hs).post Mat.clmEquiv.symm.contDiff

theorem CNear.eJac_reg (hf : CNear (k+1) f s) (hs : Thick s) :
    CNear k (eJac s f) s := /-impl-/
  fun x hx => (hf x hx).eJac_reg hs

end

/-! ## Inverse function theorem -/

section
variable {d e : ℕ} {s : Set (X d)} {x : X d}
  {f : X d → X e} {g : X d → X d}

theorem CNearAt.map_nhds (hg : CNearAt 1 g s x) (hs : Thick s) (hx : x ∈ s)
    (hd : (eJac s g x).det ≠ 0) (hi : s ∈ 𝓝 x) :
    Filter.map g (𝓝 x) = 𝓝 (g x) := /-impl-/ by
  have hr := hg.cAt hi
  rw [eJac_of_cAt hs hx hr, jac_det_ne_iff] at hd
  exact (hr.inverse_facts le_rfl hd).1

/-- Local smooth left inverse on a thick subset, via projection and IFT.
Even for `k = ⊤`; we track regularity pointwise for a common extension. -/
theorem CNearAt.exists_inverse (hf : CNearAt k f s x) (hs : Thick s) (hx : x ∈ s)
    (hd : Function.Injective (eJac s f x).mv) (hk : 1 ≤ k) :
    ∃ g : X e → X d, ∀ᶠ y in 𝓝[s] x, g (f y) = y ∧ CAt k g (f y) := /-impl-/ by
  obtain ⟨F, he, hr⟩ := hf
  have hF := hr.self_of_nhdsWithin hx
  have hF1 : CAt 1 F x := hF.of_le (WithTop.coe_le_coe.mpr hk)
  have hD : Function.Injective (fderiv ℝ F x) := by
    rw [← jac_clm, ← eJac_eq hs hx hF1 he]
    exact hd
  -- Project on the image of the extension derivative to get a square IFT.
  obtain ⟨P, hP⟩ := (fderiv ℝ F x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hD)
  let p := P.toContinuousLinearMap
  have hi : Function.Injective (fderiv ℝ (p ∘ F) x) := by
    rw [(p.hasFDerivAt.comp x hF1.differentiableAt_one.hasFDerivAt).fderiv]
    change Function.Injective (P.comp (fderiv ℝ F x).toLinearMap)
    rw [hP]
    exact Function.injective_id
  have reg (y) (h : CAt k F y) : CAt k (p ∘ F) y := p.contDiff.comp_contDiffAt _ h
  obtain ⟨G, _, l, _⟩ := (reg x hF).exists_inverse hk hi
  refine ⟨G ∘ p, ?_⟩
  -- `k = ⊤` also works: at each nearby point **of s**, invert a germ
  -- of the same regularity. The left inverse works on a neighborhood,
  -- so we can use the same function everywhere.
  have tail := l.eventually_nhds.and ((reg x hF).inverse_facts hk hi).2.2.2
  filter_upwards [he, hr, tail.filter_mono nhdsWithin_le_nhds] with y e h good
  rw [← e]
  have high : CAt k G (p (F y)) := ((reg y h).inverse_facts hk good.2).2.1 G good.1
  exact ⟨good.1.self_of_nhds, high.comp _ p.contDiff.contDiffAt⟩

theorem CNearAt.of_immersion (hf : CNearAt k f s x)
    {t : Set E} {u : E → X d} {z : E} (hs : Thick s) (hz : z ∈ t)
    (hd : Function.Injective (eJac s f x).mv) (hk : 1 ≤ k)
    (hzx : u z = x) (hu : Tendsto u (𝓝[t] z) (𝓝[s] x))
    (h : CNearAt k (f ∘ u) t z) : CNearAt k u t z := /-impl-/ by
  subst x
  have hx : u z ∈ s :=
    (hu.eventually eventually_mem_nhdsWithin).self_of_nhdsWithin hz
  obtain ⟨G, hG⟩ := hf.exists_inverse hs hx hd hk
  have hg := hu.eventually hG
  exact (h.post_of_eventually (g := G) (hg.mono fun _ h => h.2)).congr
    (hg.mono fun _ h => h.1.symm)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
