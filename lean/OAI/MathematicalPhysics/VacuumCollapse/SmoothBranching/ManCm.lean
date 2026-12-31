module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Mfd to vector space

Smoothness companion to `Cd` for targets that are normed vector spaces.
Analogously test in all preferred charts, and take derivative in the preferred
chart at each point. Use `mderiv` when differentiable there.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open Extensions

open Set Filter Topology
open scoped ContDiff

variable {m n : ℕ} (M : Mfd m) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure CmWithinAt (k : ℕ∞ω) (f : M → E) (s : Set M) (x : M) : Prop where
  chart' : ∀ p : M, x ∈ (M.chart p).source →
    ContDiffWithinAt ℝ k (f ∘ (M.chart p).symm) ((M.chart p).symm ⁻¹' s) (M.chart p x)

def CmAt (k : ℕ∞ω) (f : M → E) (x : M) : Prop :=
  CmWithinAt M k f univ x

def CmOn (k : ℕ∞ω) (f : M → E) (s : Set M) : Prop :=
  ∀ x ∈ s, CmWithinAt M k f s x

def Cm (k : ℕ∞ω) (f : M → E) : Prop :=
  ∀ x, CmAt M k f x

@[irreducible] def mderiv (f : M → E) (x : M) : V m →L[ℝ] E :=
  fderiv ℝ (f ∘ (M.chart x).symm) (M.chart x x)

variable {M} {N : Mfd n} {k r : ℕ∞ω}
  {f f' : M → E} {g : N → E} {s t : Set M} {u : Set N} {x : M}

lemma CmWithinAt.chart (h : CmWithinAt M k f s x)
    {a : M} (hx : x ∈ (M.chart a).source) :
    ContDiffWithinAt ℝ k (f ∘ (M.chart a).symm) ((M.chart a).symm ⁻¹' s) (M.chart a x) :=
  h.chart' a hx

lemma CmAt.chart_at (h : CmAt M k f x) {a : M} (hx : x ∈ (M.chart a).source) :
    ContDiffAt ℝ k (f ∘ (M.chart a).symm) (M.chart a x) :=
  contDiffWithinAt_univ.mp (CmWithinAt.chart h hx)

lemma CmWithinAt.continuousWithinAt (h : CmWithinAt M k f s x) : ContinuousWithinAt f s x := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  have he : e.source ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)
  have hm : MapsTo e (s ∩ e.source) (e.symm ⁻¹' s) := by
    intro y hy
    simpa only [mem_preimage, e.left_inv hy.2] using hy.1
  have H := ((h.chart hx).continuousWithinAt.comp
    (e.continuousAt hx).continuousWithinAt hm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin he)
  exact H.congr_of_eventuallyEq (mem_of_superset he (fun _ hy =>
    congrArg f (e.left_inv hy).symm)) (congrArg f (e.left_inv hx).symm)

lemma CmAt.continuousAt (h : CmAt M k f x) : ContinuousAt f x :=
  (continuousWithinAt_univ ..).mp (CmWithinAt.continuousWithinAt h)

lemma CmOn.continuousOn (h : CmOn M k f s) : ContinuousOn f s :=
  fun _ hx => (h _ hx).continuousWithinAt

lemma Cm.continuous (h : Cm M k f) : Continuous f :=
  continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)

lemma CmWithinAt.of_le (h : CmWithinAt M k f s x) (hr : r ≤ k) : CmWithinAt M r f s x :=
  ⟨fun _ ha => (h.chart ha).of_le hr⟩

lemma CmAt.of_le (h : CmAt M k f x) (hr : r ≤ k) : CmAt M r f x :=
  CmWithinAt.of_le h hr

lemma CmOn.of_le (h : CmOn M k f s) (hr : r ≤ k) : CmOn M r f s :=
  fun y hy => (h y hy).of_le hr

lemma Cm.of_le (h : Cm M k f) (hr : r ≤ k) : Cm M r f :=
  fun y => (h y).of_le hr

lemma CmWithinAt.mono_of_mem_nhdsWithin (h : CmWithinAt M k f s x)
    (hst : s ∈ 𝓝[t] x) : CmWithinAt M k f t x :=
  ⟨fun a ha =>
    (h.chart ha).mono_of_mem_nhdsWithin ((M.chart a).tendsto_symm_nhdsWithin t ha hst)⟩

lemma CmWithinAt.mono (h : CmWithinAt M k f s x)
    (hts : t ⊆ s) : CmWithinAt M k f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin hts)

lemma CmOn.mono (h : CmOn M k f s) (hts : t ⊆ s) : CmOn M k f t :=
  fun y hy => (h y (hts hy)).mono hts

lemma CmAt.cmWithinAt (h : CmAt M k f x) : CmWithinAt M k f s x :=
  CmWithinAt.mono h (subset_univ _)

lemma CmWithinAt.cmAt (h : CmWithinAt M k f s x) (hs : s ∈ 𝓝 x) : CmAt M k f x :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

lemma Cm.cmAt (h : Cm M k f) : CmAt M k f x := h x

lemma Cm.cmWithinAt (h : Cm M k f) : CmWithinAt M k f s x := (h x).cmWithinAt

lemma Cm.cmOn (h : Cm M k f) : CmOn M k f s := fun _ _ => h.cmWithinAt

lemma CmOn.cmWithinAt (h : CmOn M k f s) (hx : x ∈ s) : CmWithinAt M k f s x := h x hx

lemma CmOn.cmAt (h : CmOn M k f s) (hx : s ∈ 𝓝 x) : CmAt M k f x :=
  (h x (mem_of_mem_nhds hx)).cmAt hx

lemma cmOn_univ : CmOn M k f univ ↔ Cm M k f :=
  ⟨fun h x => h x trivial, Cm.cmOn⟩

lemma cmWithinAt_univ : CmWithinAt M k f univ x ↔ CmAt M k f x := Iff.rfl

lemma cmOn_iff_of_isOpen (hs : IsOpen s) :
    CmOn M k f s ↔ ∀ x ∈ s, CmAt M k f x :=
  ⟨fun h _ hx => h.cmAt (hs.mem_nhds hx), fun h x hx => (h x hx).cmWithinAt⟩

lemma CmWithinAt.congr_of_eventuallyEq (h : CmWithinAt M k f s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : f' x = f x) : CmWithinAt M k f' s x := by
  refine ⟨fun a ha => (h.chart ha).congr_of_eventuallyEq
    (he.comp_tendsto ((M.chart a).tendsto_symm_nhdsWithin s ha)) ?_⟩
  simp only [Function.comp_apply, (M.chart a).left_inv ha, hx]

lemma CmWithinAt.congr_of_eventuallyEq_of_mem (h : CmWithinAt M k f s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : CmWithinAt M k f' s x :=
  h.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

lemma CmAt.congr_of_eventuallyEq (h : CmAt M k f x)
    (he : f' =ᶠ[𝓝 x] f) : CmAt M k f' x :=
  CmWithinAt.congr_of_eventuallyEq h (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

lemma CmOn.congr (h : CmOn M k f s) (he : EqOn f' f s) : CmOn M k f' s :=
  fun x hx => (h x hx).congr_of_eventuallyEq_of_mem
    (mem_of_superset self_mem_nhdsWithin he) hx

lemma cm_const {y : E} : Cm M k (fun _ => y) :=
  fun _ => ⟨fun _ _ => contDiffWithinAt_const⟩

lemma cmAt_const {y : E} : CmAt M k (fun _ => y) x := cm_const.cmAt

lemma cmWithinAt_const {y : E} : CmWithinAt M k (fun _ => y) s x := cm_const.cmWithinAt

lemma cmOn_const {y : E} : CmOn M k (fun _ => y) s := cm_const.cmOn

/-! ### Composition -/

section
variable {p : M → N}

lemma CmWithinAt.comp (x : M) (hg : CmWithinAt N k g u (p x))
    (hp : CdWithinAt M N k p s x) (h : MapsTo p s u) : CmWithinAt M k (g ∘ p) s x := by
  refine ⟨fun a ha => ?_⟩
  let e := M.chart a
  let d := N.chart (p x)
  let S := e.symm ⁻¹' s ∩ e.symm ⁻¹' (p ⁻¹' d.source)
  have hx : S ∈ 𝓝[e.symm ⁻¹' s] (e x) := inter_mem self_mem_nhdsWithin
    (e.tendsto_symm_nhdsWithin s ha (hp.1 (d.open_source.mem_nhds (N.mem _))))
  have hm : MapsTo (inCharts M N p a (p x)) S (d.symm ⁻¹' u) := by
    intro y hy
    change d.symm (d (p (e.symm y))) ∈ u
    rw [d.left_inv hy.2]
    exact h hy.1
  have H := (hg.chart (N.mem _)).comp_of_eq _
    ((hp.2 a _ ha (N.mem _)).mono inter_subset_left) hm
    (by simp only [inCharts, Function.comp_apply, (M.chart a).left_inv ha])
  refine (H.congr ?_ ?_).mono_of_mem_nhdsWithin hx
  · exact fun _ hy => congrArg g (d.left_inv hy.2).symm
  · exact congrArg g (d.left_inv (by rw [e.left_inv ha]; exact N.mem _)).symm

lemma CmAt.comp (x : M) (hg : CmAt N k g (p x)) (hf : CdAt M N k p x) :
    CmAt M k (g ∘ p) x :=
  CmWithinAt.comp x hg hf (mapsTo_univ _ _)

lemma CmAt.comp_cdWithinAt (x : M) (hg : CmAt N k g (p x))
    (hf : CdWithinAt M N k p s x) : CmWithinAt M k (g ∘ p) s x :=
  CmWithinAt.comp x hg hf (mapsTo_univ _ _)

lemma CmOn.comp (hg : CmOn N k g u) (hf : CdOn M N k p s) (h : MapsTo p s u) :
    CmOn M k (g ∘ p) s :=
  fun x hx => (hg _ (h hx)).comp x (hf x hx) h

lemma Cm.comp (hg : Cm N k g) (hf : Cd M N k p) : Cm M k (g ∘ p) :=
  fun x => (hg _).comp x (hf x)

lemma Cm.comp_cdOn (hg : Cm N k g) (hf : CdOn M N k p s) : CmOn M k (g ∘ p) s :=
  hg.cmOn.comp hf (mapsTo_univ _ _)

end

/-! ### Charts and orders -/

section Flat
variable {F : V m → E} {S : Set (V m)} {z : V m}

lemma cmWithinAt_flat_iff :
    CmWithinAt (flat m) k F S z ↔ ContDiffWithinAt ℝ k F S z :=
  ⟨fun h => h.chart' z trivial, fun h => ⟨fun _ _ => h⟩⟩

lemma cmAt_flat_iff : CmAt (flat m) k F z ↔ ContDiffAt ℝ k F z :=
  cmWithinAt_flat_iff.trans contDiffWithinAt_univ

lemma cmOn_flat_iff : CmOn (flat m) k F S ↔ ContDiffOn ℝ k F S :=
  forall₂_congr fun _ _ => cmWithinAt_flat_iff

lemma cm_flat_iff : Cm (flat m) k F ↔ ContDiff ℝ k F :=
  cmOn_univ.symm.trans (cmOn_flat_iff.trans contDiffOn_univ)

end Flat

variable {e : OpenPartialHomeomorph M (V m)}

lemma cmWithinAt_iff_source (he : IsChart M k e) (hx : x ∈ e.source) :
    CmWithinAt M k f s x ↔ CmWithinAt (flat m) k (f ∘ e.symm) (e.symm ⁻¹' s) (e x) := by
  constructor
  · intro h
    have h' : CmWithinAt M k f s (e.symm (e x)) := by rwa [e.left_inv hx]
    exact h'.comp _ (he.symm_cdAt (e.map_source hx)).cdWithinAt (fun _ h => h)
  · intro h
    have hs : e.source ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)
    have hm : MapsTo e (s ∩ e.source) (e.symm ⁻¹' s) := by
      intro y hy
      simpa only [mem_preimage, e.left_inv hy.2] using hy.1
    have H := (h.comp x (he.cdAt hx).cdWithinAt hm).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin hs)
    exact H.congr_of_eventuallyEq
      (mem_of_superset hs (fun _ hy => congrArg f (e.left_inv hy).symm))
      (congrArg f (e.left_inv hx).symm)

lemma cmWithinAt_iff (he : IsChart M k e) (hx : x ∈ e.source) :
    CmWithinAt M k f s x ↔ ContDiffWithinAt ℝ k (f ∘ e.symm) (e.symm ⁻¹' s) (e x) :=
  (cmWithinAt_iff_source he hx).trans cmWithinAt_flat_iff

lemma cmAt_iff (he : IsChart M k e) (hx : x ∈ e.source) :
    CmAt M k f x ↔ ContDiffAt ℝ k (f ∘ e.symm) (e x) :=
  (cmWithinAt_iff he hx).trans contDiffWithinAt_univ

lemma CmWithinAt.eventually (h : CmWithinAt M k f s x)
    (hM : Reg M k) (hk : k ≠ ∞) :
    ∀ᶠ y in 𝓝[s] x, CmWithinAt M k f s y := by
  let e := M.chart x
  have hx : x ∈ e.source := M.mem x
  have ha := (h.chart hx).eventually hk
  have he : e.source ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)
  have ht : Tendsto e (𝓝[s] x) (𝓝[insert (e x) (e.symm ⁻¹' s)] (e x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (e.continuousAt hx).continuousWithinAt
      (mem_of_superset (inter_mem self_mem_nhdsWithin he) (fun y hy => Or.inr (by
        rw [mem_preimage, e.left_inv hy.2]; exact hy.1)))
  filter_upwards [he, ht.eventually ha]
    with y hye hd
  exact (cmWithinAt_iff (hM.isChart _) hye).mpr hd

lemma CmAt.eventually (h : CmAt M k f x)
    (hM : Reg M k) (hk : k ≠ ∞) :
    ∀ᶠ y in 𝓝 x, CmAt M k f y := by
  simpa only [nhdsWithin_univ, cmWithinAt_univ] using CmWithinAt.eventually h hM hk

lemma cmWithinAt_infty : CmWithinAt M ∞ f s x ↔ ∀ k : ℕ, CmWithinAt M k f s x :=
  ⟨fun h k => ⟨fun _ ha => contDiffWithinAt_infty.mp (h.chart ha) k⟩,
    fun h => ⟨fun _ ha => contDiffWithinAt_infty.mpr (fun k => (h k).chart ha)⟩⟩

lemma cmAt_infty : CmAt M ∞ f x ↔ ∀ k : ℕ, CmAt M k f x :=
  cmWithinAt_infty

lemma cmOn_infty : CmOn M ∞ f s ↔ ∀ k : ℕ, CmOn M k f s :=
  ⟨fun h k x hx => cmWithinAt_infty.mp (h x hx) k,
    fun h x hx => cmWithinAt_infty.mpr (fun k => h k x hx)⟩

lemma cm_infty : Cm M ∞ f ↔ ∀ k : ℕ, Cm M k f :=
  ⟨fun h k x => cmAt_infty.mp (h x) k, fun h x => cmAt_infty.mpr (fun k => h k x)⟩

lemma cmOn_zero : CmOn M 0 f s ↔ ContinuousOn f s := by
  refine ⟨CmOn.continuousOn, fun h x hx => ⟨fun a ha => ?_⟩⟩
  let e := M.chart a
  have hS : ContinuousOn (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) :=
    h.comp (e.continuousOn_symm.mono inter_subset_left) (fun _ hy => hy.2)
  apply ((contDiffOn_zero.mpr hS) _ ?_).mono_of_mem_nhdsWithin
  · exact inter_mem
      (mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source ha))) self_mem_nhdsWithin
  · exact ⟨e.map_source ha, show e.symm (e x) ∈ s by rwa [e.left_inv ha]⟩

lemma cm_zero : Cm M 0 f ↔ Continuous f :=
  cmOn_univ.symm.trans (cmOn_zero.trans continuousOn_univ)

/-! ### Linear source or target -/

section LinearSource
attribute [-instance] Mfd.top
variable (M) [NormedAddCommGroup M] [NormedSpace ℝ M] [LinearCharts (M := M)]

lemma cmWithinAt_iff_contDiffWithinAt :
    CmWithinAt M k f s x ↔ ContDiffWithinAt ℝ k f s x := by
  rw [← (linChart M).symm.contDiffWithinAt_comp_iff]
  refine ⟨fun h => ?_, fun h => ⟨fun _ _ => ?_⟩⟩
  · have H := h.chart (M.mem x)
    rw [linChart_symm_eq, linChart_eq] at H
    exact H
  · rw [linChart_symm_eq, linChart_eq]
    exact h

lemma cmAt_iff_contDiffAt : CmAt M k f x ↔ ContDiffAt ℝ k f x :=
  (cmWithinAt_iff_contDiffWithinAt M).trans contDiffWithinAt_univ

lemma cmOn_iff_contDiffOn : CmOn M k f s ↔ ContDiffOn ℝ k f s :=
  forall₂_congr fun _ _ => cmWithinAt_iff_contDiffWithinAt M

lemma cm_iff_contDiff : Cm M k f ↔ ContDiff ℝ k f :=
  cmOn_univ.symm.trans ((cmOn_iff_contDiffOn M).trans contDiffOn_univ)

end LinearSource

section LinearTarget
variable (N) [NormedAddCommGroup N] [NormedSpace ℝ N] [LinearCharts (M := N)]
  {p : M → N}

lemma cdWithinAt_iff_cmWithinAt :
    CdWithinAt M N k p s x ↔ CmWithinAt M k p s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart N).trans ⟨CmWithinAt.mk, CmWithinAt.chart'⟩

lemma cdAt_iff_cmAt : CdAt M N k p x ↔ CmAt M k p x := cdWithinAt_iff_cmWithinAt N

lemma cdOn_iff_cmOn : CdOn M N k p s ↔ CmOn M k p s :=
  forall₂_congr fun _ _ => cdWithinAt_iff_cmWithinAt N

lemma cd_iff_cm : Cd M N k p ↔ Cm M k p :=
  forall_congr' fun _ => cdAt_iff_cmAt N

lemma CmWithinAt.cdWithinAt (h : CmWithinAt M k p s x) : CdWithinAt M N k p s x :=
  (cdWithinAt_iff_cmWithinAt N).mpr h

lemma CmAt.cdAt (h : CmAt M k p x) : CdAt M N k p x :=
  (cdAt_iff_cmAt N).mpr h

lemma CmOn.cdOn (h : CmOn M k p s) : CdOn M N k p s :=
  (cdOn_iff_cmOn N).mpr h

lemma Cm.cd (h : Cm M k p) : Cd M N k p :=
  (cd_iff_cm N).mpr h

variable {N}

lemma CdWithinAt.cmWithinAt (h : CdWithinAt M N k p s x) : CmWithinAt M k p s x :=
  (cdWithinAt_iff_cmWithinAt N).mp h

lemma CdAt.cmAt (h : CdAt M N k p x) : CmAt M k p x :=
  (cdAt_iff_cmAt N).mp h

lemma CdOn.cmOn (h : CdOn M N k p s) : CmOn M k p s :=
  (cdOn_iff_cmOn N).mp h

lemma Cd.cm (h : Cd M N k p) : Cm M k p :=
  (cd_iff_cm N).mp h

end LinearTarget

/-! ### Postcomposition and algebra -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {p : E → F} {v : Set E}

lemma CmWithinAt.postcompWithin (hf : CmWithinAt M k f s x)
    (hp : ContDiffWithinAt ℝ k p v (f x)) (hs : MapsTo f s v) :
    CmWithinAt M k (p ∘ f) s x :=
  ⟨fun a ha => hp.comp_of_eq _ (hf.chart ha) (fun _ hy => hs hy)
    (congrArg f ((M.chart a).left_inv ha))⟩

lemma CmWithinAt.postcomp (hf : CmWithinAt M k f s x)
    (hp : ContDiffAt ℝ k p (f x)) : CmWithinAt M k (p ∘ f) s x :=
  hf.postcompWithin hp.contDiffWithinAt (mapsTo_univ _ _)

lemma CmAt.postcomp (hf : CmAt M k f x) (hp : ContDiffAt ℝ k p (f x)) :
    CmAt M k (p ∘ f) x :=
  CmWithinAt.postcomp hf hp

lemma CmOn.postcompOn (hf : CmOn M k f s) (hp : ContDiffOn ℝ k p v) (hs : MapsTo f s v) :
    CmOn M k (p ∘ f) s :=
  fun x hx => (hf x hx).postcompWithin (hp _ (hs hx)) hs

lemma CmOn.postcomp (hf : CmOn M k f s) (hp : ContDiff ℝ k p) :
    CmOn M k (p ∘ f) s :=
  fun x hx => (hf x hx).postcomp hp.contDiffAt

lemma Cm.postcomp (hf : Cm M k f) (hp : ContDiff ℝ k p) :
    Cm M k (p ∘ f) :=
  fun x => (hf x).postcomp hp.contDiffAt

end

lemma CmWithinAt.neg (hf : CmWithinAt M k f s x) :
    CmWithinAt M k (fun x => -f x) s x :=
  ⟨fun _ ha => ContDiffWithinAt.neg (hf.chart ha)⟩

lemma CmAt.neg (hf : CmAt M k f x) :
    CmAt M k (fun x => -f x) x :=
  CmWithinAt.neg hf

lemma CmOn.neg (hf : CmOn M k f s) :
    CmOn M k (fun x => -f x) s :=
  fun x hy => CmWithinAt.neg (hf x hy)

lemma Cm.neg (hf : Cm M k f) :
    Cm M k (fun x => -f x) :=
  fun x => CmAt.neg (hf x)

lemma CmWithinAt.add (hf : CmWithinAt M k f s x) (hf' : CmWithinAt M k f' s x) :
    CmWithinAt M k (fun x => f x + f' x) s x :=
  ⟨fun _ ha => ContDiffWithinAt.add (hf.chart ha) (hf'.chart ha)⟩

lemma CmAt.add (hf : CmAt M k f x) (hf' : CmAt M k f' x) :
    CmAt M k (fun x => f x + f' x) x :=
  CmWithinAt.add hf hf'

lemma CmOn.add (hf : CmOn M k f s) (hf' : CmOn M k f' s) :
    CmOn M k (fun x => f x + f' x) s :=
  fun x hy => CmWithinAt.add (hf x hy) (hf' x hy)

lemma Cm.add (hf : Cm M k f) (hf' : Cm M k f') :
    Cm M k (fun x => f x + f' x) :=
  fun x => CmAt.add (hf x) (hf' x)

lemma CmWithinAt.sub (hf : CmWithinAt M k f s x) (hf' : CmWithinAt M k f' s x) :
    CmWithinAt M k (fun x => f x - f' x) s x :=
  ⟨fun _ ha => ContDiffWithinAt.sub (hf.chart ha) (hf'.chart ha)⟩

lemma CmAt.sub (hf : CmAt M k f x) (hf' : CmAt M k f' x) :
    CmAt M k (fun x => f x - f' x) x :=
  CmWithinAt.sub hf hf'

lemma CmOn.sub (hf : CmOn M k f s) (hf' : CmOn M k f' s) :
    CmOn M k (fun x => f x - f' x) s :=
  fun x hy => CmWithinAt.sub (hf x hy) (hf' x hy)

lemma Cm.sub (hf : Cm M k f) (hf' : Cm M k f') :
    Cm M k (fun x => f x - f' x) :=
  fun x => CmAt.sub (hf x) (hf' x)

section
variable {p : M → F} {z : M → E × F} {L : M → E →L[ℝ] F}

lemma CmWithinAt.prodMk (hf : CmWithinAt M k f s x) (hp : CmWithinAt M k p s x) :
    CmWithinAt M k (fun x => (f x, p x)) s x :=
  ⟨fun _ ha => ContDiffWithinAt.prodMk (hf.chart ha) (hp.chart ha)⟩

lemma CmAt.prodMk (hf : CmAt M k f x) (hp : CmAt M k p x) :
    CmAt M k (fun x => (f x, p x)) x :=
  CmWithinAt.prodMk hf hp

lemma CmOn.prodMk (hf : CmOn M k f s) (hp : CmOn M k p s) :
    CmOn M k (fun x => (f x, p x)) s :=
  fun x hy => CmWithinAt.prodMk (hf x hy) (hp x hy)

lemma Cm.prodMk (hf : Cm M k f) (hp : Cm M k p) :
    Cm M k (fun x => (f x, p x)) :=
  fun x => CmAt.prodMk (hf x) (hp x)

lemma CmWithinAt.fst (hz : CmWithinAt M k z s x) :
    CmWithinAt M k (fun x => (z x).1) s x :=
  ⟨fun _ ha => ContDiffWithinAt.fst (hz.chart ha)⟩

lemma CmAt.fst (hz : CmAt M k z x) :
    CmAt M k (fun x => (z x).1) x :=
  CmWithinAt.fst hz

lemma CmOn.fst (hz : CmOn M k z s) :
    CmOn M k (fun x => (z x).1) s :=
  fun x hy => CmWithinAt.fst (hz x hy)

lemma Cm.fst (hz : Cm M k z) :
    Cm M k (fun x => (z x).1) :=
  fun x => CmAt.fst (hz x)

lemma CmWithinAt.snd (hz : CmWithinAt M k z s x) :
    CmWithinAt M k (fun x => (z x).2) s x :=
  ⟨fun _ ha => ContDiffWithinAt.snd (hz.chart ha)⟩

lemma CmAt.snd (hz : CmAt M k z x) :
    CmAt M k (fun x => (z x).2) x :=
  CmWithinAt.snd hz

lemma CmOn.snd (hz : CmOn M k z s) :
    CmOn M k (fun x => (z x).2) s :=
  fun x hy => CmWithinAt.snd (hz x hy)

lemma Cm.snd (hz : Cm M k z) :
    Cm M k (fun x => (z x).2) :=
  fun x => CmAt.snd (hz x)

lemma CmWithinAt.clm_apply (hL : CmWithinAt M k L s x) (hf : CmWithinAt M k f s x) :
    CmWithinAt M k (fun x => L x (f x)) s x :=
  ⟨fun _ ha => ContDiffWithinAt.clm_apply (hL.chart ha) (hf.chart ha)⟩

lemma CmAt.clm_apply (hL : CmAt M k L x) (hf : CmAt M k f x) :
    CmAt M k (fun x => L x (f x)) x :=
  CmWithinAt.clm_apply hL hf

lemma CmOn.clm_apply (hL : CmOn M k L s) (hf : CmOn M k f s) :
    CmOn M k (fun x => L x (f x)) s :=
  fun x hy => CmWithinAt.clm_apply (hL x hy) (hf x hy)

lemma Cm.clm_apply (hL : Cm M k L) (hf : Cm M k f) :
    Cm M k (fun x => L x (f x)) :=
  fun x => CmAt.clm_apply (hL x) (hf x)

end

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : M → R}

lemma CmWithinAt.mul (ha : CmWithinAt M k a s x) (hb : CmWithinAt M k b s x) :
    CmWithinAt M k (fun x => a x * b x) s x :=
  ⟨fun _ hx => ContDiffWithinAt.mul (ha.chart hx) (hb.chart hx)⟩

lemma CmAt.mul (ha : CmAt M k a x) (hb : CmAt M k b x) :
    CmAt M k (fun x => a x * b x) x :=
  CmWithinAt.mul ha hb

lemma CmOn.mul (ha : CmOn M k a s) (hb : CmOn M k b s) :
    CmOn M k (fun x => a x * b x) s :=
  fun x hy => CmWithinAt.mul (ha x hy) (hb x hy)

lemma Cm.mul (ha : Cm M k a) (hb : Cm M k b) :
    Cm M k (fun x => a x * b x) :=
  fun x => CmAt.mul (ha x) (hb x)

lemma CmWithinAt.pow (hb : CmWithinAt M k b s x) (l : ℕ) :
    CmWithinAt M k (fun x => b x ^ l) s x :=
  ⟨fun _ ha => ContDiffWithinAt.pow (hb.chart ha) l⟩

lemma CmAt.pow (hb : CmAt M k b x) (l : ℕ) :
    CmAt M k (fun x => b x ^ l) x :=
  CmWithinAt.pow hb l

lemma CmOn.pow (hb : CmOn M k b s) (l : ℕ) :
    CmOn M k (fun x => b x ^ l) s :=
  fun x hy => CmWithinAt.pow (hb x hy) l

lemma Cm.pow (hb : Cm M k b) (l : ℕ) :
    Cm M k (fun x => b x ^ l) :=
  fun x => CmAt.pow (hb x) l

variable [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

lemma CmWithinAt.smul (hb : CmWithinAt M k b s x) (hf : CmWithinAt M k f s x) :
    CmWithinAt M k (fun x => b x • f x) s x :=
  ⟨fun _ ha => ContDiffWithinAt.smul (hb.chart ha) (hf.chart ha)⟩

lemma CmAt.smul (hb : CmAt M k b x) (hf : CmAt M k f x) :
    CmAt M k (fun x => b x • f x) x :=
  CmWithinAt.smul hb hf

lemma CmOn.smul (hb : CmOn M k b s) (hf : CmOn M k f s) :
    CmOn M k (fun x => b x • f x) s :=
  fun x hy => CmWithinAt.smul (hb x hy) (hf x hy)

lemma Cm.smul (hb : Cm M k b) (hf : Cm M k f) :
    Cm M k (fun x => b x • f x) :=
  fun x => CmAt.smul (hb x) (hf x)

end

section
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K] {b c : M → K}

lemma CmWithinAt.inv (hb : CmWithinAt M k b s x) (hx : b x ≠ 0) :
    CmWithinAt M k (fun x => (b x)⁻¹) s x :=
  ⟨fun a ha => ContDiffWithinAt.inv (hb.chart ha)
    (by rwa [(M.chart a).left_inv ha])⟩

lemma CmAt.inv (hb : CmAt M k b x) (hx : b x ≠ 0) :
    CmAt M k (fun x => (b x)⁻¹) x :=
  CmWithinAt.inv hb hx

lemma CmOn.inv (hb : CmOn M k b s) (hx : ∀ x ∈ s, b x ≠ 0) :
    CmOn M k (fun x => (b x)⁻¹) s :=
  fun x hy => CmWithinAt.inv (hb x hy) (hx x hy)

lemma Cm.inv (hb : Cm M k b) (hx : ∀ x, b x ≠ 0) :
    Cm M k (fun x => (b x)⁻¹) :=
  fun x => CmAt.inv (hb x) (hx x)

lemma CmWithinAt.div (hb : CmWithinAt M k b s x) (hc : CmWithinAt M k c s x) (hx : c x ≠ 0) :
    CmWithinAt M k (fun x => b x / c x) s x := by
  simpa only [div_eq_mul_inv] using hb.mul (hc.inv hx)

lemma CmAt.div (hb : CmAt M k b x) (hc : CmAt M k c x) (hx : c x ≠ 0) :
    CmAt M k (fun x => b x / c x) x :=
  CmWithinAt.div hb hc hx

lemma CmOn.div (hb : CmOn M k b s) (hc : CmOn M k c s) (hx : ∀ x ∈ s, c x ≠ 0) :
    CmOn M k (fun x => b x / c x) s :=
  fun x hy => CmWithinAt.div (hb x hy) (hc x hy) (hx x hy)

lemma Cm.div (hb : Cm M k b) (hc : Cm M k c) (hx : ∀ x, c x ≠ 0) :
    Cm M k (fun x => b x / c x) :=
  fun x => CmAt.div (hb x) (hc x) (hx x)

end

variable {ι : Type*}

section
variable {p : ι → M → E} {I : Finset ι}

lemma CmWithinAt.sum (h : ∀ i ∈ I, CmWithinAt M k (p i) s x) :
    CmWithinAt M k (fun x => ∑ i ∈ I, p i x) s x :=
  ⟨fun _ ha => ContDiffWithinAt.sum fun i hi => (h i hi).chart ha⟩

lemma CmAt.sum (h : ∀ i ∈ I, CmAt M k (p i) x) :
    CmAt M k (fun x => ∑ i ∈ I, p i x) x :=
  CmWithinAt.sum h

lemma CmOn.sum (h : ∀ i ∈ I, CmOn M k (p i) s) :
    CmOn M k (fun x => ∑ i ∈ I, p i x) s :=
  fun x hx => CmWithinAt.sum fun i hi => h i hi x hx

lemma Cm.sum (h : ∀ i ∈ I, Cm M k (p i)) :
    Cm M k (fun x => ∑ i ∈ I, p i x) :=
  fun x => CmAt.sum fun i hi => h i hi x

end

section
variable [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, NormedSpace ℝ (G i)] {p : M → ∀ i, G i}

lemma cmWithinAt_pi : CmWithinAt M k p s x ↔ ∀ i, CmWithinAt M k (fun x => p x i) s x :=
  ⟨fun h i => ⟨fun _ ha => contDiffWithinAt_pi.mp (h.chart ha) i⟩,
    fun h => ⟨fun _ ha => contDiffWithinAt_pi.mpr (fun i => (h i).chart ha)⟩⟩

lemma cmAt_pi : CmAt M k p x ↔ ∀ i, CmAt M k (fun x => p x i) x :=
  cmWithinAt_pi

lemma cmOn_pi : CmOn M k p s ↔ ∀ i, CmOn M k (fun x => p x i) s :=
  ⟨fun h i x hx => cmWithinAt_pi.mp (h x hx) i, fun h x hx => cmWithinAt_pi.mpr fun i => h i x hx⟩

lemma cm_pi : Cm M k p ↔ ∀ i, Cm M k (fun x => p x i) :=
  ⟨fun h i x => cmAt_pi.mp (h x) i, fun h x => cmAt_pi.mpr fun i => h i x⟩

lemma CmWithinAt.apply (h : CmWithinAt M k p s x) (i : ι) :
    CmWithinAt M k (fun x => p x i) s x :=
  cmWithinAt_pi.mp h i

lemma CmAt.apply (h : CmAt M k p x) (i : ι) :
    CmAt M k (fun x => p x i) x :=
  cmAt_pi.mp h i

lemma CmOn.apply (h : CmOn M k p s) (i : ι) :
    CmOn M k (fun x => p x i) s :=
  cmOn_pi.mp h i

lemma Cm.apply (h : Cm M k p) (i : ι) :
    Cm M k (fun x => p x i) :=
  cm_pi.mp h i

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
