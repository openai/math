module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Basic manifold smoothness API
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

variable {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p} {k r : ℕ∞ω}
  {f f' : M → N} {g : N → P} {s t : Set M} {u : Set N} {x : M}

lemma CdWithinAt.continuousWithinAt (h : CdWithinAt M N k f s x) : ContinuousWithinAt f s x :=
  h.1

lemma CdAt.continuousAt (h : CdAt M N k f x) : ContinuousAt f x :=
  (continuousWithinAt_univ ..).mp h.1

lemma CdOn.continuousOn (h : CdOn M N k f s) : ContinuousOn f s :=
  fun _ hx => (h _ hx).1

lemma Cd.continuous (h : Cd M N k f) : Continuous f :=
  continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)

lemma CdWithinAt.of_le (h : CdWithinAt M N k f s x) (hr : r ≤ k) : CdWithinAt M N r f s x :=
  ⟨h.1, fun a b ha hb => (h.2 a b ha hb).of_le hr⟩

lemma CdAt.of_le (h : CdAt M N k f x) (hr : r ≤ k) : CdAt M N r f x :=
  CdWithinAt.of_le h hr

lemma CdOn.of_le (h : CdOn M N k f s) (hr : r ≤ k) : CdOn M N r f s :=
  fun y hy => (h y hy).of_le hr

lemma Cd.of_le (h : Cd M N k f) (hr : r ≤ k) : Cd M N r f :=
  fun y => (h y).of_le hr

lemma Extensions.OpenPartialHomeomorph.tendsto_symm_nhdsWithin
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (S : Set X) {a : X} (ha : a ∈ e.source) :
    Tendsto e.symm (𝓝[e.symm ⁻¹' S] (e a)) (𝓝[S] a) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((e.tendsto_symm ha).mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin

open Extensions

lemma CdWithinAt.mono_of_mem_nhdsWithin (h : CdWithinAt M N k f s x)
    (hst : s ∈ 𝓝[t] x) : CdWithinAt M N k f t x :=
  ⟨h.1.mono_of_mem_nhdsWithin hst, fun a b ha hb =>
    (h.2 a b ha hb).mono_of_mem_nhdsWithin ((M.chart a).tendsto_symm_nhdsWithin t ha hst)⟩

lemma CdWithinAt.mono (h : CdWithinAt M N k f s x)
    (hts : t ⊆ s) : CdWithinAt M N k f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin hts)

lemma CdOn.mono (h : CdOn M N k f s) (hts : t ⊆ s) : CdOn M N k f t :=
  fun y hy => (h y (hts hy)).mono hts

lemma CdAt.cdWithinAt (h : CdAt M N k f x) : CdWithinAt M N k f s x :=
  CdWithinAt.mono h (subset_univ _)

lemma CdWithinAt.cdAt (h : CdWithinAt M N k f s x) (hs : s ∈ 𝓝 x) : CdAt M N k f x :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

lemma Cd.cdAt (h : Cd M N k f) : CdAt M N k f x := h x

lemma Cd.cdWithinAt (h : Cd M N k f) : CdWithinAt M N k f s x := (h x).cdWithinAt

lemma Cd.cdOn (h : Cd M N k f) : CdOn M N k f s := fun _ _ => h.cdWithinAt

lemma CdOn.cdWithinAt (h : CdOn M N k f s) (hx : x ∈ s) : CdWithinAt M N k f s x := h x hx

lemma CdOn.cdAt (h : CdOn M N k f s) (hx : s ∈ 𝓝 x) : CdAt M N k f x :=
  (h x (mem_of_mem_nhds hx)).cdAt hx

lemma cdOn_univ : CdOn M N k f univ ↔ Cd M N k f :=
  ⟨fun h x => h x trivial, Cd.cdOn⟩

lemma cdWithinAt_univ : CdWithinAt M N k f univ x ↔ CdAt M N k f x := Iff.rfl

lemma cdOn_iff_of_isOpen (hs : IsOpen s) :
    CdOn M N k f s ↔ ∀ x ∈ s, CdAt M N k f x :=
  ⟨fun h _ hx => h.cdAt (hs.mem_nhds hx), fun h x hx => (h x hx).cdWithinAt⟩

lemma CdWithinAt.congr_of_eventuallyEq (h : CdWithinAt M N k f s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : f' x = f x) : CdWithinAt M N k f' s x := by
  refine ⟨h.1.congr_of_eventuallyEq he hx, fun a b ha hb => ?_⟩
  rw [hx] at hb
  apply (h.2 a b ha hb).congr_of_eventuallyEq
  · exact (he.comp_tendsto ((M.chart a).tendsto_symm_nhdsWithin s ha)).fun_comp _
  · simp only [inCharts, Function.comp_apply, (M.chart a).left_inv ha, hx]

lemma CdWithinAt.congr_of_eventuallyEq_of_mem (h : CdWithinAt M N k f s x)
    (he : f' =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : CdWithinAt M N k f' s x :=
  h.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

lemma CdAt.congr_of_eventuallyEq (h : CdAt M N k f x)
    (he : f' =ᶠ[𝓝 x] f) : CdAt M N k f' x :=
  CdWithinAt.congr_of_eventuallyEq h (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

lemma CdOn.congr (h : CdOn M N k f s) (he : EqOn f' f s) : CdOn M N k f' s :=
  fun x hx => (h x hx).congr_of_eventuallyEq_of_mem
    (mem_of_superset self_mem_nhdsWithin he) hx

lemma cd_const {y : N} : Cd M N k (fun _ => y) :=
  fun _ => ⟨continuousWithinAt_const, fun _ _ _ _ => by
    simp only [inCharts, Function.comp_def]; exact contDiffWithinAt_const⟩

lemma cdAt_const {y : N} : CdAt M N k (fun _ => y) x := cd_const.cdAt

lemma cdWithinAt_const {y : N} : CdWithinAt M N k (fun _ => y) s x := cd_const.cdWithinAt

lemma cdOn_const {y : N} : CdOn M N k (fun _ => y) s := cd_const.cdOn

/-! ### Composition -/

lemma inCharts_comp_aux {a : M} (hx : x ∈ (M.chart a).source) (b : P)
    (hf : ContinuousWithinAt f s x) (h : MapsTo f s u) :
    ∃ S ⊆ (M.chart a).symm ⁻¹' s, S ∈ 𝓝[(M.chart a).symm ⁻¹' s] (M.chart a x) ∧
      MapsTo (inCharts M N f a (f x)) S ((N.chart (f x)).symm ⁻¹' u) ∧
      EqOn (inCharts M P (g ∘ f) a b)
        (inCharts N P g (f x) b ∘ inCharts M N f a (f x)) (insert (M.chart a x) S) := by
  let e := M.chart a
  let d := N.chart (f x)
  let S := e.symm ⁻¹' s ∩ e.symm ⁻¹' (f ⁻¹' d.source)
  refine ⟨S, inter_subset_left, inter_mem self_mem_nhdsWithin
    (e.tendsto_symm_nhdsWithin s hx (hf (d.open_source.mem_nhds (N.mem _)))), ?_, ?_⟩
  · intro y hy
    change d.symm (d (f (e.symm y))) ∈ u
    rw [d.left_inv hy.2]
    exact h hy.1
  · intro y hy
    change _ = P.chart b (g (d.symm (d (f (e.symm y)))))
    rw [d.left_inv]
    · rfl
    · rcases hy with rfl | hy
      · rw [e.left_inv hx]
        exact N.mem _
      · exact hy.2

lemma CdWithinAt.comp (x : M) (hg : CdWithinAt N P k g u (f x))
    (hf : CdWithinAt M N k f s x) (h : MapsTo f s u) : CdWithinAt M P k (g ∘ f) s x := by
  refine ⟨hg.1.comp hf.1 h, fun a b ha hb => ?_⟩
  obtain ⟨S, hS, hx, hm, he⟩ := inCharts_comp_aux (g := g) ha b hf.1 h
  have H := (hg.2 _ b (N.mem _) hb).comp_of_eq _
    ((hf.2 a _ ha (N.mem _)).mono hS) hm
    (by simp only [inCharts, Function.comp_apply, (M.chart a).left_inv ha])
  exact (H.congr (fun _ hy => he (Or.inr hy)) (he (Or.inl rfl))).mono_of_mem_nhdsWithin hx

lemma CdAt.comp (x : M) (hg : CdAt N P k g (f x)) (hf : CdAt M N k f x) :
    CdAt M P k (g ∘ f) x :=
  CdWithinAt.comp x hg hf (mapsTo_univ _ _)

lemma CdAt.comp_cdWithinAt (x : M) (hg : CdAt N P k g (f x))
    (hf : CdWithinAt M N k f s x) : CdWithinAt M P k (g ∘ f) s x :=
  CdWithinAt.comp x hg hf (mapsTo_univ _ _)

lemma CdOn.comp (hg : CdOn N P k g u) (hf : CdOn M N k f s) (h : MapsTo f s u) :
    CdOn M P k (g ∘ f) s :=
  fun x hx => (hg _ (h hx)).comp x (hf x hx) h

lemma Cd.comp (hg : Cd N P k g) (hf : Cd M N k f) : Cd M P k (g ∘ f) :=
  fun x => (hg _).comp x (hf x)

lemma Cd.comp_cdOn (hg : Cd N P k g) (hf : CdOn M N k f s) : CdOn M P k (g ∘ f) s :=
  hg.cdOn.comp hf (mapsTo_univ _ _)

/-- Unfold atlas regularity in terms of transitions.
The all-chart definition avoids requiring this in composition lemmas. -/
lemma reg_iff : Reg M k ↔ ∀ a b : M, ContDiffOn ℝ k (M.chart b ∘ (M.chart a).symm)
    ((M.chart a).target ∩ (M.chart a).symm ⁻¹' (M.chart b).source) := by
  constructor
  · intro h a b y hy
    have H := (h ((M.chart a).symm y)).2 a b ((M.chart a).map_target hy.1) hy.2
    rw [(M.chart a).right_inv hy.1] at H
    exact H.mono (fun _ _ => trivial)
  · intro h x
    refine ⟨continuousWithinAt_id, fun a b ha hb => ?_⟩
    have hn := (M.chart b).open_source.mem_nhds hb
    exact ((h a b).contDiffAt (inter_mem
      ((M.chart a).open_target.mem_nhds ((M.chart a).map_source ha))
      ((M.chart a).tendsto_symm ha hn))).contDiffWithinAt

lemma Reg.id (h : Reg M k) : Cd M M k id := h

lemma Reg.of_le (h : Reg M k) (hr : r ≤ k) : Reg M r := h.id.of_le hr

lemma Mfd.reg_one (M : Mfd m) : Reg M 1 := reg_iff.mpr M.compat

/-! ### Flat space, charts -/

section Flat
variable {F : V m → V n} {S : Set (V m)} {z : V m}

lemma cdWithinAt_flat_iff :
    CdWithinAt (flat m) (flat n) k F S z ↔ ContDiffWithinAt ℝ k F S z :=
  ⟨fun h => h.2 z (F z) trivial trivial,
   fun h => ⟨h.continuousWithinAt, fun _ _ _ _ => h⟩⟩

lemma cdAt_flat_iff : CdAt (flat m) (flat n) k F z ↔ ContDiffAt ℝ k F z :=
  cdWithinAt_flat_iff.trans contDiffWithinAt_univ

lemma cdOn_flat_iff : CdOn (flat m) (flat n) k F S ↔ ContDiffOn ℝ k F S :=
  forall₂_congr fun _ _ => cdWithinAt_flat_iff

lemma cd_flat_iff : Cd (flat m) (flat n) k F ↔ ContDiff ℝ k F :=
  cdOn_univ.symm.trans (cdOn_flat_iff.trans contDiffOn_univ)

lemma reg_flat : Reg (flat m) k := cd_flat_iff.mpr contDiff_id

end Flat

variable {e : OpenPartialHomeomorph M (V m)} {d : OpenPartialHomeomorph N (V n)}

lemma IsChart.cdAt (he : IsChart M k e) (hx : x ∈ e.source) : CdAt M (flat m) k e x :=
  he.cdOn.cdAt (e.open_source.mem_nhds hx)

lemma IsChart.symm_cdAt (he : IsChart M k e) {y} (hy : y ∈ e.target) :
    CdAt (flat m) M k e.symm y :=
  he.symm_cdOn.cdAt (e.open_target.mem_nhds hy)

lemma IsChart.of_le (he : IsChart M k e) (hr : r ≤ k) : IsChart M r e :=
  ⟨he.cdOn.of_le hr, he.symm_cdOn.of_le hr⟩

lemma cdAt_chart (h : CdAt M M k id x) {a} (hx : x ∈ (M.chart a).source) :
    CdAt M (flat m) k (M.chart a) x :=
  ⟨((M.chart a).continuousAt hx).continuousWithinAt,
    fun _ _ hb _ => h.2 _ a hb hx⟩

lemma cdAt_chart_symm (h : CdAt M M k id x) {a} (hx : x ∈ (M.chart a).source) :
    CdAt (flat m) M k (M.chart a).symm (M.chart a x) := by
  refine ⟨((M.chart a).continuousAt_symm ((M.chart a).map_source hx)).continuousWithinAt,
    fun _ b _ hb => ?_⟩
  rw [(M.chart a).left_inv hx] at hb
  exact h.2 a b hx hb

lemma Reg.isChart (h : Reg M k) (a : M) : IsChart M k (M.chart a) := by
  refine ⟨fun y hy => (cdAt_chart (h y) hy).cdWithinAt, fun z hz => ?_⟩
  have H := cdAt_chart_symm (h _) ((M.chart a).map_target hz)
  rw [(M.chart a).right_inv hz] at H
  exact H.cdWithinAt

lemma Mfd.isChart (M : Mfd m) (a : M) : IsChart M 1 (M.chart a) := M.reg_one.isChart a

lemma cdWithinAt_iff_source (he : IsChart M k e) (hx : x ∈ e.source) :
    CdWithinAt M N k f s x ↔ CdWithinAt (flat m) N k (f ∘ e.symm) (e.symm ⁻¹' s) (e x) := by
  constructor
  · intro h
    have h' : CdWithinAt M N k f s (e.symm (e x)) := by rwa [e.left_inv hx]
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

lemma cdWithinAt_of_target (hd : IsChart N k d)
    (hx : f x ∈ d.source) (hs : f ⁻¹' d.source ∈ 𝓝[s] x)
    (h : CdWithinAt M (flat n) k (d ∘ f) s x) : CdWithinAt M N k f s x :=
  ((hd.symm_cdAt (d.map_source hx)).comp_cdWithinAt x h).congr_of_eventuallyEq
    (mem_of_superset hs (fun _ hy => (d.left_inv hy).symm))
    (d.left_inv hx).symm

lemma cdWithinAt_iff_target (hd : IsChart N k d) (hx : f x ∈ d.source) :
    CdWithinAt M N k f s x ↔
    ContinuousWithinAt f s x ∧ CdWithinAt M (flat n) k (d ∘ f) s x := by
  refine ⟨fun h => ⟨h.1, (hd.cdAt hx).comp_cdWithinAt x h⟩, ?_⟩
  rintro ⟨hc, h⟩
  exact cdWithinAt_of_target hd hx (hc (d.open_source.mem_nhds hx)) h

lemma cdWithinAt_iff (he : IsChart M k e) (hd : IsChart N k d)
    (hx : x ∈ e.source) (hy : f x ∈ d.source) :
    CdWithinAt M N k f s x ↔ ContinuousWithinAt f s x ∧
      ContDiffWithinAt ℝ k (d ∘ f ∘ e.symm) (e.symm ⁻¹' s) (e x) := by
  rw [cdWithinAt_iff_target hd hy, cdWithinAt_iff_source he hx, cdWithinAt_flat_iff]
  rfl

lemma cdAt_iff_source (he : IsChart M k e) (hx : x ∈ e.source) :
    CdAt M N k f x ↔ CdAt (flat m) N k (f ∘ e.symm) (e x) :=
  cdWithinAt_iff_source he hx

lemma cdAt_iff_target (hd : IsChart N k d) (hx : f x ∈ d.source) :
    CdAt M N k f x ↔ ContinuousAt f x ∧ CdAt M (flat n) k (d ∘ f) x :=
  (cdWithinAt_iff_target hd hx).trans (and_congr (continuousWithinAt_univ ..) Iff.rfl)

lemma cdAt_iff (he : IsChart M k e) (hd : IsChart N k d)
    (hx : x ∈ e.source) (hy : f x ∈ d.source) :
    CdAt M N k f x ↔ ContinuousAt f x ∧
      ContDiffAt ℝ k (d ∘ f ∘ e.symm) (e x) :=
  (cdWithinAt_iff he hd hx hy).trans
    (and_congr (continuousWithinAt_univ ..) contDiffWithinAt_univ)

lemma CdAt.contDiffAt (h : CdAt M N k f x) {a b} (ha : x ∈ (M.chart a).source)
    (hb : f x ∈ (N.chart b).source) :
    ContDiffAt ℝ k (N.chart b ∘ f ∘ (M.chart a).symm) (M.chart a x) :=
  contDiffWithinAt_univ.mp (h.2 a b ha hb)

lemma CdWithinAt.eventually (h : CdWithinAt M N k f s x)
    (hM : Reg M k) (hN : Reg N k) (hk : k ≠ ∞) :
    ∀ᶠ y in 𝓝[s] x, CdWithinAt M N k f s y := by
  let e := M.chart x
  let d := N.chart (f x)
  have hx : x ∈ e.source := M.mem x
  have hy : f x ∈ d.source := N.mem _
  have ha := (h.2 x (f x) hx hy).eventually hk
  have hs : f ⁻¹' d.source ∈ 𝓝[s] x := h.1 (d.open_source.mem_nhds hy)
  have he : e.source ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)
  have ht : Tendsto e (𝓝[s] x) (𝓝[insert (e x) (e.symm ⁻¹' s)] (e x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (e.continuousAt hx).continuousWithinAt
      (mem_of_superset (inter_mem self_mem_nhdsWithin he) (fun y hy => Or.inr (by
        rw [mem_preimage, e.left_inv hy.2]; exact hy.1)))
  filter_upwards [he, hs, eventually_mem_nhdsWithin_iff.mpr hs, ht.eventually ha]
    with y hye hyd hyn hd
  exact cdWithinAt_of_target (hN.isChart _) hyd hyn
    ((cdWithinAt_iff_source (hM.isChart _) hye).mpr (cdWithinAt_flat_iff.mpr hd))

lemma CdAt.eventually (h : CdAt M N k f x)
    (hM : Reg M k) (hN : Reg N k) (hk : k ≠ ∞) :
    ∀ᶠ y in 𝓝 x, CdAt M N k f y := by
  simpa only [nhdsWithin_univ, cdWithinAt_univ] using CdWithinAt.eventually h hM hN hk

lemma cdWithinAt_infty : CdWithinAt M N ∞ f s x ↔ ∀ k : ℕ, CdWithinAt M N k f s x :=
  ⟨fun h k => ⟨h.1, fun a b ha hb => contDiffWithinAt_infty.mp (h.2 a b ha hb) k⟩,
    fun h => ⟨(h 0).1, fun a b ha hb => contDiffWithinAt_infty.mpr (fun k => (h k).2 a b ha hb)⟩⟩

lemma cdAt_infty : CdAt M N ∞ f x ↔ ∀ k : ℕ, CdAt M N k f x :=
  cdWithinAt_infty

lemma cdOn_infty : CdOn M N ∞ f s ↔ ∀ k : ℕ, CdOn M N k f s :=
  ⟨fun h k x hx => cdWithinAt_infty.mp (h x hx) k,
    fun h x hx => cdWithinAt_infty.mpr (fun k => h k x hx)⟩

lemma cd_infty : Cd M N ∞ f ↔ ∀ k : ℕ, Cd M N k f :=
  ⟨fun h k x => cdAt_infty.mp (h x) k, fun h x => cdAt_infty.mpr (fun k => h k x)⟩

lemma cdOn_zero : CdOn M N 0 f s ↔ ContinuousOn f s := by
  refine ⟨CdOn.continuousOn, fun h x hx => ⟨h x hx, fun a b ha hb => ?_⟩⟩
  let e := M.chart a
  let d := N.chart b
  let S := e.target ∩ e.symm ⁻¹' (s ∩ f ⁻¹' d.source)
  have hS : ContinuousOn (d ∘ f ∘ e.symm) S :=
    d.continuousOn.comp (h.comp (e.continuousOn_symm.mono inter_subset_left)
      (fun _ hz => hz.2.1)) (fun _ hz => hz.2.2)
  apply ((contDiffOn_zero.mpr hS) _ ?_).mono_of_mem_nhdsWithin
  · exact inter_mem
      (mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds (e.map_source ha)))
      (e.tendsto_symm_nhdsWithin _ ha
        (inter_mem self_mem_nhdsWithin ((h x hx) (d.open_source.mem_nhds hb))))
  · refine ⟨e.map_source ha, ?_⟩
    change e.symm (e x) ∈ s ∩ f ⁻¹' d.source
    rw [e.left_inv ha]
    exact ⟨hx, hb⟩

lemma cd_zero : Cd M N 0 f ↔ Continuous f :=
  cdOn_univ.symm.trans (cdOn_zero.trans continuousOn_univ)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
