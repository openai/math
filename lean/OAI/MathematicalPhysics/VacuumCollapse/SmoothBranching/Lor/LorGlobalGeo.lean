module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath

/-!
# Causal geodesics and global causality

Tools for e.g. the causal reduction (`sec:causal`).

* `Regular.line_pos`, `.ray_pos`: non-stationary maximal causal geodesics
  give inextendible paths.
* `StronglyCausal.eventually_pos_notMem`: in a strongly causal region these
  geodesics eventually leave every compact.
* `Cauchy.exists_pos_mem`: such a geodesic meets a Cauchy set.
* `Cauchy.pastComplete`: past completeness of causal geodesics can be
  tested starting at the Cauchy set, even in an extension in which the
  original region is a past set.

Use with `[PathTheory] [LimitAPI] [GeoAPI]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

public section

open Set Filter
open scoped Topology

variable {M : Mfd 4} {g : Lor M} {U W K S : Set M} {p : Tangent M} {s t : ℝ}
variable [GeoAPI]

/-! ## Nontriviality of geodesic segments -/

lemma Regular.exists_pos_ne (hg : g.Regular 2 U) (hv : p.vec ≠ 0)
    (hs : g.Lives U p s) (ht : g.Lives U p t) (hst : s < t) :
    ∃ r, s < r ∧ r < t ∧ g.Lives U p r ∧ g.pos U p s ≠ g.pos U p r := by
  obtain ⟨I, hI, hi⟩ := hs.locally_injOn_pos hg hv
  have hm : I ∩ Ioo s t ∈ 𝓝[>] s := inter_mem (mem_nhdsWithin_of_mem_nhds hI)
    (Ioo_mem_nhdsGT hst)
  obtain ⟨r, hr, hsr, hrt⟩ := Filter.nonempty_of_mem hm
  exact ⟨r, hsr, hrt, (g.life_ordConnected U p).out hs ht ⟨hsr.le, hrt.le⟩,
    fun he => hsr.ne (hi (mem_of_mem_nhds hI) hr he)⟩

variable [PathTheory]

lemma StronglyCausal.causal_pos_iff (h : g.StronglyCausal U) (hg : g.Regular 2 U)
    (hc : g.IsCausal p) (hv : p.vec ≠ 0) (hs : g.Lives U p s) (ht : g.Lives U p t) :
    g.Causal U (g.pos U p s) (g.pos U p t) ↔ s ≤ t := by
  refine ⟨fun hst => ?_, hg.causal_pos hc hs ht⟩
  by_contra! hts
  obtain ⟨r, htr, hrs, hr, hne⟩ := hg.exists_pos_ne hv ht hs hts
  exact hne (h.antisymm (hg.causal_pos hc ht hr htr.le)
    ((hg.causal_pos hc hr hs hrs.le).trans hst))

lemma StronglyCausal.injOn_pos (h : g.StronglyCausal U) (hg : g.Regular 2 U)
    (hc : g.IsCausal p) (hv : p.vec ≠ 0) :
    InjOn (g.pos U p) (g.life U p) := by
  intro s hs t ht he
  apply le_antisymm
  · rw [← h.causal_pos_iff hg hc hv hs ht, he]
    exact .refl (mapsTo_pos ht)
  · rw [← h.causal_pos_iff hg hc hv ht hs, he]
    exact .refl (mapsTo_pos ht)

/-- Along a nonstationary causal geodesic, any time in the past of an acausal
set is ≤ any time in its future. -/
lemma Acausal.time_le (h : g.Acausal U S) (hg : g.Regular 2 U)
    (hc : g.IsCausal p) (hv : p.vec ≠ 0) (hs : g.Lives U p s) (ht : g.Lives U p t)
    (hs' : g.pos U p s ∈ g.past U S) (ht' : g.pos U p t ∈ g.future U S) : s ≤ t := by
  obtain ⟨y, hy, hsy⟩ := hs'
  obtain ⟨x, hx, hxt⟩ := ht'
  by_contra! hts
  obtain ⟨r, htr, hrs, hr, hne⟩ := hg.exists_pos_ne hv ht hs hts
  have a := hg.causal_pos hc ht hr htr.le
  have b := (hg.causal_pos hc hr hs hrs.le).trans hsy
  exact hne ((h hx hy hxt (a.trans b)).symm.trans (h hx hy (hxt.trans a) b))

/-! ## Past sets -/

lemma PastSet.lives (h : g.PastSet W U) (hg : g.Regular 2 W) (hp : p.base ∈ U)
    (hc : g.IsCausal p) (ht : g.Lives W p t) (ht' : g.pos W p t ∈ U) :
    g.Lives U p t := by
  refine ht.restrict hg fun r hr => ?_
  have hr' := ht.of_mem hr
  rcases mem_uIcc.mp hr with ⟨_, hrt⟩ | ⟨_, hr0⟩
  · exact h (hg.causal_pos hc hr' ht hrt) ht'
  · exact h (hr'.causal_past hg hc hr0) hp

lemma PastSet.life_past (h : g.PastSet W U) (hg : g.Regular 2 W) (hp : p.base ∈ U)
    (hc : g.IsCausal p) (ht : g.Lives W p t) (ht0 : t ≤ 0) :
    g.Lives U p t :=
  h.lives hg hp hc ht (h (ht.causal_past hg hc ht0) hp)

lemma PastSet.pastComplete (h : g.PastSet W U) (hg : g.Regular 2 W)
    (hs : U ⊆ W) (hW : g.PastComplete W) : g.PastComplete U :=
  fun _ hp hc _ ht => h.life_past hg hp hc (hW _ (hs hp) hc ht) ht

/-! ## Escape -/

variable [LimitAPI]

lemma StronglyCausal.eventually_pos_notMem (h : g.StronglyCausal U) (hg : g.Regular 2 U)
    (hp : p.base ∈ U) (hc : g.IsCausal p) (hv : p.vec ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ t in upperEnd (g.life U p), g.pos U p t ∉ K := by
  by_contra! hf
  obtain ⟨_, hx, ht⟩ := h.tendsto_upper (hg.causalOn_pos hc) (g.life_ordConnected ..)
    mapsTo_pos hK hKU hf
  exact hg.no_endpoint hp hv (.inl rfl) (hKU hx) ht

lemma StronglyCausal.eventually_pos_notMem_lower (h : g.StronglyCausal U) (hg : g.Regular 2 U)
    (hp : p.base ∈ U) (hc : g.IsCausal p) (hv : p.vec ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ t in lowerEnd (g.life U p), g.pos U p t ∉ K := by
  by_contra! hf
  obtain ⟨_, hx, ht⟩ := h.tendsto_lower (hg.causalOn_pos hc) (g.life_ordConnected ..)
    mapsTo_pos hK hKU hf
  exact hg.no_endpoint hp hv (.inr rfl) (hKU hx) ht

lemma StronglyCausal.exists_pos_notMem (h : g.StronglyCausal U) (hg : g.Regular 2 U)
    (hp : p.base ∈ U) (hc : g.IsCausal p) (hv : p.vec ≠ 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ t > 0, g.Lives U p t ∧ g.pos U p t ∉ K := by
  have h0 := hg.lives_zero hp
  have hh : g.life U p ∩ Ioi 0 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((hg.isOpen_life p).mem_nhds h0))
      self_mem_nhdsWithin
  obtain ⟨s, hs, hs0⟩ := Filter.nonempty_of_mem hh
  have := upperEnd_neBot (s := g.life U p) ⟨_, h0⟩
  obtain ⟨t, hst, ht⟩ := ((upperEnd_ge hs).and ((upperEnd_mem _).and
    (h.eventually_pos_notMem hg hp hc hv hK hKU))).exists
  exact ⟨t, lt_of_lt_of_le hs0 hst, ht⟩

/-- Compact-set continuation also covers the stationary case. -/
lemma StronglyCausal.lives_of_compact (h : g.StronglyCausal U) (hg : g.Regular 2 U)
    (hp : p.base ∈ U) (hc : g.IsCausal p) (hK : IsCompact K) (hKU : K ⊆ U)
    (ht0 : 0 ≤ t) (hh : ∀ s > 0, s < t → g.Lives U p s → g.pos U p s ∈ K) :
    g.Lives U p t := by
  by_cases hv : p.vec = 0
  · rw [show p = ⟨p.base, 0⟩ from Tangent.ext rfl hv]
    exact lives_zero_vec g hp t
  obtain ⟨s, hs0, hs, hs'⟩ := h.exists_pos_notMem hg hp hc hv hK hKU
  have hts : t ≤ s := not_lt.mp fun hlt => hs' (hh s hs0 hlt hs)
  exact hs.of_mem (mem_uIcc.mpr (.inl ⟨ht0, hts⟩))

/-! ## Inextendibility -/

lemma Regular.line_pos (hg : g.Regular 2 U) (hp : p.base ∈ U)
    (hc : g.IsCausal p) (hv : p.vec ≠ 0) :
    ∃ f, g.Line U (g.pos U p ∘ f) ∧ f 0 = 0 ∧ range f = g.life U p ∧
      Continuous f ∧ StrictMono f :=
  (hg.causalOn_pos hc).reparam_line (g.life_ordConnected U p) mapsTo_pos (hg.lives_zero hp)
    (fun _ => hg.no_endpoint hp hv (.inl rfl)) (fun _ => hg.no_endpoint hp hv (.inr rfl))

lemma Regular.ray_pos (hg : g.Regular 2 U) (hp : p.base ∈ U)
    (hc : g.IsCausal p) (hv : p.vec ≠ 0) :
    ∃ f, g.Ray U (g.pos U p ∘ f) ∧ f 0 = 0 ∧ f '' Ici 0 = g.life U p ∩ Ici 0 ∧
      ContinuousOn f (Ici 0) ∧ StrictMonoOn f (Ici 0) ∧
      map f atTop = upperEnd (g.life U p) := by
  have h0 : 0 ∈ g.life U p := hg.lives_zero hp
  obtain ⟨f, hf, hf0, he, hf', hm⟩ := (hg.causalOn_pos hc).reparam_ray (g.life_ordConnected U p)
    mapsTo_pos h0 (fun _ => hg.no_endpoint hp hv (.inl rfl))
  refine ⟨f, hf, hf0, he, hf', hm, ?_⟩
  rw [← upperEnd_Ici (0 : ℝ), ← upperEnd_image hm.monotoneOn, he, upperEnd_inter_Ici h0]

/-! ## Cauchy -/

lemma Cauchy.exists_pos_mem (h : g.Cauchy U S) (hg : g.Regular 2 U)
    (hp : p.base ∈ U) (hc : g.IsCausal p) (hv : p.vec ≠ 0) :
    ∃ t, g.Lives U p t ∧ g.pos U p t ∈ S := by
  obtain ⟨f, hf, _, he, _⟩ := hg.line_pos hp hc hv
  obtain ⟨t, ht⟩ := h.meets hf
  exact ⟨f t, he.subset (mem_range_self t), ht⟩

lemma Cauchy.exists_pos_mem_of_future (h : g.Cauchy U S) (hg : g.Regular 2 U)
    (hp : p.base ∈ g.future U S) (hc : g.IsCausal p) (hv : p.vec ≠ 0) :
    ∃ t ≤ 0, g.Lives U p t ∧ g.pos U p t ∈ S := by
  obtain ⟨t, ht, ht'⟩ := h.exists_pos_mem hg (future_subset hp) hc hv
  refine ⟨t, ?_, ht, ht'⟩
  exact h.acausal.time_le hg hc hv ht ht.zero (subset_past h.subset ht') (by rwa [pos_zero])

lemma Cauchy.exists_pos_mem_of_past (h : g.Cauchy U S) (hg : g.Regular 2 U)
    (hp : p.base ∈ g.past U S) (hc : g.IsCausal p) (hv : p.vec ≠ 0) :
    ∃ t ≥ 0, g.Lives U p t ∧ g.pos U p t ∈ S := by
  obtain ⟨t, ht, ht'⟩ := h.exists_pos_mem hg (past_subset hp) hc hv
  refine ⟨t, ?_, ht, ht'⟩
  exact h.acausal.time_le hg hc hv ht.zero ht (by rwa [pos_zero]) (subset_future h.subset ht')

/-- Past completeness can be tested from the Cauchy set. -/
lemma Cauchy.pastComplete_self (h : g.Cauchy U S) (hg : g.Regular 2 U)
    (hh : ∀ q : Tangent M, q.base ∈ S → g.IsCausal q → Iic 0 ⊆ g.life U q) :
    g.PastComplete U := by
  intro p hp hc t ht
  change t ≤ 0 at ht
  by_cases hv : p.vec = 0
  · rw [show p = ⟨p.base, 0⟩ from Tangent.ext rfl hv]
    exact lives_zero_vec g hp t
  obtain ⟨s, hs, hs'⟩ := h.exists_pos_mem hg hp hc hv
  rcases le_total s t with hst | hts
  · exact hs.of_mem (mem_uIcc.mpr (.inr ⟨hst, ht⟩))
  · have h' := hh _ hs' (hs.isCausal hg hc) (show t - s ∈ Iic 0 from sub_nonpos.mpr hts)
    simpa only [add_sub_cancel, mem_life] using hs.add hg h'

/-- Past completeness can be tested from the Cauchy set in an extension
in which the original region is a past set. -/
lemma Cauchy.pastComplete (h : g.Cauchy U S) (hg : g.Regular 2 W)
    (ho : IsOpen U) (hs : U ⊆ W) (hp : g.PastSet W U)
    (hh : ∀ q : Tangent M, q.base ∈ S → g.IsCausal q → Iic 0 ⊆ g.life W q) :
    g.PastComplete U :=
  h.pastComplete_self (hg.mono ho hs) fun q hq hc _ ht =>
    hp.life_past hg (h.subset hq) hc (hh q hq hc ht) ht

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
