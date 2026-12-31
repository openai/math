module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-!
# Cauchy and global hyperbolicity

Global causal toolkit; in particular, justifies background facts used e.g.
in the proof of `thm:causal-reduction` in `sec:causal` (closedness of causality
under GH, compact shadows on the initial hypersurface, etc.).

Main result: `Cauchy.gh`. It needs only `GoodOn` in an open region.
Trichotomy (`Cauchy.trichotomy`) partitions spacetime, and lets us
work in either the past or the future of the Cauchy set as a relatively
closed region with no rays in one direction. This already gives compact
shadows, via the limit curve theorem (`GoodOn.ray_or_limit`). A second
application reveals strong causality of all compact subregions. We combine
these two results to obtain GH.

We work also on arbitrary subsets for parts of the theory, e.g., with
conformal boundary included; see `StronglyCausal.gh_of_precompact`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped Topology

variable {M : Mfd 4} {g : Lor M} {U W S T K L : Set M} {x y z : M}

/-! ## Basic set algebra -/

lemma future_subset : g.future U S ⊆ U := by
  rintro x ⟨y, _, h⟩
  exact h.right_mem

lemma past_subset : g.past U S ⊆ U := by
  rintro x ⟨y, _, h⟩
  exact h.left_mem

lemma chronFuture_subset : g.chronFuture U S ⊆ U := by
  rintro x ⟨y, _, h⟩
  exact h.right_mem

lemma chronPast_subset : g.chronPast U S ⊆ U := by
  rintro x ⟨y, _, h⟩
  exact h.left_mem

lemma subset_future (h : S ⊆ U) : S ⊆ g.future U S :=
  fun _ hx => ⟨_, hx, .refl (h hx)⟩

lemma subset_past (h : S ⊆ U) : S ⊆ g.past U S :=
  fun _ hx => ⟨_, hx, .refl (h hx)⟩

lemma future_mono (h : S ⊆ T) : g.future U S ⊆ g.future U T := by
  rintro x ⟨y, hy, h'⟩
  exact ⟨_, h hy, h'⟩

lemma past_mono (h : S ⊆ T) : g.past U S ⊆ g.past U T := by
  rintro x ⟨y, hy, h'⟩
  exact ⟨_, h hy, h'⟩

lemma mem_future_singleton : y ∈ g.future U {x} ↔ g.Causal U x y := by simp [future]

lemma mem_past_singleton : x ∈ g.past U {y} ↔ g.Causal U x y := by simp [past]

lemma Causal.mem_future (h : g.Causal U x y) (hx : x ∈ g.future U S) : y ∈ g.future U S := by
  obtain ⟨z, hz, h'⟩ := hx
  exact ⟨z, hz, h'.trans h⟩

lemma Causal.mem_past (h : g.Causal U x y) (hy : y ∈ g.past U S) : x ∈ g.past U S := by
  obtain ⟨z, hz, h'⟩ := hy
  exact ⟨z, hz, h.trans h'⟩

lemma pastSet_past : g.PastSet U (g.past U S) := fun _ _ h => h.mem_past

lemma PastSet.mono (h : g.PastSet U S) (hw : W ⊆ U) : g.PastSet W S :=
  fun _ _ hxy => h (hxy.mono hw)

lemma Acausal.eq (h : g.Acausal U S) (hx : x ∈ S) (hy : y ∈ S) (hxy : g.Causal U x y) : x = y :=
  h hx hy hxy (.refl hxy.right_mem)

lemma Acausal.mem_of_future_of_past (h : g.Acausal U S)
    (hf : x ∈ g.future U S) (hp : x ∈ g.past U S) : x ∈ S := by
  obtain ⟨y, hy, hyx⟩ := hf
  obtain ⟨z, hz, hxz⟩ := hp
  exact h hy hz hyx hxz ▸ hy

lemma Acausal.mono (h : g.Acausal U S) (hw : W ⊆ U) : g.Acausal W S :=
  fun _ hx _ hy _ hxz hzy => h hx hy (hxz.mono hw) (hzy.mono hw)

/-! ## Relative closedness of the causal relation under GH -/

private lemma closure_inter_subset (hs : S ⊆ U)
    (h : ∀ K, IsCompact K → K ⊆ U → IsCompact (S ∩ K)) :
    U ∩ closure S ⊆ S := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp hx'
  have h' := h _ ht.isCompact_insert_range (insert_subset_iff.mpr ⟨hx,
    range_subset_iff.mpr fun i => hs (ha i)⟩)
  exact (h'.isClosed.mem_of_tendsto ht (.of_forall fun i =>
    ⟨ha i, mem_insert_of_mem _ (mem_range_self i)⟩)).1

lemma GH.isCompact_future_inter (h : g.GH U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hL : IsCompact L) (hLU : L ⊆ U) :
    IsCompact (g.future U K ∩ L) := by
  simpa only [inter_assoc, inter_eq_right.mpr (subset_past (g := g) hLU)] using
    (h.diamond hK hKU hL hLU).inter_right hL.isClosed

lemma GH.isCompact_past_inter (h : g.GH U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hL : IsCompact L) (hLU : L ⊆ U) :
    IsCompact (g.past U K ∩ L) := by
  have h' : IsCompact (g.past U K ∩ g.future U L) :=
    inter_comm _ _ ▸ h.diamond hL hLU hK hKU
  simpa only [inter_assoc, inter_eq_right.mpr (subset_future (g := g) hLU)] using
    h'.inter_right hL.isClosed

lemma GH.relClosed_future (h : g.GH U) (hK : IsCompact K) (hKU : K ⊆ U) :
    U ∩ closure (g.future U K) ⊆ g.future U K :=
  closure_inter_subset future_subset fun _ => h.isCompact_future_inter hK hKU

lemma GH.relClosed_past (h : g.GH U) (hK : IsCompact K) (hKU : K ⊆ U) :
    U ∩ closure (g.past U K) ⊆ g.past U K :=
  closure_inter_subset past_subset fun _ => h.isCompact_past_inter hK hKU

/-- Closedness of `J⁺` (really uses only diamond compactness). If `x` is outside
the past of `y`, we could otherwise find pairs `a n ≤ b n` tending to `(x, y)`
with the entire compact `K = {x} ∪ range a` outside the past of `y`. But then
`y` would belong to the future of `K`. -/
lemma GH.eventually_not_causal (h : g.GH U)
    (hx : x ∈ U) (hy : y ∈ U) (hn : ¬ g.Causal U x y) :
    ∀ᶠ p in 𝓝 (x, y), ¬ g.Causal U p.1 p.2 := by
  by_contra hf
  have ho : ∀ᶠ p in 𝓝 (x, y), p.1 ∉ g.past U {y} := by
    apply continuousAt_fst.eventually (p := (· ∉ g.past U {y}))
    refine not_frequently.mp fun he => hn (mem_past_singleton.mp ?_)
    exact h.relClosed_past isCompact_singleton (singleton_subset_iff.mpr hy)
      ⟨hx, mem_closure_iff_frequently.mpr he⟩
  have hc : (x, y) ∈ closure {p | g.Causal U p.1 p.2 ∧ p.1 ∉ g.past U {y}} :=
    mem_closure_iff_frequently.mpr (Frequently.and_eventually hf ho)
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hc
  let K := insert x (range fun n => (p n).1)
  have hsub : K ⊆ U :=
    insert_subset_iff.mpr ⟨hx, range_subset_iff.mpr fun n => (hp n).1.left_mem⟩
  have h' : y ∈ g.future U K := by
    refine h.relClosed_future ht.fst_nhds.isCompact_insert_range hsub
      ⟨hy, mem_closure_of_tendsto ht.snd_nhds ?_⟩
    exact .of_forall fun n => ⟨_, mem_insert_of_mem _ (mem_range_self n), (hp n).1⟩
  obtain ⟨a, ha, hay⟩ := h'
  rcases ha with rfl | ⟨n, rfl⟩
  · exact hn hay
  · exact (hp n).2 (mem_past_singleton.mpr hay)

lemma GH.causal_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {a b : ι → M}
    (h : g.GH U) (hx : x ∈ U) (hy : y ∈ U) (ha : Tendsto a l (𝓝 x))
    (hb : Tendsto b l (𝓝 y)) (hc : ∀ᶠ i in l, g.Causal U (a i) (b i)) :
    g.Causal U x y := by
  by_contra hn
  exact hc.frequently ((ha.prodMk_nhds hb).eventually (h.eventually_not_causal hx hy hn))

private lemma mapsTo_of_intermediate {p : ℝ → M} (hp : g.CausalOn p (Icc 0 1))
    (m : MapsTo p (Icc 0 1) U)
    (h : ∀ ⦃z⦄, g.Causal U (p 0) z → g.Causal U z (p 1) → z ∈ S) :
    MapsTo p (Icc 0 1) S := by
  intro t ht
  have l := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have r := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
  exact h ((hp.mono l).causal ht.1 (m.mono_left l)) ((hp.mono r).causal ht.2 (m.mono_left r))

lemma Causal.restrict (hc : g.Causal U x y)
    (h : ∀ ⦃z⦄, g.Causal U x z → g.Causal U z y → z ∈ S) :
    g.Causal S x y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hc
  exact ⟨p, hp, mapsTo_of_intermediate hp m h, rfl, rfl⟩

lemma PastSet.causal (h : g.PastSet U S) (hc : g.Causal U x y) (hy : y ∈ S) :
    g.Causal S x y :=
  hc.restrict fun _ _ hzy => h hzy hy

lemma PastSet.future_inter (h : g.PastSet U S) (hs : S ⊆ U) :
    g.future U K ∩ S = g.future S (K ∩ S) := by
  ext
  constructor
  · rintro ⟨⟨a, ha, hc⟩, hx⟩
    exact ⟨a, ⟨ha, h hc hx⟩, h.causal hc hx⟩
  · rintro ⟨a, ha, hc⟩
    exact ⟨⟨a, ha.1, hc.mono hs⟩, hc.right_mem⟩

/-! ## Transfer from GH subregions -/

private lemma restrict_pair (h : g.future U K ∩ g.past U L ⊆ S)
    (hx : x ∈ K) (hy : y ∈ L) (hxz : g.Causal U x z) (hzy : g.Causal U z y) :
    g.Causal S x z ∧ g.Causal S z y :=
  ⟨hxz.restrict fun _ a b => h ⟨⟨_, hx, a⟩, _, hy, b.trans hzy⟩,
   hzy.restrict fun _ a b => h ⟨⟨_, hx, hxz.trans a⟩, _, hy, b⟩⟩

lemma diamond_restrict_eq (h : g.future U K ∩ g.past U L ⊆ S) (hS : S ⊆ U) :
    g.future U K ∩ g.past U L = g.future S K ∩ g.past S L := by
  ext
  constructor
  · rintro ⟨⟨a, ha, hax⟩, b, hb, hxb⟩
    obtain ⟨h₁, h₂⟩ := restrict_pair h ha hb hax hxb
    exact ⟨⟨_, ha, h₁⟩, _, hb, h₂⟩
  · rintro ⟨⟨a, ha, hax⟩, b, hb, hxb⟩
    exact ⟨⟨_, ha, hax.mono hS⟩, _, hb, hxb.mono hS⟩

/-- To test GH it suffices to include, for each compact `K`, the diamond
of `K` in a GH subregion (which may depend on `K`). -/
lemma gh_of_subregions
    (h : ∀ K, IsCompact K → K ⊆ U → ∃ S ⊆ U, g.GH S ∧ g.future U K ∩ g.past U K ⊆ S) :
    g.GH U := by
  have H (K L) (hK : IsCompact K) (hKU : K ⊆ U) (hL : IsCompact L) (hLU : L ⊆ U) :
      ∃ S ⊆ U, g.GH S ∧ g.future U K ∩ g.past U L ⊆ S ∧ K ⊆ S ∧ L ⊆ S := by
    have sub := union_subset hKU hLU
    obtain ⟨S, hs, hg, hd⟩ := h _ (hK.union hL) sub
    have hb := (subset_inter (subset_future sub) (subset_past sub)).trans hd
    exact ⟨S, hs, hg, (inter_subset_inter (future_mono subset_union_left)
      (past_mono subset_union_right)).trans hd,
      subset_union_left.trans hb, subset_union_right.trans hb⟩
  refine ⟨?_, fun K L hK hKU hL hLU => ?_⟩
  · -- Otherwise paths with endpoints tending to x detour through the complement of V;
    -- a sequence of any such paths fits into one GH subregion.
    intro x hx V hv
    let B := {p : M × M | p.1 ∈ U ∧ p.2 ∈ U ∧
      ∃ z ∉ V, g.Causal U p.1 z ∧ g.Causal U z p.2}
    suffices hB : (x, x) ∉ closure B by
      have hb : Bᶜ ∈ 𝓝 (x, x) := not_frequently.mp (mt mem_closure_iff_frequently.mpr hB)
      rw [nhds_prod_eq, mem_prod_same_iff] at hb
      obtain ⟨W, hw, hW⟩ := hb
      refine ⟨W, hw, fun a ha b hb z haz hzb => ?_⟩
      by_contra hn
      exact hW (a := (a, b)) ⟨ha, hb⟩ ⟨haz.left_mem, hzb.right_mem, z, hn, haz, hzb⟩
    intro hB
    obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hB
    obtain ⟨S, _, hg, hd, hK, _⟩ := H _ _
      ht.fst_nhds.isCompact_insert_range
      (insert_subset_iff.mpr ⟨hx, range_subset_iff.mpr fun i => (hp i).1⟩)
      ht.snd_nhds.isCompact_insert_range
      (insert_subset_iff.mpr ⟨hx, range_subset_iff.mpr fun i => (hp i).2.1⟩)
    obtain ⟨W, hw, hW⟩ := hg.strong (hK (mem_insert _ _)) _ hv
    obtain ⟨i, hi, hi'⟩ := (ht.eventually_mem (prod_mem_nhds_iff.mpr ⟨hw, hw⟩)).exists
    obtain ⟨_, _, z, hz, haz, hzb⟩ := hp i
    obtain ⟨ha, hb⟩ := restrict_pair hd (mem_insert_of_mem _ (mem_range_self i))
      (mem_insert_of_mem _ (mem_range_self i)) haz hzb
    exact hz (hW hi hi' ha hb)
  · obtain ⟨S, hs, hg, hd, hK', hL'⟩ := H _ _ hK hKU hL hLU
    rw [diamond_restrict_eq hd hs]
    exact hg.diamond hK hK' hL hL'

/-! ## Consequences of limit curves -/
section
variable [LimitAPI]

lemma StronglyCausal.gh_of_compact (hs : g.StronglyCausal U)
    (hg : g.GoodOn U) (hc : IsCompact U) : g.GH U := by
  refine ⟨hs, fun K L hK hKU hL _ => IsCompact.inter ?_ ?_⟩
  · exact hg.isCompact_future_of_no_ray hc.isClosed.isLocallyClosed hK hKU
      fun _ hp => (hs.not_ray hc hp).elim
  · convert ((hs.isCompact_causal hg hc).inter_left
      (hL.isClosed.preimage continuous_snd)).image continuous_fst using 1
    ext x
    exact ⟨fun ⟨y, h⟩ => ⟨(x, y), h, rfl⟩, by rintro ⟨p, h, rfl⟩; exact ⟨_, h⟩⟩

lemma StronglyCausal.gh_of_precompact (hs : g.StronglyCausal U) (hg : g.GoodOn U)
    (h : ∀ K, IsCompact K → K ⊆ U →
      ∃ C, IsCompact C ∧ C ⊆ U ∧ g.future U K ∩ g.past U K ⊆ C) :
    g.GH U := by
  refine gh_of_subregions fun K hK hKU => ?_
  obtain ⟨C, hc, hCU, hd⟩ := h K hK hKU
  exact ⟨C, hCU, (hs.mono hCU).gh_of_compact (hg.mono hCU) hc, hd⟩

lemma Cauchy.meets_larger {p : ℝ → M} {a : ℝ}
    (h : g.Cauchy U S) (ho : IsOpen U) (hs : U ⊆ W) (hp : g.Line W p) (ha : p a ∈ U) :
    ∃ t, p t ∈ S := by
  obtain ⟨f, hf, _⟩ := hp.restrict_line hs
    (fun _ hx => mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)) ha
  obtain ⟨t, ht⟩ := h.meets hf
  exact ⟨f t, ht⟩

lemma Cauchy.isConnected (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hc : IsConnected S) : IsConnected U := by
  obtain ⟨x, hx⟩ := hc.nonempty
  refine ⟨⟨x, h.subset hx⟩, isPreconnected_of_forall x ?_⟩
  intro y hy
  obtain ⟨p, hp, rfl⟩ := hg.exists_line ho hy
  obtain ⟨t, ht⟩ := h.meets hp
  exact ⟨S ∪ range p, union_subset h.subset (range_subset_iff.mpr hp.mem),
    .inl hx, .inr (mem_range_self 0), hc.isPreconnected.union _ ht (mem_range_self _)
      (isPreconnected_range hp.continuous)⟩

end

/-! ## Chronology and time reversal -/
variable [PathTheory]

lemma Chron.restrict (hc : g.Chron U x y) (hg : g.GoodOn U)
    (h : ∀ ⦃z⦄, g.Causal U x z → g.Causal U z y → z ∈ S) :
    g.Chron S x y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hc
  exact ⟨p, hp, mapsTo_of_intermediate (hp.causalOn fun _ ht => hg.good _ (m ht)) m h, rfl, rfl⟩

lemma PastSet.chron (h : g.PastSet U S) (hg : g.GoodOn U)
    (hc : g.Chron U x y) (hy : y ∈ S) : g.Chron S x y :=
  hc.restrict hg fun _ _ hzy => h hzy hy

lemma PastSet.pushUp (h : g.PastSet U S) (hs : S ⊆ U)
    (hg : g.GoodOn U) (hp : g.PushUp U) : g.PushUp S :=
  ⟨fun a b => h.chron hg (hp.left (a.mono hs) (b.mono hs)) b.right_mem,
   fun a b => h.chron hg (hp.right (a.mono hs) (b.mono hs)) b.right_mem⟩

lemma GoodOn.chronFuture_subset_future (hg : g.GoodOn U) :
    g.chronFuture U S ⊆ g.future U S := by
  rintro x ⟨y, hy, h⟩
  exact ⟨_, hy, h.causal hg⟩

lemma GoodOn.chronPast_subset_past (hg : g.GoodOn U) :
    g.chronPast U S ⊆ g.past U S := by
  rintro x ⟨y, hy, h⟩
  exact ⟨_, hy, h.causal hg⟩

lemma GoodOn.isOpen_chronFuture (hg : g.GoodOn U) (ho : IsOpen U) :
    IsOpen (g.chronFuture U S) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨y, hy, h⟩
  exact (h.eventually_right hg ho).mono fun _ he => ⟨_, hy, he⟩

lemma GoodOn.isOpen_chronPast (hg : g.GoodOn U) (ho : IsOpen U) :
    IsOpen (g.chronPast U S) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨y, hy, h⟩
  exact (h.eventually_left hg ho).mono fun _ he => ⟨_, hy, he⟩

lemma Acausal.not_chron (h : g.Acausal U S) (hg : g.GoodOn U)
    (hx : x ∈ S) (hy : y ∈ S) : ¬ g.Chron U x y := by
  intro hc
  obtain ⟨_, hne, a, b⟩ := hc.exists_right_ne hg
  exact hne (h hx hy (a.causal hg) (b.causal hg)).symm

lemma Acausal.not_mem_chronFuture (h : g.Acausal U S) (hg : g.GoodOn U)
    (hp : x ∈ g.past U S) : x ∉ g.chronFuture U S := by
  intro hf
  have hx := h.mem_of_future_of_past (hg.chronFuture_subset_future hf) hp
  obtain ⟨_, hy, hc⟩ := hf
  exact h.not_chron hg hy hx hc

lemma Acausal.not_mem_chronPast (h : g.Acausal U S) (hg : g.GoodOn U)
    (hf : x ∈ g.future U S) : x ∉ g.chronPast U S := by
  intro hp
  have hx := h.mem_of_future_of_past hf (hg.chronPast_subset_past hp)
  obtain ⟨_, hy, hc⟩ := hp
  exact h.not_chron hg hx hy hc

lemma reverse_Causal : g.reverse.Causal U x y ↔ g.Causal U y x :=
  ⟨Causal.of_reverse, Causal.reverse⟩

lemma reverse_Chron : g.reverse.Chron U x y ↔ g.Chron U y x :=
  ⟨Chron.of_reverse, Chron.reverse⟩

lemma reverse_future : g.reverse.future U S = g.past U S := by
  unfold future past
  simp only [reverse_Causal]

lemma reverse_past : g.reverse.past U S = g.future U S := by
  unfold past future
  simp only [reverse_Causal]

lemma reverse_chronFuture : g.reverse.chronFuture U S = g.chronPast U S := by
  unfold chronFuture chronPast
  simp only [reverse_Chron]

lemma reverse_chronPast : g.reverse.chronPast U S = g.chronFuture U S := by
  unfold chronPast chronFuture
  simp only [reverse_Chron]

lemma Acausal.reverse (h : g.Acausal U S) : g.reverse.Acausal U S := by
  intro _ hx _ hy _ a b
  rw [reverse_Causal] at a b
  exact (h.eq hy hx (b.trans a)).symm.trans (h hy hx b a)

variable [LimitAPI]

lemma Cauchy.reverse (h : g.Cauchy U S) : g.reverse.Cauchy U S := by
  refine ⟨h.subset, h.acausal.reverse, fun p hp => ?_⟩
  have hp' := hp.reverse
  rw [reverse_reverse] at hp'
  obtain ⟨t, ht⟩ := h.meets hp'
  exact ⟨-t, ht⟩

lemma GH.reverse (h : g.GH U) : g.reverse.GH U := by
  refine ⟨h.strong.reverse, fun K L a b c d => ?_⟩
  rw [reverse_future, reverse_past, inter_comm]
  exact h.diamond c d a b

/-! ## Partition induced by a Cauchy set -/

lemma Cauchy.trichotomy (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) (hx : x ∈ U) :
    x ∈ S ∨ x ∈ g.chronPast U S ∨ x ∈ g.chronFuture U S := by
  obtain ⟨p, hp, rfl, ht⟩ := hg.exists_timelike_line ho hx
  obtain ⟨t, hS⟩ := h.meets hp
  have hc {a b : ℝ} (hlt : a < b) : g.Chron U (p a) (p b) :=
    (ht.mono (subset_univ _)).chron hlt fun _ _ => hp.mem _
  rcases lt_trichotomy 0 t with hlt | rfl | hlt
  · exact .inr (.inl ⟨_, hS, hc hlt⟩)
  · exact .inl hS
  · exact .inr (.inr ⟨_, hS, hc hlt⟩)

lemma Cauchy.future_eq_diff (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) :
    g.future U S = U \ g.chronPast U S := by
  ext x
  constructor
  · exact fun hx => ⟨future_subset hx, h.acausal.not_mem_chronPast hg hx⟩
  · rintro ⟨hx, hn⟩
    rcases h.trichotomy hg ho hx with hs | hp | hf
    · exact subset_future h.subset hs
    · exact (hn hp).elim
    · exact hg.chronFuture_subset_future hf

lemma Cauchy.past_eq_diff (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) :
    g.past U S = U \ g.chronFuture U S := by
  simpa only [reverse_future, reverse_chronPast] using
    h.reverse.future_eq_diff (PathTheory.good_reverse hg) ho

lemma Cauchy.past_or_future (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hx : x ∈ U) : x ∈ g.past U S ∨ x ∈ g.future U S := by
  by_cases hp : x ∈ g.chronPast U S
  · exact .inl (hg.chronPast_subset_past hp)
  · right; rw [h.future_eq_diff hg ho]; exact ⟨hx, hp⟩

lemma Cauchy.future_eq_union (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) :
    g.future U S = S ∪ g.chronFuture U S := by
  refine Subset.antisymm ?_ (union_subset (subset_future h.subset)
    hg.chronFuture_subset_future)
  intro x hx
  rcases h.trichotomy hg ho (future_subset hx) with hs | hp | hf
  · exact .inl hs
  · exact (h.acausal.not_mem_chronPast hg hx hp).elim
  · exact .inr hf

lemma Cauchy.past_eq_union (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) :
    g.past U S = S ∪ g.chronPast U S := by
  simpa only [reverse_future, reverse_chronFuture] using
    h.reverse.future_eq_union (PathTheory.good_reverse hg) ho

lemma Cauchy.relClosed (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) :
    U ∩ closure S ⊆ S := by
  have hf : S ⊆ (g.chronPast U S)ᶜ := fun _ hx =>
    h.acausal.not_mem_chronPast hg (subset_future h.subset hx)
  have hp : S ⊆ (g.chronFuture U S)ᶜ := fun _ hx =>
    h.acausal.not_mem_chronFuture hg (subset_past h.subset hx)
  rintro x ⟨hx, hc⟩
  rcases h.trichotomy hg ho hx with hs | h' | h'
  · exact hs
  · exact (closure_minimal hf (hg.isOpen_chronPast ho).isClosed_compl hc h').elim
  · exact (closure_minimal hp (hg.isOpen_chronFuture ho).isClosed_compl hc h').elim

/-! ## Compactness of shadows -/

omit [PathTheory] [LimitAPI] in
lemma Acausal.eventually_chronFuture_line (h : g.Acausal U S)
    (edge : g.future U S ⊆ S ∪ g.chronFuture U S)
    {p : ℝ → M} (hp : g.Line U p) (hmeet : ∃ t, p t ∈ S) :
    ∀ᶠ t in atTop, p t ∈ g.chronFuture U S := by
  obtain ⟨a, ha⟩ := hmeet
  obtain ⟨b, hab, hne⟩ : ∃ b ≥ a, p b ≠ p a := by
    by_contra! hf
    exact hp.future _ (hp.mem _) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop a).mono fun t ht => (hf t ht).symm))
  filter_upwards [eventually_ge_atTop b] with t ht
  rcases edge ⟨_, ha, hp.causal (hab.trans ht)⟩ with hs | hf
  · exact (hne (h ha hs (hp.causal hab) (hp.causal ht)).symm).elim
  · exact hf

omit [PathTheory] in
private lemma eventually_chronFuture_ray (h : g.Acausal U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (edge : g.future U S ⊆ S ∪ g.chronFuture U S)
    {p : ℝ → M} (hp : g.Ray U p)
    (hmeet : ∀ q, g.Line U q → q 0 = p 0 → ∃ t, q t ∈ S) :
    ∀ᶠ t in atTop, p t ∈ g.chronFuture U S := by
  obtain ⟨q, hq, he⟩ := hp.extend hg ho
  have hm := hmeet q hq (he self_mem_Ici)
  filter_upwards [eventually_ge_atTop 0, h.eventually_chronFuture_line edge hq hm]
    with t ht hf using he ht ▸ hf

omit [LimitAPI] in
lemma Acausal.pastSet_diff (h : g.Acausal U S) (hg : g.GoodOn U)
    (edge : g.future U S ⊆ S ∪ g.chronFuture U S) :
    g.PastSet U (U \ g.chronFuture U S) := by
  intro a b hab hb
  refine ⟨hab.left_mem, fun ha => ?_⟩
  rcases edge (hab.mem_future (hg.chronFuture_subset_future ha)) with hs | hf
  · exact h.not_mem_chronFuture hg ⟨_, hs, hab⟩ ha
  · exact hb.2 hf

private lemma noRayDiff (h : g.Acausal U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (edge : g.future U S ⊆ S ∪ g.chronFuture U S)
    {p : ℝ → M} (hp : g.Ray (U \ g.chronFuture U S) p)
    (hmeet : ∀ q, g.Line U q → q 0 = p 0 → ∃ t, q t ∈ S) :
    False := by
  have hcl : closure (U \ g.chronFuture U S) ⊆ (g.chronFuture U S)ᶜ :=
    closure_minimal (fun _ hx => hx.2) (hg.isOpen_chronFuture ho).isClosed_compl
  have hp' : g.Ray U p :=
    hp.of_closed sdiff_subset (fun _ hx => ⟨hx.2, hcl hx.1⟩)
  obtain ⟨t, ht, hf⟩ := ((eventually_ge_atTop 0).and
    (eventually_chronFuture_ray h hg ho edge hp' hmeet)).exists
  exact (hp.mapsTo ht).2 hf

omit [LimitAPI] in
private lemma localDiff (hg : g.GoodOn U) (ho : IsOpen U) :
    IsLocallyClosed (U \ g.chronFuture U S) :=
  ⟨_, _, ho, (hg.isOpen_chronFuture ho).isClosed_compl, rfl⟩

/-- Compactness of a truncated future. The one-sided edge condition says
that every point in the causal future of `S` except for `S` itself is in
the chronological future of `S`. The truncation is by the complement
of that open set. -/
lemma Acausal.isCompact_futureDiff (h : g.Acausal U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (edge : g.future U S ⊆ S ∪ g.chronFuture U S)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hmeet : ∀ p, g.Line U p → p 0 ∈ K → ∃ t, p t ∈ S) :
    IsCompact (g.future U K \ g.chronFuture U S) := by
  let D := U \ g.chronFuture U S
  have aux {A : Set M} (ha : A ⊆ U) : A ∩ D = A \ g.chronFuture U S := by
    dsimp [D]
    rw [← inter_sdiff_assoc, inter_eq_left.mpr ha]
  have hc : IsCompact (K ∩ D) := aux hKU ▸ hK.diff (hg.isOpen_chronFuture ho)
  have hd : D ⊆ U := sdiff_subset
  rw [← aux future_subset, (h.pastSet_diff hg edge).future_inter hd]
  refine (hg.mono hd).isCompact_future_of_no_ray (localDiff hg ho) hc inter_subset_right ?_
  intro p hp hx
  exact noRayDiff h hg ho edge hp (fun _ hq he => hmeet _ hq (he.symm ▸ hx.1))

lemma Acausal.isCompact_pastDiff (h : g.Acausal U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (edge : g.past U S ⊆ S ∪ g.chronPast U S)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hmeet : ∀ p, g.Line U p → p 0 ∈ K → ∃ t, p t ∈ S) :
    IsCompact (g.past U K \ g.chronPast U S) := by
  rw [← reverse_future, ← reverse_chronFuture]
  refine h.reverse.isCompact_futureDiff (PathTheory.good_reverse hg) ho ?_ hK hKU ?_
  · rwa [reverse_future, reverse_chronFuture]
  · intro p hp hx
    have hp' := hp.reverse
    rw [reverse_reverse] at hp'
    obtain ⟨t, ht⟩ := hmeet _ hp' (by simpa only [neg_zero] using hx)
    exact ⟨-t, ht⟩

lemma Cauchy.isCompact_future_inter_past (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (g.future U K ∩ g.past U S) := by
  rw [h.past_eq_diff hg ho, ← inter_sdiff_assoc, inter_eq_left.mpr future_subset]
  exact h.acausal.isCompact_futureDiff hg ho (h.future_eq_union hg ho).subset hK hKU
    (fun _ hp _ => h.meets hp)

lemma Cauchy.isCompact_past_inter_future (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (g.past U K ∩ g.future U S) := by
  rw [h.future_eq_diff hg ho, ← inter_sdiff_assoc, inter_eq_left.mpr past_subset]
  exact h.acausal.isCompact_pastDiff hg ho (h.past_eq_union hg ho).subset hK hKU
    (fun _ hp _ => h.meets hp)

lemma Cauchy.isCompact_future_inter (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (g.future U K ∩ S) := by
  have he : g.past U S ∩ closure S = S := Subset.antisymm
    (fun _ hx => h.relClosed hg ho ⟨past_subset hx.1, hx.2⟩)
    (subset_inter (subset_past h.subset) subset_closure)
  simpa only [inter_assoc, he] using (h.isCompact_future_inter_past hg ho hK hKU).inter_right
    (isClosed_closure (s := S))

lemma Cauchy.isCompact_past_inter (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : IsCompact (g.past U K ∩ S) := by
  rw [← reverse_future]
  exact h.reverse.isCompact_future_inter (PathTheory.good_reverse hg) ho hK hKU

/-! ## Cauchy implies global hyperbolicity -/

-- Each of the two closed sides is already strongly causal,
-- by absence of inextendible rays in one direction.

private lemma strongPast (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) :
    g.StronglyCausal (g.past U S) := by
  rw [h.past_eq_diff hg ho]
  intro _ hx
  exact (hg.mono sdiff_subset).strongAt_of_no_ray (localDiff hg ho) hx fun _ hp _ =>
    noRayDiff h.acausal hg ho (h.future_eq_union hg ho).subset hp (fun _ hq _ => h.meets hq)

private lemma strongFuture (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) :
    g.StronglyCausal (g.future U S) := by
  simpa only [reverse_reverse, reverse_past] using
    (strongPast h.reverse (PathTheory.good_reverse hg) ho).reverse

-- Thus no compact admits an inextendible ray: such a ray
-- would eventually be imprisoned in the future side.

private lemma noCompactRay (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {p : ℝ → M} (hp : g.Ray K p) :
    False := by
  have hp' : g.Ray U p :=
    hp.of_closed hKU (fun _ hx => hK.isClosed.closure_subset hx.1)
  have he := eventually_chronFuture_ray h.acausal hg ho (h.future_eq_union hg ho).subset hp'
    (fun _ hq _ => h.meets hq)
  have hs := (strongFuture h hg ho).mono (inter_subset_right (s := K))
  have hc : IsCompact (K ∩ g.future U S) := by
    rw [h.future_eq_diff hg ho, ← inter_sdiff_assoc, inter_eq_left.mpr hKU]
    exact hK.diff (hg.isOpen_chronPast ho)
  obtain ⟨a, ha⟩ := eventually_atTop.mp (he.and (eventually_ge_atTop 0))
  have hp'' := hp.shift (ha a le_rfl).2
  refine hs.not_ray hc (hp''.mono inter_subset_left ?_)
  intro _ ht
  exact ⟨hp''.mapsTo ht, hg.chronFuture_subset_future (ha _ (le_add_of_nonneg_left ht)).1⟩

private lemma ghCompact (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) : g.GH K := by
  have hg' := hg.mono hKU
  refine StronglyCausal.gh_of_compact (fun _ hx => ?_) hg' hK
  exact hg'.strongAt_of_no_ray hK.isClosed.isLocallyClosed hx
    (fun _ hp _ => noCompactRay h hg ho hK hKU hp)

/-- A Cauchy set implies global hyperbolicity. -/
lemma Cauchy.gh (h : g.Cauchy U S) (hg : g.GoodOn U) (ho : IsOpen U) : g.GH U := by
  refine gh_of_subregions (fun K hK hKU => ?_)
  -- Take as subregion the union of the two compact shadows.
  have hc := (h.isCompact_future_inter_past hg ho hK hKU).union
    (h.isCompact_past_inter_future hg ho hK hKU)
  let C := (g.future U K ∩ g.past U S) ∪ (g.past U K ∩ g.future U S)
  have hCU : C ⊆ U := union_subset (inter_subset_left.trans future_subset)
    (inter_subset_left.trans past_subset)
  refine ⟨C, hCU, ghCompact h hg ho hc hCU, ?_⟩
  rintro x ⟨hf, hp⟩
  exact (h.past_or_future hg ho (future_subset hf)).imp (fun ha => ⟨hf, ha⟩)
    (fun hb => ⟨hp, hb⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
