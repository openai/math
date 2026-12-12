import OAI.Geometry.Skein.Collar.CompatiblePlacements

/-!
Smooth families of compatible placements act on fields by filling the gaps. The resulting spatial
operations vary piecewise smoothly.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
variable {P : OpenManifold n} {s : Set P.X} {U W : CollaredRegion}

def bandRadius (t : Band) : Half :=
  ⟨|t.1|,abs_nonneg _,abs_lt.mpr t.2⟩

def upperEnd (d : Half) : Band :=
  ⟨d.1, lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) d.2.1, d.2.2⟩

def lowerEnd (d : Half) : Band :=
  ⟨-d.1, neg_lt_neg d.2.2, (neg_nonpos.mpr d.2.1).trans_lt zero_lt_one⟩

lemma bandRadius_le {t d} : bandRadius t ≤ d ↔ t ∈ Icc (lowerEnd d) (upperEnd d) :=
  (abs_le (a := t.1) (b := d.1))

lemma toward_bandRadius (b t) : toward b t ≤ (bandRadius t).1 := by
  cases b
  · exact neg_le_abs _
  · exact le_abs_self _

lemma eventually_endFilter_cut {b} {p : Band → Prop}
    (h : ∀ᶠ t in endFilter b, p t) :
    ∀ᶠ d : Half in atTop, ∀ t, d.1 < toward b t → p t := by
  cases b
  · obtain ⟨u, hu⟩ := eventually_atBot.mp h
    exact (eventually_ge_atTop (bandRadius u)).mono fun d hd t l =>
      hu t ((show t ≤ lowerEnd d by change d.val < -t.val at l; change t.val ≤ -d.val; linarith).trans (bandRadius_le.mp hd).1)
  · obtain ⟨u, hu⟩ := eventually_atTop.mp h
    exact (eventually_ge_atTop (bandRadius u)).mono fun d hd t l =>
      hu t ((bandRadius_le.mp hd).2.trans l.le)

lemma compact_band (a b : Band) : IsCompact (Icc a b) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  suffices Subtype.val '' Icc a b = Icc a.1 b.1 by rw [this]; exact isCompact_Icc
  exact Subset.antisymm (image_subset_iff.mpr fun _ => id)
    fun t h => ⟨⟨t, a.2.1.trans_le h.1, h.2.trans_lt b.2.2⟩, h, rfl⟩

lemma frozen {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [T1Space β]
    {f : α → β} (hf : Continuous f) (h : (range f).Finite) (x : α) :
    ∀ᶠ y in 𝓝 x, f y = f x :=
  (hf.continuousAt.eventually ((h.sdiff (s := range f) (t := {f x})).isClosed.isOpen_compl.mem_nhds
    (by simp))).mono fun _ hy => by_contradiction fun hn => hy ⟨mem_range_self _,hn⟩

lemma CollaredRegion.near_core {x} (hx : x ∈ W.core) (d) :
    (W.slot '' freeInterior W.anchor d)ᶜ ∈ 𝓝 x :=
  (W.proper d).isOpen_compl.mem_nhds
    (fun ⟨_, _, e⟩ => hx ⟨_, e⟩)

lemma CollaredRegion.ct (W : CollaredRegion) : Continuous W.slot :=
  continuous_iff_continuousAt.mpr fun _ => (W.localDiffeo _).continuous

lemma Embedding.ct_d (g : Embedding U W) :
    Continuous (fun x => (g.profile x).mapBand) := by
  have : Continuous g.pair :=
    continuous_iff_continuousAt.mpr fun _ => (g.pair_localDiffeo _).continuous
  exact continuous_pi fun _ => this.snd.comp (continuous_id.prodMk continuous_const)

lemma Embedding.frozen (g : Embedding U W) (x) :
    ∀ᶠ y in 𝓝 x, g.profile y = g.profile x := by
  have h : (range (BandEmbedding.mapBand ∘ g.profile)).Finite := by
    rw [range_comp]; exact g.fin.image _
  exact (Collar.frozen g.ct_d h x).mono fun _ => BandEmbedding.ext

lemma Embedding.ct_f (g : Embedding U W) : Continuous g.base :=
  continuous_iff_continuousAt.mpr fun _ => (g.localDiffeo _).continuous

variable {g : P.X → Embedding U W}

lemma SmoothEmbedding.frozen (hg : SmoothEmbedding P s g) (x) :
    ∀ᶠ y in 𝓝 x, ∀ p ∈ s, (g p).profile y = (g p).profile x := by
  have h :
      (range ((fun d => BandEmbedding.mapBand ∘ d) ∘
            (fun x (p : s) => (g p).profile x))).Finite := by
    rw [range_comp]; exact hg.fin.image _
  exact (Collar.frozen (continuous_pi (fun _ => (g _).ct_d)) h x).mono
    fun _ e p hp => BandEmbedding.ext (congrFun e ⟨p, hp⟩)

lemma ev_finite {α β X : Type} {l : Filter α} {f : X → β} (h : (range f).Finite)
    {P : α → X → Prop} (he : ∀ x, ∀ᶠ d in l, P d x)
    (congr : ∀ d x y, f x = f y → P d x → P d y) :
    ∀ᶠ d in l, ∀ x, P d x := by
  have : Finite (range f) := h
  choose x hx using fun y : range f => y.prop
  exact (eventually_all.mpr (fun y => he (x y))).mono fun _ e z =>
    congr _ _ _ (hx ⟨_, mem_range_self z⟩) (e _)

lemma SmoothEmbedding.tail (hg : SmoothEmbedding P s g) :
    ∀ᶠ d : Half in atTop,
      ∀ b x, U.anchor x b → ∀ t, d.1 < toward b t →
      ∀ p ∈ s, ∀ q ∈ s, ((g p).profile x).mapBand t = ((g q).profile x).mapBand t := by
  refine eventually_all.mpr fun b => ?_
  let f (x : {x // U.anchor x b}) (p : s) := (g p).profile x
  have h : (range f).Finite :=
    hg.fin.subset (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
  have e := ev_finite h (fun x => eventually_endFilter_cut (hg.germ _ _ x.2))
    (by
      intro d x y he hx t ht p hp q hq
      exact ((congrArg (fun d => d.mapBand t) (congrFun he ⟨_, hp⟩)).symm.trans
        (hx t ht p hp q hq)).trans
        (congrArg (fun d => d.mapBand t) (congrFun he ⟨_, hq⟩)))
  exact e.mono fun _ e x hx => e ⟨x, hx⟩

lemma outside_mid {y t d} (h : W.slot (y, t) ∉ W.slot '' freeInterior W.anchor d) :
    ∃ b, W.anchor y b ∧ d.1 < toward b t := by
  by_contra! hn
  exact h (mem_image_of_mem _ hn)

lemma SmoothEmbedding.core (hg : SmoothEmbedding P s g) {x} (hx : x ∈ U.core) :
    ∀ᶠ y in 𝓝 x, ∀ p ∈ s, ∀ q ∈ s, (g p).ambient.f y = (g q).ambient.f y := by
  obtain ⟨d, hd⟩ := hg.tail.exists
  refine mem_of_superset (CollaredRegion.near_core hx d) fun y hy p hp q hq => ?_
  by_cases hc : y ∈ range U.slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := hc
    obtain ⟨b, ha, ht⟩ := outside_mid hy
    rw [Embedding.slot, Embedding.slot, (hg.equivalent p hp q hq).f, hd _ _ ha _ ht p hp q hq]
  · exact (hg.equivalent _ hp _ hq).core hc

lemma SmoothEmbedding.smooth_pair (hg : SmoothEmbedding P s g) (z) (hz : z.1 ∈ s) :
    SmoothGermWithin (P.prod (U.surface.prod openBand)) (W.surface.prod openBand)
      (fun w => (g w.1).pair w.2) (Prod.fst ⁻¹' s) z := by
  apply SmoothGermWithin.pair
  · refine (((g z.1).localDiffeo _).smoothAt.comp (x := z) smoothAt_snd.fst).smoothGermWithin.congr
      ?_
    filter_upwards [self_mem_nhdsWithin] with _ hw
    exact congrFun (hg.equivalent _ hz _ hw).f _
  · let k (w : P.X × (U.surface.X × Band)) := (w.1, w.2.2)
    have hk :
        SmoothGermWithin (P.prod (U.surface.prod openBand)) (P.prod openBand) k
          (Prod.fst ⁻¹' s) z :=
      (smoothAt_fst.pair smoothAt_snd.snd).smoothGermWithin
    refine ((hg.smooth z.2.1 (k z) hz).comp hk hz self_mem_nhdsWithin).congr ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.fst.continuousAt.eventually (hg.frozen z.2.1))] with w hw e
    exact congrArg (fun d : BandEmbedding => d.mapBand w.2.2) (e _ hw).symm

lemma SmoothEmbedding.smooth_e (hg : SmoothEmbedding P s g) (z) (hz : z.1 ∈ s) :
    SmoothGermWithin (P.prod (Inner U.chamber)) (Inner W.chamber)
      (fun w => (g w.1).ambient.f w.2) (Prod.fst ⁻¹' s) z := by
  by_cases hx : z.2 ∈ range U.slot
  · obtain ⟨x, ex⟩ := hx
    let k (w : P.X × U.chamber.inside.X) := (w.1, (U.localDiffeo x).inv w.2)
    have hk : SmoothGermWithin (P.prod (Inner U.chamber)) (P.prod (U.surface.prod openBand))
        k (Prod.fst ⁻¹' s) z := by
      have h := (U.localDiffeo x).localDiffeoAt_inv.smoothAt
      rw [ex] at h
      exact (smoothAt_fst.pair (h.comp (x := z) smoothAt_snd)).smoothGermWithin
    have h := (hg.smooth_pair (k z) hz).comp hk hz self_mem_nhdsWithin
    refine ((W.localDiffeo _).smoothAt.smoothGermWithin.comp (t := univ) h hz
      (.of_forall fun _ => trivial)).congr ?_
    have e := (U.localDiffeo x).right
    rw [ex] at e
    filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually e)]
      with w ew
    exact (congrFun (g w.1).square _).trans (congrArg _ ew)
  · refine (((g z.1).e_localDiffeo _).smoothAt.comp (x := z) smoothAt_snd).smoothGermWithin.congr ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.continuousAt.eventually (hg.core hx))] with _ hw e
    exact e _ hz _ hw

lemma SmoothEmbedding.ct_c (hg : SmoothEmbedding P s g) :
    ContinuousOn (fun w : P.X × U.surface.X => (g w.1).height w.2) (Prod.fst ⁻¹' s) := by
  let k (w : P.X × U.surface.X) := (w.1, w.2, (0 : Band))
  exact fun z hz => ((hg.smooth_pair (k z) hz).continuous hz).snd.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousWithinAt
    (fun _ => id)

lemma SmoothEmbedding.bound (hg : SmoothEmbedding P s g) (hs : IsCompact s) :
    ∀ᶠ d in atTop, ∀ x p, p ∈ s → bandRadius ((g p).height x) ≤ d := by
  have cr : Continuous bandRadius :=
    continuous_subtype_val.abs.subtype_mk _
  refine ev_finite hg.fin ?_ ?_
  · intro x
    have hc : ContinuousOn (fun p => bandRadius ((g p).height x)) s :=
      cr.comp_continuousOn (hg.ct_c.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ => id))
    obtain ⟨d, hd⟩ := (hs.image_of_continuousOn hc).bddAbove
    exact (eventually_ge_atTop d).mono fun _ h p hp => (hd ⟨_, hp, rfl⟩).trans h
  · intro d x y e h p hp
    have eq : (g p).profile x = (g p).profile y := congrFun e ⟨_, hp⟩
    unfold Embedding.height
    rw [← eq]
    exact h p hp

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
variable {U W : CollaredRegion} {ι : Type} {S : ι → CollaredRegion}
variable {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W} {y : W.surface.X}

structure SmoothPlacements (P : OpenManifold n) (s : Set P.X)
    {a : P.X → ∀ i, BoundaryData h (S i)} {b : P.X → BoundaryData h W}
    (r : ∀ p, CompatibleEmbeddings (a p) (b p)) : Prop where
  dom (i) : SmoothBoundaryData P s (fun p => a p i)
  cod : SmoothBoundaryData P s b
  embedding (i) : SmoothEmbedding P s (fun p => (r p).embeddings i)

variable {P : OpenManifold n} {s : Set P.X}

lemma SmoothPlacements.const (r : CompatibleEmbeddings a b) :
    SmoothPlacements P s (fun _ => r) :=
  ⟨fun _ => .const _, .const _, fun _ => .const _⟩

lemma SmoothBoundaryData.busy {b : P.X → BoundaryData h W} (hb : SmoothBoundaryData P s b) :
    ∃ K, IsCompact K ∧ ∀ x, x ∉ K → ∀ p ∈ s, ∀ k, labelField ((b p).sideLabels k) x = 0 :=
  mem_cocompact.mp ((eventually_all.mpr fun k => (hb.feet k).trivialAtInfinity).mono
    fun _ e _ hp _ => (e _ _ hp).2)

namespace CompatibleEmbeddings

def Bounded (p : CompatibleEmbeddings a b) (d : Half) :=
  ∀ i x, bandRadius ((p.embeddings i).height x) ≤ d

abbrev DistinctEnds (p : CompatibleEmbeddings a b) (l : p.Fiber y) :=
  (p.fiberLabels y).inputLabel l false ≠ (p.fiberLabels y).inputLabel l true

variable [Finite ι] {p : CompatibleEmbeddings a b}

lemma gapLabel_quiet (k) (hb : ∀ l : p.Fiber y, ¬ p.DistinctEnds l) (t) :
    p.gapLabel y t = labelField (b.sideLabels k) y :=
  haveI : Finite (Preimage p.embeddings y) := p.finite_embeddingFiber y
  (p.flow y).flat p.inj (p.reads_gapLabel y t) ((p.fiberLabels y).hasLabel none k)
    (fun l ne => (hb l ne).elim)

lemma gapLabel_tail {d} (hp : p.Bounded d) {t k} (ht : d.1 < toward k t) (y) :
    p.gapLabel y t = labelField (b.sideLabels k) y := by
  have cut : p.below y t = (p.fiberLabels y).cut none k := by
    ext l
    have h := (toward_bandRadius k _).trans (hp l.i l.x)
    cases k
    · exact iff_of_false (fun hl => (neg_lt_neg_iff.mp (h.trans_lt ht)).not_ge
        (l.bandEmbedding.lo hl)) id
    · exact iff_of_true (.inl (h.trans_lt ht)) trivial
  exact p.gapLabel_eq ⟨none, k, cut, rfl⟩

lemma gapField_tail {d} (hp : p.Bounded d) {x} (hx : x ∉ W.slot '' freeInterior W.anchor d) :
    p.gapField x = 0 := by
  by_cases hc : x ∈ range W.slot
  · obtain ⟨⟨_, _⟩, rfl⟩ := hc
    obtain ⟨k, ha, ht⟩ := outside_mid hx
    rw [p.gapField_slot, gapLabel_tail hp ht, b.vanishes_at_anchor _ _ ha, extendConstant_zero,
        send_zero]
  · exact p.gapField_core hc

lemma toward_main (t) : toward (side t) t = (bandRadius t).1 := by
  unfold side
  rcases lt_or_ge t 0 with h|h
  · rw [decide_eq_false h.not_ge]
    exact (abs_of_neg h).symm
  · rw [decide_eq_true h]
    exact (abs_of_nonneg h).symm

lemma gapField_outer {d} (hp : p.Bounded d)
    {K : Set W.surface.X} (hb : ∀ y (l : p.Fiber y), p.DistinctEnds l → y ∈ K)
    {x} (hx : x ∉ W.slot '' (K ×ˢ Icc (lowerEnd d) (upperEnd d))) :
    p.gapField x = W.baseline b.sideLabels x := by
  unfold CollaredRegion.baseline
  by_cases hc : x ∈ range W.slot
  · obtain ⟨⟨y, t⟩, rfl⟩ := hc
    rw [p.gapField_slot, CollaredRegion.extendByZero_slot]
    congr 2
    by_cases hy : y ∈ K
    · apply gapLabel_tail hp
      rw [toward_main]
      exact lt_of_not_ge fun h => hx ⟨_, ⟨hy, bandRadius_le.mp h⟩, rfl⟩
    · exact gapLabel_quiet _ (fun _ hl => hy (hb _ _ hl)) _
  · rw [p.gapField_core hc, CollaredRegion.extendByZero_core _ hc]

end CompatibleEmbeddings

namespace SmoothPlacements
variable {a : P.X → ∀ i, BoundaryData h (S i)} {b : P.X → BoundaryData h W}
  {r : ∀ p, CompatibleEmbeddings (a p) (b p)}

lemma reparam {Q : OpenManifold m} {t : Set Q.X} {f : Q.X → P.X}
    (hr : SmoothPlacements P s r) (hf : SmoothChangeOn Q P t s f) :
    SmoothPlacements Q t (fun p => r (f p)) :=
  ⟨fun _ => (hr.dom _).reparam hf, hr.cod.reparam hf, fun _ => (hr.embedding _).reparam hf⟩

lemma forget (hr : SmoothPlacements P s r) : SmoothPlacements P s (fun p => (r p).forget) :=
  ⟨fun _ => (hr.dom _).forget, hr.cod.forget, hr.embedding⟩

lemma busy (hr : SmoothPlacements P s r) :
    ∃ K : ∀ i, Set (S i).surface.X, (∀ i, IsCompact (K i)) ∧
      ∀ p ∈ s, ∀ y (l : (r p).Fiber y), (r p).DistinctEnds l → l.x ∈ K l.i := by
  choose K hK h using fun i => (hr.dom i).busy
  refine ⟨K, hK, fun p hp y l ne => by_contradiction fun hn => ne ?_⟩
  exact congrArg (send _) ((h _ _ hn p hp _).trans (h _ _ hn p hp _).symm)

variable [Finite ι]

lemma bound (hr : SmoothPlacements P s r) (hs : IsCompact s) :
    ∃ d, ∀ p ∈ s, (r p).Bounded d :=
  let ⟨d, hd⟩ := (eventually_all.mpr fun i => (hr.embedding i).bound hs).exists
  ⟨d, fun _ hp _ _ => hd _ _ _ hp⟩

lemma outer (hr : SmoothPlacements P s r) (hs : IsCompact s) :
    ∀ᶠ y in cocompact W.chamber.inside.X, ∀ p ∈ s,
      (r p).gapField y = W.baseline (b p).sideLabels y := by
  by_cases he : s.Nonempty
  · obtain ⟨q, hq⟩ := he
    obtain ⟨K, hK, hb⟩ := hr.busy
    have hk := isCompact_iUnion (fun i => (hK i).image ((r q).embeddings i).ct_f)
    obtain ⟨d, hd⟩ := hr.bound hs
    have hu := (hk.prod (compact_band (lowerEnd d) (upperEnd d))).image W.ct
    refine mem_of_superset hu.compl_mem_cocompact fun _ hy p hp =>
      CompatibleEmbeddings.gapField_outer (hd p hp) (fun y l ne => ?_) hy
    refine mem_iUnion.mpr ⟨l.i, _, hb p hp y l ne, ?_⟩
    exact (congrFun ((hr.embedding _).equivalent q hq p hp).f _).trans l.eq
  · exact .of_forall fun _ _ hp => (he ⟨_, hp⟩).elim

variable {u : ∀ p i, DecoratedTangle (a p i).background}

lemma differs (hr : SmoothPlacements P s r) (hs : IsCompact s)
    (hu : ∀ i, DecoratedTangleFamilyOn P s (fun p => u p i)) :
    ∃ K : Set (P.X × W.chamber.inside.X), IsCompact K ∧
      (∀ z ∈ K, z.2 ∈ (r z.1).covered) ∧
      ∀ p ∈ s, ∀ y, (p, y) ∉ K →
        (r p).actOnField (fun i => (u p i).field) y = (r p).gapField y := by
  choose K hK he using fun i => mem_cocompact.mp ((hr.dom i).agree (hu i))
  let F (i) (z : P.X × (S i).chamber.inside.X) := (z.1, ((r z.1).embeddings i).ambient.f z.2)
  have hF (i) : ContinuousOn (F i) (Prod.fst ⁻¹' s) :=
    continuous_fst.continuousOn.prodMk fun _ hz => ((hr.embedding i).smooth_e _ hz).continuous hz
  refine ⟨_, isCompact_iUnion (fun i => (hs.prod (hK i)).image_of_continuousOn
      ((hF i).mono fun _ hz => hz.1)), ?_, ?_⟩
  · intro _ hz
    obtain ⟨i, _, _, rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i, _, rfl⟩
  · intro p hp y hy
    by_cases hc : y ∈ (r p).covered
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hc
      have hx : x ∉ K i := fun h => hy (mem_iUnion.mpr ⟨i, (p, x), ⟨hp, h⟩, rfl⟩)
      rw [CompatibleEmbeddings.actOnField_apply_embedding, CompatibleEmbeddings.gapField_in]
      exact congrArg _ (he i hx p hp)
    · exact CompatibleEmbeddings.actOnField_of_not_covered _ _ hc

lemma boundary (hr : SmoothPlacements P s r) (hs : IsCompact s)
    (hu : ∀ i, DecoratedTangleFamilyOn P s (fun p => u p i)) :
    (∀ᶠ y in atInfinity W.chamber, ∀ p ∈ s, (r p).actOnField (fun i => (u p i).field) y = 0) ∧
    (∀ᶠ z in nearBoundary W.chamber, ∀ p ∈ s, MatchesBoundary W.chamber (labelField (b p).ends)
      ((r p).actOnField (fun i => (u p i).field)) z) := by
  obtain ⟨K, hK, -, he⟩ := hr.differs hs hu
  have h : ∀ᶠ y in cocompact W.chamber.inside.X, ∀ p ∈ s,
      (r p).actOnField (fun i => (u p i).field) y = W.baseline (b p).sideLabels y := by
    filter_upwards [hr.outer hs, (hK.image continuous_snd).compl_mem_cocompact]
      with y e hy p hp
    exact (he p hp y (fun hk => hy ⟨_, hk, rfl⟩)).trans (e p hp)
  exact ⟨((h.filter_mono (atInfinity_le _)).and hr.cod.small).mono fun _ e _ hp =>
      (e.1 _ hp).trans (e.2 _ hp),
    (((nearBoundary_tends _).eventually h).and hr.cod.collar).mono fun _ e _ hp =>
      (gaugePull_mono (e.1 _ hp)).trans (e.2 _ hp)⟩

end SmoothPlacements

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

variable {P : OpenManifold n} {s : Set P.X}

variable {W : CollaredRegion} {ι : Type} {S : ι → CollaredRegion}
variable {a : P.X → ∀ i, BoundaryData h (S i)} {b : P.X → BoundaryData h W}
  {r : ∀ p, CompatibleEmbeddings (a p) (b p)}

private lemma open_forallK {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {P : X × Y → Prop} (ho : IsOpen {z | P z}) :
    IsOpen {x | ∀ y ∈ K, P (x,y)} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h : IsClosed {z : X × K | ¬ P (z.1,z.2)} :=
    ho.isClosed_compl.preimage (continuous_fst.prodMk continuous_snd.subtype_val)
  convert (isClosedMap_fst_of_compactSpace _ h).isOpen_compl using 1
  ext
  simp

variable [Finite ι]

namespace SmoothPlacements

lemma graph (hr : SmoothPlacements P s r) (hs : IsCompact s) :
    ∃ K : Set (P.X × (W.surface.X × Band)), IsCompact K ∧
      (∀ p y t, (p, y, t) ∈ K → ∃ l, ((r p).fiberLabels y).height l = t) ∧
      ∀ p ∈ s, ∀ y (l : (r p).Fiber y), (r p).DistinctEnds l →
        (p, y, ((r p).fiberLabels y).height l) ∈ K := by
  let F i (z : P.X × (S i).surface.X) :=
    (z.1, ((r z.1).embeddings i).pair (z.2, 0))
  have hF (i) : ContinuousOn (F i) (Prod.fst ⁻¹' s) :=
    continuous_fst.continuousOn.prodMk
      ((show ContinuousOn (fun w => ((r w.1).embeddings i).pair w.2) (Prod.fst ⁻¹' s)
        from fun _ h => ((hr.embedding i).smooth_pair _ h).continuous h).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        (fun _ => id))
  obtain ⟨K, hK, hb⟩ := hr.busy
  refine ⟨_, isCompact_iUnion (fun i => (hs.prod (hK i)).image_of_continuousOn
    ((hF i).mono fun _ hz => hz.1)), ?_, ?_⟩
  · intro p y t h
    obtain ⟨i, ⟨q, x⟩, _, eq⟩ := mem_iUnion.mp h
    cases eq
    exact ⟨⟨i, x, rfl⟩, rfl⟩
  · rintro p hp _ ⟨i, x, rfl⟩ ne
    exact mem_iUnion.mpr ⟨i, (p, x), ⟨hp, hb p hp _ _ ne⟩, rfl⟩

variable [T2Space P.X] {p : P.X} {y : W.surface.X} {t : Band}

lemma flat (hr : SmoothPlacements P s r) (hs : IsCompact s)
    {u : Band} (le : u ≤ t)
    (h : ∀ l, ((r p).fiberLabels y).height l < u ∨ t < ((r p).fiberLabels y).height l) :
    ∀ᶠ z in fiberNhds s (p, y, u),
      (r z.1).gapLabel z.2.1 t = (r z.1).gapLabel z.2.1 z.2.2 := by
  obtain ⟨K, hK, hk, hb⟩ := hr.graph hs
  let clear (z : P.X × W.surface.X × Band) (k : P.X × W.surface.X × Band) :=
    z.1 ≠ k.1 ∨ z.2.1 ≠ k.2.1 ∨ k.2.2 < min z.2.2 t ∨ max z.2.2 t < k.2.2
  have ho : IsOpen {z | ∀ k ∈ K, clear z k} := by
    apply open_forallK hK (P := uncurry clear)
    apply IsOpen.union (isOpen_ne_fun continuous_fst.fst continuous_snd.fst)
    apply IsOpen.union (isOpen_ne_fun continuous_fst.snd.fst continuous_snd.snd.fst)
    exact (isOpen_lt continuous_snd.snd.snd
      (continuous_fst.snd.snd.min continuous_const)).union
        (isOpen_lt (α := Band) (continuous_fst.snd.snd.max continuous_const) continuous_snd.snd.snd)
  have hc : ∀ k ∈ K, clear (p, y, u) k := by
    rintro ⟨q, w, c⟩ hk'
    change p ≠ q ∨ y ≠ w ∨ c < min u t ∨ max u t < c
    rw [Ne, Ne, or_iff_not_imp_left, not_not]
    rintro rfl
    rw [or_iff_not_imp_left, not_not, min_eq_left le, max_eq_right le]
    rintro rfl
    obtain ⟨l, rfl⟩ := hk p y c hk'
    exact h l
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hc), self_mem_nhdsWithin] with z hz hs
  have : Finite (Preimage (r z.1).embeddings z.2.1) := (r z.1).finite_embeddingFiber _
  refine ((r z.1).flow _).flat (r z.1).inj
    ((r z.1).reads_gapLabel ..) ((r z.1).reads_gapLabel ..) fun l ne => ?_
  rcases hz _ (hb _ hs _ l ne) with e|e|e|e
  · exact (e rfl).elim
  · exact (e rfl).elim
  · exact iff_of_true (.inl (lt_min_iff.mp e).2) (.inl (lt_min_iff.mp e).1)
  · exact iff_of_false (fun h => (max_lt_iff.mp e).2.not_ge (l.bandEmbedding.lo h))
      (fun h => (max_lt_iff.mp e).1.not_ge (l.bandEmbedding.lo h))

end SmoothPlacements

abbrev ReflectionLift (h : PhaseMode) (P : OpenManifold n) (A : OpenManifold m) (s : Set P.X)
    (a : P.X → Field A) (z : P.X × A.X) :=
  FamilyCompatibleAt h P A s 1 a (Prod.fst ⁻¹' s) z

section
variable {k : ℕ} {A : OpenManifold m} {B : OpenManifold k} {v : P.X → Field B}

lemma reflectionLift_rise {F} {z} (hf : FiberwiseDiffeoAt P A B F s z)
    (hv : ReflectionLift h P A s (familyGaugePull A F 1 v) z) :
    ReflectionLift h P B s v («over» F z) :=
  compatibleAt_rise hf (area hf.mem) hf.map .refl hv

lemma reflectionLift_up {f x p} (hp : p ∈ s) (hf : LocalDiffeoAt A B f x)
    (hv : ReflectionLift h P A s (fun q => gaugePull A f 1 (v q)) (p, x)) :
    ReflectionLift h P B s v (p, f x) :=
  reflectionLift_rise (F := f ∘ Prod.snd) (z := (p, x))
    ⟨hp, (hf.smoothAt.comp smoothAt_snd).smoothGermWithin, hf⟩ hv

lemma reflectionLift_pull {f : A.X → B.X} {x p} (hp : p ∈ s)
    (hv : ReflectionLift h P B s v (p, f x))
    (hf : SmoothAt A B f x) (hs : Surjective (derivAt A B f x)) :
    ReflectionLift h P A s (fun q => gaugePull A f 1 (v q)) (p, x) :=
  FamilyCompatibleAt.pull (F := f ∘ Prod.snd) (G := 1) hv (area hp)
    (hf.comp smoothAt_snd).smoothGermWithin self_mem_nhdsWithin .refl
    (fun he => (hv.regularFrame.surjective hp he).comp hs)

lemma reflectionLift_extendConstant {y p} (hp : p ∈ s) (hv : ReflectionLift h P B s v (p, y)) (t) :
    ReflectionLift h P (B.prod openBand) s (fun q z => extendConstant B z (v q z.1)) (p, y, t) := by
  have hs : Surjective (derivAt (B.prod openBand) B Prod.fst (y, t)) := by
    rw [d_fst]; exact fun z => ⟨(z, 0), rfl⟩
  exact reflectionLift_pull hp hv smoothAt_fst hs

lemma reflectionLift_zero {z} (hz : z.1 ∈ s) :
    ReflectionLift h P A s 0 z :=
  (CompatibleField.const (fun _ => compatible_zero) z hz)

end

namespace SmoothPlacements
variable [T2Space P.X] {p : P.X} {y : W.surface.X} {t : Band}
variable (hr : SmoothPlacements P s r) (hs : IsCompact s) (hp : p ∈ s)
include hr hs hp

private lemma reflectionLift_gapLabel_before_first
    (hf : ∀ l, t < ((r p).fiberLabels y).height l) :
    ReflectionLift h P W.surface s (fun q w => (r q).gapLabel w t) (p, y) := by
  obtain ⟨d, hd⟩ := hr.bound hs
  obtain ⟨u, hu⟩ := exists_lt (min t (lowerEnd d))
  have hut := (lt_min_iff.mp hu).1
  have huw : d.1 < toward false u := by
    have : u.val < -d.val := (lt_min_iff.mp hu).2
    change d.val < -u.val
    linarith
  have hb : ReflectionLift h P W.surface s (fun q => labelField ((b q).sideLabels false)) (p, y) :=
    (hr.cod.feet false).compatible (p, y) hp
  have ct : Tendsto (fun z => (z.1, z.2, u)) (fiberNhds s (p, y)) (fiberNhds s (p, y, u)) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousWithinAt.tendsto_nhdsWithin
      (fun _ => id)
  refine hb.congr (area hp) .rfl ?_
  filter_upwards [ct.eventually (hr.flat hs hut.le (fun l => .inr (hf l))),
    self_mem_nhdsWithin] with z e hz
  exact (e.trans (CompatibleEmbeddings.gapLabel_tail (hd _ hz) huw _)).symm

private lemma reflectionLift_gapLabel_after (i x v)
    (le : (((r p).embeddings i).profile x).mapBand v ≤ t)
    (hc : ∀ l, ((r p).fiberLabels (((r p).embeddings i).base x)).height l <
        (((r p).embeddings i).profile x).mapBand v ∨
      t < ((r p).fiberLabels (((r p).embeddings i).base x)).height l) :
    ReflectionLift h P W.surface s (fun q w => (r q).gapLabel w t) (p,
        ((r p).embeddings i).base x) := by
  let G (z : P.X × (S i).surface.X) := ((r z.1).embeddings i).pair (z.2, v)
  have hG :
      SmoothGermWithin (P.prod (S i).surface) (W.surface.prod openBand) G (Prod.fst ⁻¹' s) (p, x) :=
    ((hr.embedding i).smooth_pair (p, x, v) hp).comp
      (A := P.prod (S i).surface) (B := P.prod ((S i).surface.prod openBand)) (f := fun z => (z.1, z.2, v)) (x := (p, x))
      (smoothAt_fst.pair (smoothAt_snd.pair (smoothAt_const _))).smoothGermWithin hp self_mem_nhdsWithin
  refine reflectionLift_rise (z := (p, x)) (F := Prod.fst ∘ G)
    ⟨hp, hG.fst, ((r p).embeddings i).localDiffeo x⟩ ?_
  have hb :
      ReflectionLift h P (S i).surface s (fun q => labelField ((a q i).sideLabels (side v)))
        (p, x) :=
    ((hr.dom i).feet (side v)).compatible _ hp
  refine hb.congr (area hp) .rfl ?_
  filter_upwards [(hG.over_tends hp).eventually (hr.flat hs le hc)] with z e
  exact ((send_eq (((r z.1).embeddings i).localDiffeo z.2) _ _).mp
    (e.trans ((r z.1).gapLabel_in i z.2 v)).symm).symm

lemma smooth_outside (hx : W.slot (y, t) ∉ (r p).covered) :
    ReflectionLift h P W.surface s (fun q w => (r q).gapLabel w t) (p, y) := by
  have : Finite (Preimage (r p).embeddings y) := (r p).finite_embeddingFiber _
  let A := {l | ((r p).fiberLabels y).height l < t}
  have alt (l) : l ∈ A ∨ t < ((r p).fiberLabels y).height l :=
    lt_or_gt_of_ne ((r p).miss_preimage hx l 0)
  rcases A.eq_empty_or_nonempty with e|hne
  · exact hr.reflectionLift_gapLabel_before_first hs hp fun l => (alt l).resolve_left (e ▸ id)
  obtain ⟨l, hl, max⟩ := A.exists_max_image ((r p).fiberLabels y).height A.toFinite hne
  obtain ⟨v, gt⟩ : ∃ v, l.bandEmbedding.mapBand 0 < l.bandEmbedding.mapBand v := by
    rcases l.bandEmbedding.cases_rev with h | h
    · exact (exists_gt (0 : Band)).imp fun _ h' => h.2 h'
    · exact (exists_lt (0 : Band)).imp fun _ h' => h.2 h'
  have le :=
    ((BandEmbedding.crossed_gap l.bandEmbedding ((r p).miss_preimage hx l) v).mpr (.inl hl)).le
  have h (k) :
      ((r p).fiberLabels y).height k < l.bandEmbedding.mapBand v ∨ t <
        ((r p).fiberLabels y).height k :=
    (alt k).imp_left fun hk => (max k hk).trans_lt gt
  obtain ⟨i, x, rfl⟩ := l
  exact hr.reflectionLift_gapLabel_after hs hp i x v le h

lemma reflectionLift_gapField {x} (hx : x ∉ (r p).covered) :
    ReflectionLift h P (Inner W.chamber) s (fun q => (r q).gapField) (p, x) := by
  by_cases hc : x ∈ range W.slot
  · obtain ⟨⟨y, t⟩, rfl⟩ := hc
    apply reflectionLift_up hp (W.localDiffeo _)
    refine (reflectionLift_extendConstant hp (hr.smooth_outside hs hp hx) t).congr (area hp) .rfl ?_
    filter_upwards [hr.flat hs (le_refl t) (fun l =>
      lt_or_gt_of_ne ((r p).miss_preimage hx l 0))] with z e
    change extendConstant _ _ _ = gaugePull _ _ _ _ (z.2.1, z.2.2)
    rw [look_apply, CompatibleEmbeddings.gapField_slot, pullFiber_send, e]
    rfl
  · obtain ⟨d, hd⟩ := hr.bound hs
    refine (reflectionLift_zero hp).congr (area hp) .rfl ?_
    filter_upwards [nhdsWithin_le_nhds
      (continuous_snd.continuousAt (CollaredRegion.near_core hc d)), self_mem_nhdsWithin] with z hz h
    exact (CompatibleEmbeddings.gapField_tail (hd _ h) hz).symm

omit hp in
lemma compatibleFamily_actOnField {u : ∀ p i, DecoratedTangle (a p i).background}
    (hu : ∀ i, DecoratedTangleFamilyOn P s (fun p => u p i)) :
    CompatibleFamily h P (Inner W.chamber) s 1
      (fun p => (r p).actOnField (fun i => (u p i).field)) := by
  rintro ⟨p, x⟩ hp
  by_cases hx : x ∈ (r p).covered
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hx
    let F (z : P.X × (S i).chamber.inside.X) := ((r z.1).embeddings i).ambient.f z.2
    have hf : FiberwiseDiffeoAt P (Inner (S i).chamber) (Inner W.chamber) F s (p, x) :=
      ⟨hp, (hr.embedding i).smooth_e _ hp, ((r p).embeddings i).e_localDiffeo x⟩
    refine reflectionLift_rise hf ?_
    exact ((hu i).compatible (p, x) hp).congr (area hp) .rfl
      (.of_forall fun z => congrFun ((r z.1).gaugePull_actOnField (fun j => (u z.1 j).field) i).symm z.2)
  · obtain ⟨K, hK, hc, he⟩ := hr.differs hs hu
    refine (hr.reflectionLift_gapField hs hp hx).congr (area hp) .rfl ?_
    have : (p, x) ∈ Kᶜ := fun h => hx (hc _ h)
    filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds this),
      self_mem_nhdsWithin] with z hz h
    exact (he _ h _ hz).symm

end SmoothPlacements

end

end OAI.Geometry.Skein.Collar

/-! Panel realization in `PhasedTangle` operations. -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
variable {U W : CollaredRegion} {ι : Type} {S : ι → CollaredRegion}
variable {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W} {y : W.surface.X}

namespace CompatibleEmbeddings
variable [Finite ι] (p : CompatibleEmbeddings a b)

def output (u : ∀ i, DecoratedTangle (a i).background) : DecoratedTangle b.background := by
  let hr : SmoothPlacements openBand {0} (fun _ => p) := .const _
  let hu (i) : DecoratedTangleFamilyOn openBand {0} (fun _ => u i) := .const _
  have hb := hr.boundary isCompact_singleton hu
  have hg := hr.compatibleFamily_actOnField isCompact_singleton hu
  have hz : (0 : Band) ∈ ({0} : Set Band) := rfl
  exact realize (a := p.actOnField (fun i => (u i).field))
    (fun x => (hg (0, x) hz).fiberwise hz (.of_forall fun _ => hz))
    (hb.1.mono fun _ h => h 0 hz) (hb.2.mono fun _ h => h 0 hz)

def raw (u : ∀ i, Undecorated (a i).background) : Undecorated b.background :=
  (p.forget.output (fun i => unphasedDecoratedTangle _ (u i))).tangle

lemma raw_w (u v) (hw : ∀ i, (u i).w = (v i).frame) :
    (p.raw u).w = (p.actOnField v).frame := by
  have h (i) :
      (unphasedDecoratedTangle (a i).forget.background (u i)).field = forgetMarkPhase ∘ v i :=
    funext fun _ => Fiber.ext (congrFun (hw i) _) rfl
  change (p.forget.actOnField _).frame = _
  rw [funext h, p.forget_actOnField]
  rfl

def op : Insertion (M := fun i => (S i).chamber) (N := W.chamber)
    (fun i => (a i).background) b.background where
  placements i := (p.embeddings i).ambient
  disjoint_ranges := p.disjoint_ranges
  insertRaw := p.raw
  pull_insertRaw u i := congrArg Field.frame (p.forget.gaugePull_actOnField
    (fun j => (unphasedDecoratedTangle (a j).forget.background (u j)).field) i)
  insertRaw_eq_off u v _ hx := congrArg Fiber.frame ((p.forget.actOnField_of_not_covered
    (fun j => (unphasedDecoratedTangle (a j).forget.background (u j)).field) hx).trans
    (p.forget.actOnField_of_not_covered (fun j => (unphasedDecoratedTangle (a j).forget.background (v j)).field) hx).symm)
  gauges := 1
  gaugeOn _ := .refl
  insert := p.output
  underlying_insert u := tangle_ext (p.raw_w _ (fun i => (u i).field) (fun _ => rfl)).symm
  pull_insert _ := p.gaugePull_actOnField _
  insert_eq_off u v _ hx := (p.actOnField_of_not_covered (fun i => (u i).field) hx).trans
    (p.actOnField_of_not_covered (fun i => (v i).field) hx).symm

lemma op_act_field (u) :
    (p.op.insert u).field = p.actOnField (fun i => (u i).field) := rfl

lemma op_raw_w (u) :
    (p.op.insertRaw u).w = (p.actOnField (fun i => makeField (u i).w 1)).frame :=
  p.raw_w _ _ fun _ => rfl

lemma op_e (i) : p.op.placements i = (p.embeddings i).ambient := rfl

lemma op_forget : p.forget.op = p.op.forget := by
  refine Insertion.unphased_ext (fun _ => rfl) ?_
  funext u
  apply tangle_ext
  exact p.forget.op_raw_w u

end CompatibleEmbeddings

variable [Finite ι] {P : OpenManifold n} {s : Set P.X}

namespace SmoothPlacements
variable {a : P.X → ∀ i, BoundaryData h (S i)} {b : P.X → BoundaryData h W}
  {r : ∀ p, CompatibleEmbeddings (a p) (b p)}

lemma act [T2Space P.X] (hr : SmoothPlacements P s r) (hs : IsCompact s)
    (u : ∀ p i, DecoratedTangle (a p i).background) (hu : ∀ i, DecoratedTangleFamilyOn P s
        (fun p => u p i)) :
    DecoratedTangleFamilyOn P s (fun p => (r p).op.insert (u p)) :=
  ⟨hr.cod.background, hr.compatibleFamily_actOnField hs hu, (hr.boundary hs hu).1, (hr.boundary hs hu).2⟩

lemma op (hr : SmoothPlacements P s r) :
    InsertionFamilyOn P s (fun p => (r p).op) where
  dom i := (hr.dom i).background
  cod := hr.cod.background
  smooth i := (hr.embedding i).smooth_e
  gauge _ := .refl
  insert_familyOn h := (hr.reparam h).act
  insertRaw_familyOn h ht u hu := ((hr.reparam h).forget.act ht
    (fun q i => unphasedDecoratedTangle _ (u q i)) (fun i => .of_unphased (hu i))).undecorated

end SmoothPlacements

lemma opFamily {a : s → ∀ i, BoundaryData h (S i)} {b : s → BoundaryData h W}
    (r : ∀ p, CompatibleEmbeddings (a p) (b p))
    (ha : ∀ i, BoundaryDataFamily P (fun p => a p i)) (hb : BoundaryDataFamily P b)
    (hg : ∀ i, EmbeddingFamily P (fun p => (r p).embeddings i)) :
    InsertionFamily P (fun p => (r p).op) :=
  fun ρ hρ => SmoothPlacements.op ⟨fun _ => ha _ ρ hρ, hb ρ hρ, fun _ => hg _ ρ hρ⟩

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
variable {U W : CollaredRegion} {ι : Type} {S : ι → CollaredRegion}
variable {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W} {y : W.surface.X}
open OAI.Topology.AffinePlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {s : Set E} {t : Set F}

def PiecewiseData (a : s → BoundaryData h W) :=
  ∀ᶠ p in cover s, BoundaryDataFamily (vec E) (a ∘ p.i)

lemma BoundaryDataFamily.pp {a : s → BoundaryData h W} (ha : BoundaryDataFamily (vec E) a) :
    PiecewiseData a :=
  .of_forall fun p => ha.reparam (piece_reparam p)

lemma PiecewiseData.const (a : BoundaryData h W) : PiecewiseData (fun _ : s => a) :=
  (BoundaryDataFamily.const a).pp

lemma PiecewiseData.reindex {a : s → BoundaryData h W} (ha : PiecewiseData a)
    {r : t → s} (l : IsPLMap r) : PiecewiseData (fun p => a (r p)) := by
  unfold PiecewiseData at *
  filter_upwards [l.base_change ha] with p k
  obtain ⟨q, f, hq, m, e⟩ := k
  exact hq.reparam (reparam_of_affine (f := fun x => ⟨_, m x⟩) f e)

lemma PiecewiseData.background {a : s → BoundaryData h W} (ha : PiecewiseData a) :
    BackgroundPlot (N := W.chamber) (fun p => (a p).background) :=
  Eventually.mono ha fun _ k ρ hρ => (k ρ hρ).background

variable [Finite ι]

lemma opPP {a : s → ∀ i, BoundaryData h (S i)} {b : s → BoundaryData h W}
    (r : ∀ p, CompatibleEmbeddings (a p) (b p))
    (ha : ∀ i, PiecewiseData (fun p => a p i)) (hb : PiecewiseData b)
    (hg : ∀ i, PiecewiseEmbedding (fun p => (r p).embeddings i)) :
    InsertionPlot (fun p => (r p).op) := by
  unfold InsertionPlot PiecewiseData PiecewiseEmbedding at *
  filter_upwards [eventually_all.mpr ha, hb, eventually_all.mpr hg] with p a' b' g'
  exact opFamily _ a' b' g'

lemma opPP_const (r : s → CompatibleEmbeddings a b) (hg : ∀ i, PiecewiseEmbedding
      (fun p => (r p).embeddings i)) :
    InsertionPlot (fun p => (r p).op) :=
  opPP _ (fun _ => .const _) (.const _) hg

end

end OAI.Geometry.Skein.Collar
