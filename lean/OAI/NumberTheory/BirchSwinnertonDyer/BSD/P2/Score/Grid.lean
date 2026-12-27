module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Event

/-!
# Functional calculus on a score pair

On the grid of `f` and `g`, write `Grid f g x u` for the score `x` representing
a random variable `u`. Every isotone `u` (modulo null sets; require measurability)
has a representative, uniquely, and representation respects order, score operations,
and pair laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open SharedCat MeasureTheory Set Filter Topology

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

def Grid (f g x : Score L) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ a, Event f g (x.level a) {z | a ≤ u z}

namespace Grid
variable {f g x y : Score L} {u v : ℝ × ℝ → ℝ}

omit [CompleteSpace L] in
lemma congr (hx : Grid f g x u) (h : u =ᵐ[f.pair g] v) : Grid f g x v := by
  intro a
  refine (hx a).congr (_root_.Filter.eventuallyEqSet_iff.mpr ?_)
  filter_upwards [h] with z hz
  simp [hz]

lemma le_iff (hx : Grid f g x u) (hy : Grid f g y v) :
    x ≤ y ↔ u ≤ᵐ[f.pair g] v := by
  constructor
  · intro h
    have he : ∀ᵐ z ∂f.pair g, ∀ a : ℚ, a ≤ u z → a ≤ v z :=
      ae_all_iff.mpr fun a => ((hx _).le_iff (hy _)).mp (h a)
    filter_upwards [he] with z hz
    by_contra! hn
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hn
    exact ha.not_ge (hz a ha'.le)
  · intro h a
    refine ((hx _).le_iff (hy _)).mpr ?_
    filter_upwards [h] with z hz
    exact fun hz' => le_trans hz' hz

lemma eq_iff (hx : Grid f g x u) (hy : Grid f g y v) :
    x = y ↔ u =ᵐ[f.pair g] v := by
  rw [le_antisymm_iff,hx.le_iff hy,hy.le_iff hx]
  exact ⟨fun h => h.1.antisymm h.2, fun h => ⟨h.le,h.ge⟩⟩

lemma unique (hx : Grid f g x u) (hy : Grid f g y u) : x = y :=
  (hx.eq_iff hy).mpr EventuallyEq.rfl

omit [CompleteSpace L] in
lemma aemeasurable (hx : Grid f g x u) : AEMeasurable u (f.pair g) := by
  apply NullMeasurable.aemeasurable
  change Measurable (fun z : NullMeasurableSpace _ (f.pair g) => u z)
  exact measurable_of_Ici (fun a => (hx a).nullMeasurableSet)

lemma law (hx : Grid f g x u) :
    x.law = (f.pair g).map u := by
  apply LawBase.ext_real_Ici
  intro a
  rw [LawBase.law_Ici,Measure.real,Measure.map_apply_of_aemeasurable hx.aemeasurable measurableSet_Ici]
  exact (hx a).measure.symm

lemma pair (hx : Grid f g x u) (hy : Grid f g y v) :
    x.pair y = (f.pair g).map (fun z => (u z,v z)) := by
  apply LawBase.ext_real_rect
  intro a b
  rw [LawBase.pair_rect,Measure.real,
    Measure.map_apply_of_aemeasurable (hx.aemeasurable.prodMk hy.aemeasurable)
      (measurableSet_Ici.prod measurableSet_Ici)]
  exact ((hx a).inter (hy b)).measure.symm

omit [CompleteSpace L] in
private lemma event_monotone {x : L} {s} (h : Event f g x s) :
    ∃ t ∈ ae (f.pair g), ∀ z ∈ t, ∀ w ∈ t, z ≤ w → z ∈ s → w ∈ s := by
  induction h with
  | stair e =>
    refine ⟨_,univ_mem,fun z _ w _ h hz => ?_⟩
    obtain ⟨a,ha,haz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨a,ha,le_trans haz h⟩
  | @congr x s s' _ he ih =>
    obtain ⟨t,ht,ih⟩ := ih
    refine ⟨t ∩ {z | z ∈ s ↔ z ∈ s'}, inter_mem ht (_root_.Filter.eventuallyEqSet_iff.mp he),
      fun z hz w hw h h' => ?_⟩
    exact hw.2.mp (ih _ hz.1 _ hw.1 h (hz.2.mpr h'))
  | inc _ _ _ ih =>
    choose t ht ih using ih
    refine ⟨⋂ i, t i, countable_iInter_mem.mpr ht, fun z hz w hw h h' => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h'
    exact mem_iUnion.mpr ⟨i,ih i _ (mem_iInter.mp hz i) _ (mem_iInter.mp hw i) h hi⟩
  | dec _ _ _ ih =>
    choose t ht ih using ih
    exact ⟨⋂ i, t i, countable_iInter_mem.mpr ht, fun z hz w hw h h' =>
      mem_iInter.mpr fun i => ih i _ (mem_iInter.mp hz i) _ (mem_iInter.mp hw i) h
        (mem_iInter.mp h' i)⟩

omit [CompleteSpace L] in
lemma monotone_ae (hx : Grid f g x u) : ∃ s ∈ ae (f.pair g), MonotoneOn u s := by
  choose t ht ih using (fun a : ℚ => event_monotone (hx a))
  refine ⟨⋂ a, t a, countable_iInter_mem.mpr ht, fun z hz w hw h => ?_⟩
  by_contra! h'
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h'
  exact ha.not_ge (ih a _ (mem_iInter.mp hz a) _ (mem_iInter.mp hw a) h ha'.le)

private lemma level_exists (hm : AEMeasurable u (f.pair g)) {s} (hs : s ∈ ae (f.pair g))
    (hu : MonotoneOn u s) (a : ℝ) : ∃ z, Event f g z {p | a ≤ u p} := by
  let t := upperClosure ({p | a ≤ u p} ∩ s)
  have he : {p | a ≤ u p} =ᵐ[f.pair g] (t : Set _) := by
    apply _root_.Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hs] with p hp
    rw [show p ∈ (t : Set _) ↔ _ from mem_upperClosure]
    constructor
    · exact fun h => ⟨p,⟨h,hp⟩,le_rfl⟩
    · rintro ⟨q,hq,h⟩
      exact le_trans hq.1 (hu hq.2 hp h)
  obtain ⟨z,hz⟩ := Event.exists_of_upper
    ((hm.nullMeasurable measurableSet_Ici).congr he) t.upper
  exact ⟨z,hz.congr he.symm⟩

lemma exists_of_monotoneOn (hm : AEMeasurable u (f.pair g)) {s} (hs : s ∈ ae (f.pair g))
    (hu : MonotoneOn u s) : ∃ x, Grid f g x u := by
  choose l hl using level_exists hm hs hu
  refine ⟨⟨l,?_,?_,?_⟩,hl⟩
  · intro a
    refine le_antisymm (le_iInf₂ fun b hb => ((hl a).le_iff (hl b)).mpr
      (Eventually.of_forall (fun _ => le_trans hb.le))) ?_
    have h := Event.iInter (fun q : {q : ℚ // (q:ℝ) < a} => hl q)
    refine le_trans (le_iInf fun q : {q : ℚ // (q:ℝ) < a} => iInf₂_le (q.val:ℝ) q.2) ((h.le_iff (hl a)).mpr ?_)
    refine Eventually.of_forall (fun z hz => ?_)
    change a ≤ u z
    by_contra! hn
    obtain ⟨q,hq,hqa⟩ := exists_rat_btwn hn
    exact hq.not_ge (mem_iInter.mp hz ⟨q,hqa⟩)
  · apply top_unique
    have h := Event.iUnion (fun q : ℚ => hl q)
    refine le_trans ((Event.univ.le_iff h).mpr ?_) (iSup_le fun q => le_iSup l _)
    refine Eventually.of_forall (fun z _ => ?_)
    obtain ⟨q,hq⟩ := exists_rat_lt (u z)
    exact mem_iUnion.mpr ⟨q,hq.le⟩
  · apply bot_unique
    have h := Event.iInter (fun q : ℚ => hl q)
    refine le_trans (le_iInf fun q => iInf_le l _) ((h.le_iff Event.empty).mpr ?_)
    refine Eventually.of_forall (fun z hz => ?_)
    obtain ⟨q,hq⟩ := exists_rat_gt (u z)
    exact (hq.not_ge (mem_iInter.mp hz q)).elim

lemma exists_iff :
    (∃ x, Grid f g x u) ↔ AEMeasurable u (f.pair g) ∧ ∃ s ∈ ae (f.pair g), MonotoneOn u s := by
  constructor
  · exact fun ⟨_,h⟩ => ⟨h.aemeasurable,h.monotone_ae⟩
  · exact fun ⟨hm,_,hs,hu⟩ => exists_of_monotoneOn hm hs hu

lemma exists_of_monotone (hm : Measurable u) (hu : Monotone u) : ∃ x, Grid f g x u :=
  exists_of_monotoneOn hm.aemeasurable univ_mem (hu.monotoneOn _)

lemma fst : Grid f g f Prod.fst := fun _ => .fst _
lemma snd : Grid f g g Prod.snd := fun _ => .snd _

lemma const (c : ℝ) : Grid f g (const c) (fun _ => c) := by
  intro a
  rw [level_const]
  split
  · simpa [*] using (Event.univ (f := f) (g := g))
  · simpa [*] using (Event.empty (f := f) (g := g))

lemma zero : Grid f g 0 (fun _ => 0) := const _

lemma inf (hx : Grid f g x u) (hy : Grid f g y v) :
    Grid f g (x ⊓ y) (fun z => min (u z) (v z)) := by
  intro a
  rw [level_inf]
  simp only [le_min_iff]
  exact (hx a).inter (hy a)

lemma sup (hx : Grid f g x u) (hy : Grid f g y v) :
    Grid f g (x ⊔ y) (fun z => max (u z) (v z)) := by
  intro a
  rw [level_sup]
  simp only [le_max_iff]
  exact (hx a).union (hy a)

omit [CompleteSpace L] in
lemma shift (hx : Grid f g x u) (c : ℝ) :
    Grid f g (x.shift c) (fun z => u z + c) := by
  intro a
  simp only [level_shift, ← sub_le_iff_le_add]
  exact hx _

lemma scale (hx : Grid f g x u) {c} (hc : 0 ≤ c) :
    Grid f g (x.scale c) (fun z => c * u z) := by
  rcases hc.eq_or_lt with h|h
  · simpa [← h] using (zero (f := f) (g := g))
  · intro a
    rw [level_scale _ h]
    simp only [← div_le_iff₀' h]
    exact hx _

lemma add (hx : Grid f g x u) (hy : Grid f g y v) :
    Grid f g (x + y) (fun z => u z + v z) := by
  obtain ⟨s,hs,h'u⟩ := hx.monotone_ae
  obtain ⟨t,ht,h'v⟩ := hy.monotone_ae
  obtain ⟨w,hw⟩ := exists_of_monotoneOn (u := fun z => u z + v z)
    (hx.aemeasurable.add hy.aemeasurable) (inter_mem hs ht)
    ((h'u.mono inter_subset_left).add (h'v.mono inter_subset_right))
  suffices x + y = w by rwa [this]
  refine add_eq_iff.mpr (fun a b c => ⟨fun h => ?_, fun h => ?_⟩)
  · exact (((hx a).inter (hy b)).le_iff (hw c)).mpr (Eventually.of_forall fun z hz =>
      le_trans h.le (add_le_add hz.1 hz.2))
  · refine ((hw c).le_iff ((hx a).union (hy b))).mpr (Eventually.of_forall fun z hz => ?_)
    change a ≤ u z ∨ b ≤ v z
    change c ≤ u z + v z at hz
    by_contra!; linarith

lemma strict (hx : Grid f g x u) (a) :
    Event f g (x.strict a) {z | a < u z} := by
  have h : x.strict a = ⨆ q : {q : ℚ // a < q}, x.level q := by
    refine le_antisymm (iSup_le fun b => iSup_le fun hb => ?_)
      (iSup_le fun q => x.level_le_strict q.2)
    obtain ⟨q,haq,hqb⟩ := exists_rat_btwn hb
    exact le_iSup_of_le ⟨q,haq⟩ (x.antitone hqb.le)
  rw [h]
  refine (Event.iUnion (fun q : {q : ℚ // a < q} => hx q)).congr (_root_.Filter.eventuallyEqSet_iff.mpr ?_)
  refine Eventually.of_forall fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    exact lt_of_lt_of_le q.2 hq
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < u z from hz)
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hq'.le⟩

variable {ι : Type*} {z : ι → Score L} {w : ι → ℝ × ℝ → ℝ}

lemma isLUB [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    (hx : Grid f g x u) (hz : ∀ i, Grid f g (z i) (w i))
    (hc : ∀ᵐ p ∂f.pair g, Continuous (fun i => w i p))
    (hs : ∀ᵐ p ∂f.pair g, IsLUB (range (fun i => w i p)) (u p)) :
    IsLUB (range z) x := by
  constructor
  · rintro _ ⟨i,rfl⟩
    refine ((hz i).le_iff hx).mpr ?_
    filter_upwards [hs] with p hp using hp.1 (mem_range_self i)
  · intro y hy
    obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense ι
    have := hD.to_subtype
    refine (le_iff_strict _ _).mpr (fun a => ?_)
    have h := Event.iUnion (fun i : D => (hz i).strict a)
    refine le_trans (((hx.strict a).le_iff h).mpr ?_)
      (iSup_le fun i => strict_mono (hy (mem_range_self i.val)) _)
    filter_upwards [hs,hc] with p hp hc
    intro hpa
    obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := hp.exists_between hpa
    obtain ⟨j,hj,haj⟩ := hd.exists_mem_open (isOpen_lt continuous_const hc) ⟨i,hi⟩
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,haj⟩

lemma isGLB [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι]
    (hx : Grid f g x u) (hz : ∀ i, Grid f g (z i) (w i))
    (hc : ∀ᵐ p ∂f.pair g, Continuous (fun i => w i p))
    (hs : ∀ᵐ p ∂f.pair g, IsGLB (range (fun i => w i p)) (u p)) :
    IsGLB (range z) x := by
  constructor
  · rintro _ ⟨i,rfl⟩
    refine (hx.le_iff (hz i)).mpr ?_
    filter_upwards [hs] with p hp using hp.1 (mem_range_self i)
  · intro y hy a
    obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense ι
    have := hD.to_subtype
    have h := Event.iInter (fun i : D => hz i a)
    refine le_trans (le_iInf fun i : D => hy (mem_range_self i.val) a)
      ((h.le_iff (hx a)).mpr ?_)
    filter_upwards [hs,hc] with p hp hc
    intro hpa
    apply hp.2
    rintro _ ⟨i,rfl⟩
    exact hd.denseRange_val.induction_on i (isClosed_le continuous_const hc)
      (mem_iInter.mp hpa)

lemma isLUB_countable [Countable ι]
    (hx : Grid f g x u) (hz : ∀ i, Grid f g (z i) (w i))
    (hs : ∀ᵐ p ∂f.pair g, IsLUB (range (fun i => w i p)) (u p)) :
    IsLUB (range z) x := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact hx.isLUB hz (Eventually.of_forall fun _ => continuous_of_discreteTopology) hs

lemma isGLB_countable [Countable ι]
    (hx : Grid f g x u) (hz : ∀ i, Grid f g (z i) (w i))
    (hs : ∀ᵐ p ∂f.pair g, IsGLB (range (fun i => w i p)) (u p)) :
    IsGLB (range z) x := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact hx.isGLB hz (Eventually.of_forall fun _ => continuous_of_discreteTopology) hs

lemma trace (hx : Grid f g x u) : x.trace = ∫ p, u p ∂f.pair g := by
  rw [Score.trace,hx.law,integral_map hx.aemeasurable (by fun_prop)]

lemma inner (hx : Grid f g x u) (hy : Grid f g y v) :
    x.inner y = ∫ p, u p * v p ∂f.pair g := by
  rw [Score.inner,hx.pair hy,
    integral_map (hx.aemeasurable.prodMk hy.aemeasurable) (by fun_prop)]

lemma d₂ (hx : Grid f g x u) (hy : Grid f g y v) :
    x.d₂ y = Real.sqrt (∫ p, (u p - v p)^2 ∂f.pair g) := by
  rw [Score.d₂,hx.pair hy,
    integral_map (hx.aemeasurable.prodMk hy.aemeasurable) (by fun_prop)]

end Grid

/-! Internal corollaries for `LawCore`. -/
namespace LawBase

variable (f g : Score L)

lemma pair_op :
    f.op.pair g.op = (f.pair g).map (fun z => (-z.1,-z.2)) := by
  apply ext_real_rect; intro a b
  rw [pair_rect,level_op,level_op]
  change size (OrderDual.toDual (f.strict (-a) ⊔ g.strict (-b))) = _
  rw [size_toDual]
  have huniv := (Event.univ (f := f) (g := g)).measure
  have h := ((Grid.fst (f := f) (g := g)).strict (-a)).union (Grid.snd.strict (-b))
  rw [← huniv, ← h.measure, ← measureReal_compl,Measure.real,Measure.real,
    Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  · congr 2
    ext z
    simp
    rw [le_neg, le_neg (a := z.2)]
  · exact (measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd)

lemma pair_fst : (f.pair g).map Prod.fst = f.law := Grid.fst.law.symm

lemma pair_snd : (f.pair g).map Prod.snd = g.law := Grid.snd.law.symm

lemma law_add : (f + g).law = (f.pair g).map (fun z => z.1 + z.2) :=
  (Grid.fst.add Grid.snd).law

lemma law_sup : (f ⊔ g).law = (f.pair g).map (fun z => max z.1 z.2) :=
  (Grid.fst.sup Grid.snd).law

lemma law_inf : (f ⊓ g).law = (f.pair g).map (fun z => min z.1 z.2) :=
  (Grid.fst.inf Grid.snd).law

lemma law_univ : f.law.real univ = size (⊤ : L) := by
  rw [← pair_fst f f, Measure.real,Measure.map_apply measurable_fst MeasurableSet.univ]
  exact (Event.univ (f := f) (g := f)).measure

lemma law_Ioi (a) : f.law.real (Ioi a) = size (f.strict a) := by
  rw [← pair_fst f f, Measure.real,Measure.map_apply measurable_fst measurableSet_Ioi]
  exact ((Grid.fst (f := f) (g := f)).strict a).measure

end LawBase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
