module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Measure
public import Mathlib.MeasureTheory.Measure.Content


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter _root_.CategoryTheory CategoryTheory MeasureTheory TopologicalSpace
open scoped ENNReal

namespace BSD.SharedCat.Events

open scoped RankMetric

variable {X : Type*} [TopologicalSpace X] {s t : Set X} {B : Set (Set X)}
  {C : Type*} [Category* C] [Abelian C] {V : C} {U : Set X → Subobject V}

/-- Basis condition for the closed sets on a compact Hausdorff space. -/
structure IsClosedBasis (B : Set (Set X)) : Prop where
  closed ⦃s : Set X⦄ : s ∈ B → IsClosed s
  insert ⦃s t : Set X⦄ : IsClosed s → IsOpen t → s ⊆ t →
    ∃ b ∈ B, s ⊆ interior b ∧ b ⊆ t
  union_mem ⦃s t : Set X⦄ : s ∈ B → t ∈ B → s ∪ t ∈ B

theorem IsClosedBasis.univ_mem (h : IsClosedBasis B) : Set.univ ∈ B := by
  obtain ⟨b,hb,hb',-⟩ := h.insert isClosed_univ isOpen_univ Subset.rfl
  rwa [eq_univ_of_univ_subset (hb'.trans interior_subset)] at hb


theorem isClosedBasis_closed [NormalSpace X] : IsClosedBasis {s : Set X | IsClosed s} where
  closed _ hs := hs
  union_mem _ _ := IsClosed.union
  insert _ _ hs ht h := by
    obtain ⟨_,ho,hh,hc⟩ := normal_exists_closure_subset hs ht h
    exact ⟨_,isClosed_closure,hh.trans (interior_maximal subset_closure ho),hc⟩

/-- Closed spectral laws (also required on ∅). -/
structure HasClosedLawsOn (B : Set (Set X)) (U : Set X → Subobject V) : Prop where
  univ : U Set.univ = ⊤
  disjoint ⦃s t : Set X⦄ : s ∈ B → t ∈ B → Disjoint s t → Disjoint (U s) (U t)
  union ⦃s t : Set X⦄ : s ∈ B → t ∈ B → U (s ∪ t) = U s ⊔ U t

abbrev HasClosedLaws (U : Set X → Subobject V) :=
  HasClosedLawsOn {s | IsClosed s} U

omit [TopologicalSpace X] in
theorem HasClosedLawsOn.mono (h : HasClosedLawsOn B U)
    (hs : s ∈ B) (ht : t ∈ B) (hst : s ⊆ t) : U s ≤ U t :=
  sup_eq_right.mp <| by rw [← h.union hs ht, union_eq_self_of_subset_left hst]

variable [Length C] [Length.Complete C]

/-- Infimum over basic closed neighborhoods. -/
def envelope (B : Set (Set X)) (U : Set X → Subobject V) (s : Set X) :=
  ⨅ b : {b // b ∈ B ∧ s ⊆ interior b}, U b


theorem le_envelope_iff {T : Subobject V} :
    T ≤ envelope B U s ↔ ∀ b ∈ B, s ⊆ interior b → T ≤ U b := by
  simp [envelope]

theorem envelope_le (ht : t ∈ B) (hst : s ⊆ interior t) : envelope B U s ≤ U t :=
  le_envelope_iff.mp le_rfl t ht hst

theorem envelope_mono (hst : s ⊆ t) : envelope B U s ≤ envelope B U t :=
  le_envelope_iff.mpr fun _ hb h => envelope_le hb (hst.trans h)

namespace HasClosedLawsOn

variable (h : HasClosedLawsOn B U) (hB : IsClosedBasis B)
include h

theorem le_envelope (hs : s ∈ B) : U s ≤ envelope B U s :=
  le_envelope_iff.mpr fun _ ht hst => h.mono hs ht (hst.trans interior_subset)

include hB
omit [Length C] [Length.Complete C] in
private theorem directed (hs : IsClosed s) :
    Directed (· ≥ ·) (fun b : {b // b ∈ B ∧ s ⊆ interior b} => U b) := by
  rintro ⟨_, hb, hsb⟩ ⟨_, hc, hsc⟩
  obtain ⟨_, hd, hsd, hdi⟩ := hB.insert hs (isOpen_interior.inter isOpen_interior)
    (subset_inter hsb hsc)
  exact ⟨⟨_, hd, hsd⟩, h.mono hd hb (hdi.trans (inter_subset_left.trans interior_subset)),
    h.mono hd hc (hdi.trans (inter_subset_right.trans interior_subset))⟩

theorem envelope_laws : HasClosedLaws (envelope B U) where
  univ := top_unique <| h.univ.ge.trans (h.le_envelope hB.univ_mem)
  disjoint s t hs ht hd := by

    obtain ⟨_,hb,hsb,hbt⟩ := hB.insert hs ((show IsClosed t from ht).isOpen_compl) hd.subset_compl_right
    obtain ⟨_,hc,htc,hcb⟩ := hB.insert ht (hB.closed hb).isOpen_compl (subset_compl_comm.mp hbt)
    exact (h.disjoint hb hc (disjoint_compl_right.mono_right hcb)).mono
      (envelope_le hb hsb) (envelope_le hc htc)
  union s t hs ht := by
    refine le_antisymm ?_ (sup_le (envelope_mono subset_union_left)
      (envelope_mono subset_union_right))
    unfold envelope
    rw [LengthLattice.sup_iInf _ (h.directed hB ht)]
    refine le_iInf ?_
    rintro ⟨c,hc,htc⟩
    rw [sup_comm, LengthLattice.sup_iInf _ (h.directed hB hs)]
    refine le_iInf ?_
    rintro ⟨b,hb,hsb⟩
    change envelope B U (s ∪ t) ≤ U c ⊔ U b
    rw [sup_comm, ← h.union hb hc]
    exact envelope_le (hB.union_mem hb hc) (union_subset
      (hsb.trans (interior_mono subset_union_left))
      (htc.trans (interior_mono subset_union_right)))

end HasClosedLawsOn

theorem envelope_idem (hB : IsClosedBasis B) (hs : IsClosed s) :
    envelope {t | IsClosed t} (envelope B U) s = envelope B U s := by
  refine le_antisymm (le_envelope_iff.mpr ?_) (le_envelope_iff.mpr fun _ _ ht =>
    envelope_mono (ht.trans interior_subset))
  intro b hb hb'
  obtain ⟨_, hc, hc', hcb⟩ := hB.insert hs isOpen_interior hb'
  exact (envelope_le (hB.closed hc) hc').trans (envelope_le hb hcb)


section Content

variable [CompactSpace X] [T2Space X] (h : HasClosedLaws U)
include h

omit [CompactSpace X] [Length.Complete C] in
private def content : Content X where
  toFun K := (size (U K)).toNNReal
  mono' K L hKL := Real.toNNReal_le_toNNReal (size_mono
    (h.mono K.isCompact.isClosed L.isCompact.isClosed hKL))
  sup_disjoint' K L hd hK hL := by
    rw [Compacts.coe_sup, h.union hK hL, ← Real.toNNReal_add (size_nonneg _) (size_nonneg _),
      ← size_inf_add_size_sup, (h.disjoint hK hL hd).eq_bot, size_bot, zero_add]
  sup_le' K L := by
    rw [Compacts.coe_sup, h.union K.isCompact.isClosed L.isCompact.isClosed,
      ← Real.toNNReal_add (size_nonneg _) (size_nonneg _)]
    exact Real.toNNReal_le_toNNReal (size_sup_le _ _)

variable [MeasurableSpace X] [BorelSpace X]

/-- Regularity on closed sets. -/
def ClosedRegular (U : Set X → Subobject V) : Prop :=
  ∀ s, IsClosed s → envelope {t | IsClosed t} U s = U s

private theorem exists_measure (hr : ClosedRegular U) :
    ∃ μ : Measure X, μ.Regular ∧ ∀ s, IsClosed s → μ s = ENNReal.ofReal (size (U s)) := by
  refine ⟨(content h).measure, inferInstance, fun s hs => ?_⟩
  rw [(content h).measure_apply hs.measurableSet]
  refine le_antisymm ?_ ((content h).le_outerMeasure_compacts ⟨s,hs.isCompact⟩)
  rw [← hr s hs]

  have : Nonempty {b // b ∈ {t : Set X | IsClosed t} ∧ s ⊆ interior b} :=
    ⟨⟨Set.univ, isClosed_univ, by simp⟩⟩
  refine le_trans ?_ (map_iInf_directed (ENNReal.ofReal_mono.comp size_mono)
    (ENNReal.continuous_ofReal.comp continuous_size)
    (HasClosedLawsOn.directed h isClosedBasis_closed hs)).ge
  refine le_iInf ?_
  rintro ⟨b,hb : IsClosed b,hsb⟩
  exact (measure_mono hsb).trans
    ((content h).outerMeasure_interior_compacts ⟨b,hb.isCompact⟩)

end Content


/-- Supremum over closed subsets. -/
def exhaust (U : Set X → Subobject V) (s : Set X) :=
  ⨆ b : {b // IsClosed b ∧ b ⊆ s}, U b

theorem exhaust_le_iff {T : Subobject V} :
    exhaust U s ≤ T ↔ ∀ b, IsClosed b → b ⊆ s → U b ≤ T := by simp [exhaust]

theorem le_exhaust (hs : IsClosed s) (hst : s ⊆ t) : U s ≤ exhaust U t :=
  exhaust_le_iff.mp le_rfl s hs hst

theorem exhaust_mono (hst : s ⊆ t) : exhaust U s ≤ exhaust U t :=
  exhaust_le_iff.mpr fun _ hb h => le_exhaust hb (h.trans hst)

namespace HasClosedLaws

variable (h : HasClosedLaws U)
include h

theorem exhaust_closed (hs : IsClosed s) : exhaust U s = U s :=
  le_antisymm (exhaust_le_iff.mpr fun _ hb => h.mono hb hs) (le_exhaust hs Subset.rfl)


omit [Length C] [Length.Complete C] in
private theorem directed (s : Set X) :
    Directed (· ≤ ·) (fun b : {b // IsClosed b ∧ b ⊆ s} => U b) := by
  rintro ⟨_,hb,hbs⟩ ⟨_,hc,hcs⟩
  exact ⟨⟨_,hb.union hc,union_subset hbs hcs⟩,
    h.mono hb (hb.union hc) subset_union_left, h.mono hc (hb.union hc) subset_union_right⟩

theorem disjoint_exhaust (hd : Disjoint s t) : Disjoint (exhaust U s) (exhaust U t) := by
  rw [disjoint_iff, ← le_bot_iff]
  unfold exhaust
  rw [LengthLattice.inf_iSup _ (h.directed t)]
  refine iSup_le fun c => ?_
  rw [inf_comm, LengthLattice.inf_iSup _ (h.directed s)]
  exact iSup_le fun b => (h.disjoint c.2.1 b.2.1 (hd.symm.mono c.2.2 b.2.2)).le_bot

variable [MeasurableSpace X]

theorem measure_exhaust {μ : Measure X} [μ.WeaklyRegular] [IsFiniteMeasure μ]
    (hμ : ∀ b, IsClosed b → μ b = ENNReal.ofReal (size (U b))) (hs : MeasurableSet s) :
    μ s = ENNReal.ofReal (size (exhaust U s)) := by
  have : Nonempty {b // IsClosed b ∧ b ⊆ s} := ⟨⟨_, isClosed_empty, empty_subset _⟩⟩
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ s)]
  refine Eq.trans ?_ (map_iSup_directed (ENNReal.ofReal_mono.comp size_mono)
    (ENNReal.continuous_ofReal.comp continuous_size) (h.directed s)).symm

  apply le_antisymm
  · exact iSup_le fun b => iSup_le fun hbs => iSup_le fun hb =>
      le_iSup_of_le ⟨b,hb,hbs⟩ (hμ b hb).le
  · exact iSup_le fun b => le_iSup_of_le b <| le_iSup_of_le b.2.2 <| le_iSup_of_le b.2.1
      (hμ _ b.2.1).ge

variable [CompactSpace X] [T2Space X] [BorelSpace X]

theorem exists_of_regular (hr : ClosedRegular U) :
    ∃ E : Events X (End V), E.IsCountablyAdditive ∧ E.measure.Regular ∧
      ∀ s, IsClosed s → E.obj s = U s := by
  obtain ⟨μ,hreg,hμ⟩ := exists_measure h hr
  have hh {s} := h.measure_exhaust (s := s) hμ
  have hx : IsRange (exhaust U) := by
    refine ⟨(h.exhaust_closed isClosed_univ).trans h.univ, fun _ _ _ _ => h.disjoint_exhaust, ?_⟩

    intro s t hs ht hd
    symm
    refine eq_of_le_of_size_le (sup_le (exhaust_mono subset_union_left)
      (exhaust_mono subset_union_right)) <| le_of_eq <|
      (ENNReal.ofReal_eq_ofReal_iff (size_nonneg _) (size_nonneg _)).mp ?_
    rw [← hh (hs.union ht), measure_union hd ht, hh hs, hh ht, ← ENNReal.ofReal_add
      (size_nonneg _) (size_nonneg _), ← size_inf_add_size_sup, (h.disjoint_exhaust hd).eq_bot,
      size_bot, zero_add]
  have hm : ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (size (hx.events.obj s)) :=
    fun _ hs => by rw [hx.obj_events hs, hh hs]
  have ha := hx.events.isCountablyAdditive_of_measure μ hm
  exact ⟨hx.events, ha, ((ha.measure_eq_iff μ).mpr hm).symm ▸ hreg, fun _ hs =>
    (hx.obj_events hs.measurableSet).trans (h.exhaust_closed hs)⟩

end HasClosedLaws



section RegularEvents

variable [MeasurableSpace X] [OpensMeasurableSpace X] {W : C} {E : Events X (End V)}
  {F : Events X (End W)}
omit [Length.Complete C]

namespace IsCountablyAdditive

variable (hE : E.IsCountablyAdditive) [E.measure.WeaklyRegular] {T : Subobject V}
include hE

theorem obj_le_iff_closed (hs : MeasurableSet s) :
    E.obj s ≤ T ↔ ∀ b, IsClosed b → b ⊆ s → E.obj b ≤ T := by
  refine ⟨fun h _ _ hb => (E.obj_mono hb hs).trans h, fun h => ?_⟩
  rw [← inf_eq_left]
  refine eq_of_le_of_size_le inf_le_left ((ENNReal.ofReal_le_ofReal_iff (size_nonneg _)).mp ?_)
  rw [← hE.measure_apply hs, hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  refine iSup_le fun b => iSup_le fun hbs => iSup_le fun hb => ?_
  rw [hE.measure_apply hb.measurableSet]
  exact ENNReal.ofReal_mono (size_mono (le_inf (E.obj_mono hbs hs) (h b hb hbs)))

theorem le_obj_iff_open (hs : MeasurableSet s) :
    T ≤ E.obj s ↔ ∀ b, IsOpen b → s ⊆ b → T ≤ E.obj b := by
  refine ⟨fun h _ hb hsb => h.trans (E.obj_mono hsb hb.measurableSet), fun h => ?_⟩
  rw [← sup_eq_right, eq_comm]
  refine eq_of_le_of_size_le le_sup_right ((ENNReal.ofReal_le_ofReal_iff (size_nonneg _)).mp ?_)
  rw [← hE.measure_apply hs, s.measure_eq_iInf_isOpen]

  refine le_iInf fun b => le_iInf fun hsb => le_iInf fun hb => ?_
  rw [hE.measure_apply hb.measurableSet]
  exact ENNReal.ofReal_mono (size_mono (sup_le (h b hb hsb) (E.obj_mono hsb hb.measurableSet)))

theorem intertwines_of_closed {f : V ⟶ W}
    (h : ∀ s, IsClosed s → (E.obj s).push f ≤ F.obj s) : E.Intertwines F f := by
  rw [intertwines_iff_push_le]
  intro s hs
  rw [Subobject.push_le_iff_le_pull, hE.obj_le_iff_closed hs]
  exact fun _ hb hbs => Subobject.push_le_iff_le_pull.mp ((h _ hb).trans (F.obj_mono hbs hs))

theorem eq_of_closed {F : Events X (End V)} (h : ∀ s, IsClosed s → E.obj s ≤ F.obj s) :
    E = F :=
  eq_of_obj_le fun _ hs => (hE.obj_le_iff_closed hs).mpr fun _ hb hbs =>
    (h _ hb).trans (F.obj_mono hbs hs)


theorem intertwines_of_basis [F.measure.WeaklyRegular] (hF : F.IsCountablyAdditive)
    (hB : IsClosedBasis B) {f : V ⟶ W}
    (h : ∀ s ∈ B, (E.obj (interior s)).push f ≤ F.obj s) :
    E.Intertwines F f := by
  refine hE.intertwines_of_closed fun s hs => ?_
  rw [hF.le_obj_iff_open hs.measurableSet]
  intro t ht hst
  obtain ⟨b,hb,hsb,hbt⟩ := hB.insert hs ht hst
  exact (Subobject.push_mono _ (E.obj_mono hsb isOpen_interior.measurableSet)).trans
    ((h b hb).trans (F.obj_mono hbt ht.measurableSet))


theorem eq_of_basis {F : Events X (End V)} [F.measure.WeaklyRegular]
    (hF : F.IsCountablyAdditive) (hB : IsClosedBasis B)
    (h : ∀ s ∈ B, E.obj (interior s) ≤ F.obj s) : E = F := by
  have hh : E.Intertwines F (𝟙 V) :=
    hE.intertwines_of_basis hF hB fun _ hb => by simpa using h _ hb
  exact eq_of_obj_le fun s _ => by simpa using hh.push_le s

end IsCountablyAdditive

end RegularEvents


section

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace HasClosedLawsOn

variable (h : HasClosedLawsOn B U) (hB : IsClosedBasis B)
include h hB

theorem exists_events :
    ∃ E : Events X (End V), E.IsCountablyAdditive ∧ E.measure.Regular ∧
      (∀ s, IsClosed s → E.obj s = envelope B U s) ∧
      (∀ s ∈ B, E.obj (interior s) ≤ U s ∧ U s ≤ E.obj s) := by
  obtain ⟨E,hE,hr,he⟩ := (h.envelope_laws hB).exists_of_regular fun _ => envelope_idem hB
  refine ⟨E,hE,hr,he,fun s hs => ⟨?_,?_⟩⟩
  · rw [hE.obj_le_iff_closed isOpen_interior.measurableSet]
    intro b hb hbs
    rw [he b hb]
    exact envelope_le hs hbs
  · rw [he s (hB.closed hs)]
    exact h.le_envelope hs

/-- Reconstructed system. -/
def events : Events X (End V) :=
  (h.exists_events hB).choose


theorem isCountablyAdditive : (h.events hB).IsCountablyAdditive :=
  (h.exists_events hB).choose_spec.1

instance regular : (h.events hB).measure.Regular :=
  (h.exists_events hB).choose_spec.2.1

theorem obj_eq_envelope (hs : IsClosed s) : (h.events hB).obj s = envelope B U s :=
  (h.exists_events hB).choose_spec.2.2.1 s hs

theorem obj_interior_le (hs : s ∈ B) : (h.events hB).obj (interior s) ≤ U s :=
  ((h.exists_events hB).choose_spec.2.2.2 s hs).1

theorem le_obj (hs : s ∈ B) : U s ≤ (h.events hB).obj s :=
  ((h.exists_events hB).choose_spec.2.2.2 s hs).2

theorem obj_open (hs : s ∈ B) (ho : IsOpen s) : (h.events hB).obj s = U s :=
  le_antisymm (by simpa [ho.interior_eq] using h.obj_interior_le hB hs) (h.le_obj hB hs)

theorem unique {E : Events X (End V)} [E.measure.WeaklyRegular] (hE : E.IsCountablyAdditive)
    (he : ∀ s ∈ B, U s ≤ E.obj s) :
    h.events hB = E :=
  (h.isCountablyAdditive hB).eq_of_basis hE hB fun _ hs =>
    (h.obj_interior_le hB hs).trans (he _ hs)


end HasClosedLawsOn

end

theorem IsClosedBasis.approx [PerfectlyNormalSpace X] (hB : IsClosedBasis B)
    (hs : IsClosed s) :
    ∃ b : ℕ → Set X, (∀ n, b n ∈ B) ∧ (∀ n, s ⊆ interior (b n)) ∧
      Antitone b ∧ ⋂ n, b n = s := by
  obtain ⟨u,hu,he⟩ := hs.isGδ.eq_iInter_nat
  let N := {b // b ∈ B ∧ s ⊆ interior b}
  have hex (n) (v : N) : ∃ w : N, w.val ⊆ interior v.val ∩ u n := by
    obtain ⟨_,hb,hsb,h⟩ := hB.insert hs (isOpen_interior.inter (hu n))
      (subset_inter v.property.2 (by rw [he]; exact iInter_subset _ n))
    exact ⟨⟨_,hb,hsb⟩,h⟩
  choose f hf using hex
  let a : ℕ → N := Nat.rec ⟨Set.univ, hB.univ_mem, by simp⟩ f
  refine ⟨fun n => (a n).val, fun n => (a n).property.1, fun n => (a n).property.2,
    antitone_nat_of_succ_le fun n =>
      (hf n (a n)).trans (inter_subset_left.trans interior_subset), ?_⟩
  refine Subset.antisymm ?_ (subset_iInter fun n => (a n).property.2.trans interior_subset)
  exact (subset_iInter fun n => (iInter_subset _ (n+1)).trans
    ((hf n (a n)).trans inter_subset_right)).trans he.ge


theorem HasClosedLawsOn.envelope_eq [PerfectlyNormalSpace X]
    (h : HasClosedLawsOn B U) (hB : IsClosedBasis B) (hs : s ∈ B)
    (hc : ∀ b : ℕ → Set X, (∀ n, b n ∈ B) → Antitone b → ⋂ n, b n = s →
      ⨅ n, U (b n) ≤ U s) :
    envelope B U s = U s := by
  obtain ⟨b,hb,hsb,hm,he⟩ := hB.approx (hB.closed hs)
  exact le_antisymm ((le_iInf fun n => envelope_le (hb n) (hsb n)).trans (hc b hb hm he))
    (h.le_envelope hs)

theorem HasClosedLaws.closedRegular [PerfectlyNormalSpace X] (h : HasClosedLaws U)
    (hc : ∀ b : ℕ → Set X, (∀ n, IsClosed (b n)) → Antitone b →
      ⨅ n, U (b n) ≤ U (⋂ n, b n)) :
    ClosedRegular U :=
  fun _ hs => h.envelope_eq isClosedBasis_closed hs fun b hb hm he => by
    rw [← he]
    exact hc b hb hm

theorem HasClosedLaws.reconstruction [PerfectlyNormalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (h : HasClosedLaws U)
    (hc : ∀ b : ℕ → Set X, (∀ n, IsClosed (b n)) → Antitone b →
      ⨅ n, U (b n) ≤ U (⋂ n, b n)) :
    ∃! E : Events X (End V), E.IsCountablyAdditive ∧ ∀ s, IsClosed s → E.obj s = U s := by
  obtain ⟨E,hE,hr,he⟩ := h.exists_of_regular (h.closedRegular hc)

  exact ⟨E,⟨hE,he⟩,fun _ hf => (hE.eq_of_closed fun _ hs =>
    (he _ hs).le.trans (hf.2 _ hs).ge).symm⟩

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
