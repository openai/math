module

public import OAI.NumberTheory.Langlands.Profile.Paste
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-! Induction for profiles on a box: bars, disjoint unions, and closure. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

open Set Profile
open scoped NNReal

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] {L : ℝ}

section
variable (B : Box L) {s : Set G} (hs : MeasurableSet s) {u : Set (TimeGroup G)}

private lemma bar_restrict_aux (hu : MeasurableSet u) {t : Set G} (ht : MeasurableSet t)
    (hts : t ⊆ s) (a b : ℝ) (ha : B.band.lo ≤ a) (hb : b ≤ B.band.hi)
    (H : ∀ z, (z ∈ u ∧ (z.1.toAdd ∈ B.band.region ∧ z.2 ∈ s)) ↔
      z.1.toAdd ∈ Ioc a b ∧ z.2 ∈ t) :
    ∃ C : Box L, C ≤ B ∧ ∃ v : Set G, v ⊆ s ∧
      ∃ hv, (B.bar hs).restrict hu = C.bar (s := v) hv := by
  by_cases hab : a < b
  · let C := B.withBand ⟨a,b,hab,(sub_le_sub hb ha).trans B.band.short⟩
    refine ⟨C,⟨⟨ha,hb⟩,le_rfl⟩,t,hts,ht,?_⟩
    ext z
    rw [coe_restrict]
    by_cases hz : z.1.toAdd ∈ C.band.region ∧ z.2 ∈ t
    · rw [indicator_of_mem ((H z).mpr hz).1, bar_mem _ _ ((H z).mpr hz).2, C.bar_mem _ hz]
      rfl
    rw [C.bar_notMem _ hz]
    by_cases hx : z ∈ u
    · rw [indicator_of_mem hx, bar_notMem]
      exact fun h => hz ((H z).mp ⟨hx,h⟩)
    exact indicator_of_notMem hx _
  refine ⟨B,le_rfl,∅,empty_subset _,.empty,?_⟩
  rw [bar_empty]
  ext z
  rw [coe_restrict]
  by_cases hx : z ∈ u
  · rw [indicator_of_mem hx]
    refine bar_notMem _ _ (fun h => ?_)
    have hw := ((H z).mp ⟨hx,h⟩).1
    exact hab (hw.1.trans_le hw.2)
  exact indicator_of_notMem hx _

lemma bar_restrict (hu : MeasurableSet u) (h : IsPrimitive u ∨ IsPrimitive uᶜ) :
    ∃ C : Box L, C ≤ B ∧ ∃ v : Set G, v ⊆ s ∧
      ∃ hv, (B.bar hs).restrict hu = C.bar (s := v) hv := by
  rcases h with (⟨x,rfl⟩ | ⟨t,ht,rfl⟩) | (⟨x,hx⟩ | ⟨t,ht,he⟩)
  · refine B.bar_restrict_aux hs hu hs subset_rfl _ (min _ x) le_rfl (min_le_left ..) ?_
    intro z
    simp only [mem_ofPred, FBand.region, mem_Ioc, le_min_iff]
    tauto
  · refine B.bar_restrict_aux hs hu (hs.inter ht) inter_subset_left _ _ le_rfl le_rfl ?_
    intro z
    simp only [mem_preimage, FBand.region, mem_inter_iff]
    tauto
  · refine B.bar_restrict_aux hs hu hs subset_rfl (max _ x) _ (le_max_left ..) le_rfl ?_
    intro z
    rw [← compl_compl u, hx]
    simp only [mem_compl_iff, mem_ofPred, not_le, FBand.region, mem_Ioc, max_lt_iff]
    tauto
  · refine B.bar_restrict_aux hs hu (hs.inter ht.compl) inter_subset_left _ _ le_rfl le_rfl ?_
    intro z
    rw [← compl_compl u, he]
    simp only [mem_compl_iff, mem_preimage, FBand.region, mem_inter_iff]
    tauto

lemma bar_smul (c : ℝ≥0) (hc : c ≤ 1) :
    ∃ C : Box L, C ≤ B ∧ ∃ v : Set G, ∃ hv, c • B.bar hs = C.bar (s := v) hv := by
  rcases eq_or_ne c 0 with rfl | hc'
  · exact ⟨B,le_rfl,∅,.empty,by rw [zero_smul, bar_empty]⟩
  have hcpos : 0 < (c:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hc'
  let C : Box L := ⟨B.band,c * B.age,mul_pos hcpos B.pos⟩
  refine ⟨C, ⟨le_rfl,mul_le_of_le_one_left B.pos.le hc⟩,s,hs,?_⟩
  ext z
  change (c:ℝ) * B.bar hs z = _
  by_cases hz : z.1.toAdd ∈ B.band.region ∧ z.2 ∈ s
  · rw [bar_mem _ _ hz, C.bar_mem _ hz]
  rw [bar_notMem _ _ hz, C.bar_notMem _ hz, mul_zero]

end

omit [CompactSpace G] in
private lemma paste_inf (f g k : Profile G) {u} (hu : MeasurableSet u) :
    f.paste g hu ⊓ k =
      (f ⊓ k.restrict hu) ⊔ (g ⊓ k.restrict hu.compl) ∧
    Disjoint (f ⊓ k.restrict hu) (g ⊓ k.restrict hu.compl) := by
  constructor
  · ext z
    by_cases hz : z ∈ u <;> simp [paste, hz]
  rw [disjoint_iff_inf_le]
  intro z
  change _ ≤ (0 : ℝ)
  by_cases hz : z ∈ u <;> simp [hz]

variable [Group G] [BorelSpace G] [IsTopologicalGroup G]

/-- Induction using subbox bars, disjoint unions and limits. -/
lemma bar_induction {B : Box L} {P : Profile G → Prop}
    (hc : IsClosed {f | P (f ⊓ B.profile)})
    (hb : ∀ C : Box L, C ≤ B → ∀ (s : Set G) (hs : MeasurableSet s), P (C.bar hs))
    (hd : ∀ f g, f ≤ B.profile → g ≤ B.profile → Disjoint f g → P f → P g → P (f ⊔ g))
    {f} (hf : f ≤ B.profile) : P f := by
  let Q (f : Profile G) := ∀ C : Box L, C ≤ B →
    ∀ (s : Set G) (hs : MeasurableSet s), P (f ⊓ C.bar hs)
  suffices H : Q f by
    rw [← inf_eq_left.mpr hf]
    exact H B le_rfl _ .univ
  refine paste_induction (P := Q) ?_ ?_ ?_ hf
  · simp only [Q, ofPred_forall]
    refine isClosed_iInter fun C => isClosed_iInter fun h => isClosed_iInter fun s =>
      isClosed_iInter fun hs => ?_
    have hk := (bar_le_profile hs).trans (profile_mono h)
    simpa only [preimage_ofPred_eq, inf_assoc, inf_eq_left.mpr hk] using
      hc.preimage (continuous_id'.inf (continuous_const (y := C.bar hs)))
  · intro u hu f g pf pg hm C h s hs
    obtain ⟨e,d⟩ := paste_inf f g (C.bar hs) hm
    obtain ⟨C₁,h₁,t₁,_,ht₁,e₁⟩ := C.bar_restrict hs hm (.inl hu)
    obtain ⟨C₂,h₂,t₂,_,ht₂,e₂⟩ := C.bar_restrict hs hm.compl (.inr (by rwa [compl_compl]))
    rw [e,e₁,e₂]
    rw [e₁,e₂] at d
    exact hd _ _
      (inf_le_right.trans ((bar_le_profile ht₁).trans (profile_mono (h₁.trans h))))
      (inf_le_right.trans ((bar_le_profile ht₂).trans (profile_mono (h₂.trans h))))
      d (pf C₁ (h₁.trans h) _ _) (pg C₂ (h₂.trans h) _ _)
  · intro c hc C h s hs
    obtain ⟨D,hD,t,ht,e⟩ := B.bar_smul (G := G) .univ c hc
    rw [profile,e]
    rcases bar_inf ht hs D C with he | ⟨E,_,hE,he⟩
    · rw [he, ← B.bar_empty]
      exact hb B le_rfl _ _
    rw [he]
    exact hb E (hE.trans h) _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
