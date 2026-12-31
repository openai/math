module

public import Mathlib.MeasureTheory.Measure.Real
public import OAI.NumberTheory.Langlands.CutMetric
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Spreading rectangular contact
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet Set MeasureTheory _root_.Filter
open scoped Topology

variable {S : RankPP Mat} {X : Type} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
lemma close_mass (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (c : ℝ) {s} (hs : MeasurableSet s) {ε : ℝ} (he : 0 < ε) :
    ∃ K ⊆ s, IsCompact K ∧ c * μ.real s < c * μ.real K + ε := by
  rcases le_or_gt c 0 with h|h
  · exact ⟨∅, empty_subset _, isCompact_empty, by
      simpa using (mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ μ.real s from measureReal_nonneg)).trans_lt he⟩
  obtain ⟨K,hK,hc,hw⟩ := hs.exists_isCompact_lt_add (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr (div_pos he h)).ne'
  have := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (by finiteness)).mpr hw
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨K,hK,hc,?_⟩
  simpa [measureReal_def, mul_add, mul_div_cancel₀ _ h.ne'] using (mul_lt_mul_of_pos_left this h)

omit [MeasurableSpace X] [BorelSpace X] in
lemma compact_join [T3Space X] {K} (hK : IsCompact K) (p : Set X → Prop) (h0 : p ∅)
    (hjoin : ∀ {A B}, IsCompact A → IsCompact B → p A → p B → p (A ∪ B))
    (hloc : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∀ C ⊆ s, IsCompact C → p C) : p K := by
  have aux : ∃ C ⊆ K, K ⊆ C ∧ IsCompact C ∧ p C := by
    apply hK.induction_on (p := fun t => ∃ C ⊆ K, t ⊆ C ∧ IsCompact C ∧ p C)
    · exact ⟨∅, empty_subset _, .rfl, isCompact_empty, h0⟩
    · rintro _ _ h ⟨_,h₁,h₂,h₃⟩; exact ⟨_,h₁,h.trans h₂,h₃⟩
    · rintro _ _ ⟨_,a,b,c,d⟩ ⟨_,a',b',c',d'⟩
      exact ⟨_, union_subset a a', union_subset_union b b', c.union c', hjoin c c' d d'⟩
    · intro x hx
      obtain ⟨s,hs,h⟩ := hloc x hx
      obtain ⟨U,n,c,i⟩ := exists_mem_nhds_isClosed_subset hs
      exact ⟨K ∩ U, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds n),
        _, inter_subset_left, .rfl, hK.inter_right c, h _ (inter_subset_right.trans i)
          (hK.inter_right c)⟩
  obtain ⟨_,h,i,_,hp⟩ := aux
  rwa [h.antisymm i] at hp

/-- A family of cuts additive on disjoint patches. -/
structure Stroke (μ : Measure X) (f : Set X → Cut S) (c : ℝ) : Prop where
  rk {s} : MeasurableSet s → (f s).rk = c * μ.real s
  union {s t} : MeasurableSet s → MeasurableSet t → f (s ∪ t) = f s ⊔ f t

namespace Stroke

variable {μ : Measure X} {f : Set X → Cut S} {c : ℝ} (h : Stroke μ f c)

include h

omit [TopologicalSpace X] [BorelSpace X] in
lemma empty : f ∅ = ⊥ := by
  apply le_bot_iff.mp
  rw [← Cut.gap_nonpos]
  simp [h.rk]

omit [TopologicalSpace X] [BorelSpace X] in
lemma mono {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (i : s ⊆ t) : f s ≤ f t := by
  rw [← sup_eq_right, ← h.union hs ht, union_eq_self_of_subset_left i]

lemma spread [T2Space X] [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {s} (hs : MeasurableSet s) {R} (w : ∀ K ⊆ s, IsCompact K → f K ≤ R) :
    f s ≤ R := by
  rw [← Cut.gap_nonpos]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨K,hK,hc,hw⟩ := close_mass μ c hs he
  calc
    _ ≤ (f s).gap (f K) := Cut.gap_anti_right (w _ hK hc) _
    _ ≤ _ := by
      rw [Cut.gap_of_ge (h.mono hc.measurableSet hs hK), h.rk hs,
        h.rk hc.measurableSet]
      linarith

end Stroke

lemma spread_pair [T3Space X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {f : Set X → Set X → Cut S}
    (left : ∀ t, MeasurableSet t → ∃ c, Stroke μ (f · t) c)
    (right : ∀ s, MeasurableSet s → ∃ c, Stroke μ (f s) c)
    {s t} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {R} (loc : ∀ x ∈ s, ∀ y ∈ t, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      ∀ {A B}, A ⊆ U → B ⊆ V → IsCompact A → IsCompact B → f A B ≤ R) :
    f s t ≤ R := by
  refine (left _ ht).choose_spec.spread hs (fun K hk kc =>
    (right _ kc.measurableSet).choose_spec.spread ht fun H hh hc => ?_)
  have L (B) (c : IsCompact B) := (left B c.measurableSet).choose_spec
  have r := (right _ kc.measurableSet).choose_spec
  refine compact_join hc (fun B => f K B ≤ R)
    (r.empty.trans_le bot_le) ?_ (fun y hy => ?_)
  · intro _ _ c d e g
    rw [r.union c.measurableSet d.measurableSet]
    exact sup_le e g
  · refine compact_join kc
      (fun A => ∃ V ∈ 𝓝 y, ∀ B ⊆ V, IsCompact B → f A B ≤ R) ?_ ?_ ?_
    · exact ⟨_, univ_mem, fun _ _ c => (L _ c).empty.trans_le bot_le⟩
    · rintro _ _ c d ⟨_,v,h⟩ ⟨_,v',h'⟩
      refine ⟨_, inter_mem v v', fun B i e => ?_⟩
      rw [(L _ e).union c.measurableSet d.measurableSet]
      exact sup_le (h _ (i.trans inter_subset_left) e) (h' _ (i.trans inter_subset_right) e)
    · intro x hx
      obtain ⟨U,u,V,v,w⟩ := loc x (hk hx) y (hh hy)
      exact ⟨U,u,fun _ a ca => ⟨V,v,fun _ b cb => w a b ca cb⟩⟩

section Split

variable {ι : Type} (s : Finset ι) (c : ι → Cut S)

lemma rk_sup_le_sum : (s.sup c).rk ≤ ∑ i ∈ s, (c i).rk := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (Cut.rk_sup_le ..).trans (add_le_add le_rfl ih)

variable (r : ι → Cut S) (M : Set (ι × ι))

open Classical in
def selected (i : ι) := s.filter (fun j => (i,j) ∈ M)


/-- Column span from marked cells clipped to a row. -/
def piece (i : ι) : Cut S :=
  r i ⊓ (selected s M i).sup c

def mix : Cut S := s.sup (piece s c r M)

lemma le_mix {i j} (hi : i ∈ s) (hj : j ∈ s) (h : (i,j) ∈ M) :
    r i ⊓ c j ≤ mix s c r M := by
  classical
  apply le_trans _ (Finset.le_sup (f := piece s c r M) hi)
  exact inf_le_inf le_rfl (Finset.le_sup (f := c) (Finset.mem_filter.mpr ⟨hj, h⟩))

lemma mix_bound :
    (mix s c r M).rk + (mix s c r Mᶜ).rk ≤
    (∑ i ∈ s, (r i).rk) + s.card * ((∑ i ∈ s, (c i).rk) - (s.sup c).rk) := by
  classical
  refine (add_le_add (rk_sup_le_sum ..) (rk_sup_le_sum ..)).trans ?_
  rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let L := selected s M i
  let R := selected s Mᶜ i
  have union : L ∪ R = s := by ext; simp [L, R, selected]; tauto
  have dis : Disjoint L R := by
    simp [Finset.disjoint_left,L, R, selected]; aesop
  change (r i ⊓ L.sup c).rk + (r i ⊓ R.sup c).rk ≤ _
  rw [← Cut.rk_sup_add_rk_inf]
  refine add_le_add (Cut.rk_mono (sup_le inf_le_left inf_le_left)) ?_
  calc
    _ ≤ (L.sup c ⊓ R.sup c).rk := Cut.rk_mono (inf_le_inf inf_le_right inf_le_right)
    _ ≤ _ := by
      rw [← union, Finset.sum_union dis, Finset.sup_union, Cut.rk_inf]
      exact sub_le_sub (add_le_add (rk_sup_le_sum ..) (rk_sup_le_sum ..)) le_rfl

end Split

end OAI.NumberTheory.Langlands.BlochKato.Spines
