module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Intensity
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle

/-!
# Finding support in a rectangle

A rank on measurable rectangles in phase space is separately monotone,
subadditive and dominated by a finite measure (here coming from a profile).
Any rectangle with positive rank contains an actual pair in the topological
support: first use inner regularity and subadditivity to get compact
subsets with positive rank, then compactness in each coordinate.
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support

open Set MeasureTheory

variable {G : QGroup}

/-- Laws per coordinate. -/
public structure Half (r : Set (Z G) → ℝ) : Prop where
  mono {m n} : MeasurableSet m → MeasurableSet n → m ⊆ n → r m ≤ r n
  subadd {m n} : MeasurableSet m → MeasurableSet n → Disjoint m n →
    r (m ∪ n) ≤ r m + r n
  bound : ∃ (i : Intensity G) (P : Profile G) (c : ℝ), 0 < c ∧
    ∀ {m}, MeasurableSet m → r m ≤ c * i.m (P.piece m)

namespace Half

variable {r : Set (Z G) → ℝ} (h : Half r)
include h

theorem exists_measure : ∃ (ν : Measure (Z G)) (c : ℝ), IsFiniteMeasure ν ∧ 0 < c ∧
    ∀ {m}, MeasurableSet m → r m ≤ c * ν.real m := by
  obtain ⟨i,P,c,hc,hi⟩ := h.bound
  have : IsFiniteMeasure (i.μ.restrict P.hypo) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (i.finite P)⟩
  refine ⟨(i.μ.restrict P.hypo).map Prod.fst,c,inferInstance,hc,fun {m} hm ↦ ?_⟩
  rw [Measure.real, Measure.map_apply measurable_fst hm,
    Measure.restrict_apply (measurable_fst hm), inter_comm, ← P.hypo_piece hm]
  exact hi hm

theorem empty : r ∅ ≤ 0 := by
  obtain ⟨ν,c,-,-,hi⟩ := h.exists_measure
  simpa using hi MeasurableSet.empty

theorem union {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    r (m ∪ n) ≤ r m + r n := by
  rw [← union_sdiff_self]
  exact (h.subadd hm (hn.diff hm) disjoint_sdiff_right).trans
    (by gcongr; exact h.mono (hn.diff hm) hn sdiff_subset)

theorem compact {m} (hm : MeasurableSet m) (hr : 0 < r m) :
    ∃ K, K ⊆ m ∧ IsCompact K ∧ 0 < r K := by
  obtain ⟨ν,c,_,hc,hi⟩ := h.exists_measure
  obtain ⟨K,hK,cp,b⟩ := hm.exists_isCompact_sdiff_lt (measure_ne_top ν m)
    (ENNReal.ofReal_pos.mpr (div_pos hr hc)).ne'
  refine ⟨K,hK,cp,?_⟩
  have hK' := cp.measurableSet
  have q : r (m \ K) < r m := (hi (hm.diff hK')).trans_lt
    ((lt_div_iff₀' hc).mp (ENNReal.toReal_lt_of_lt_ofReal b))
  have u := h.union hK' (hm.diff hK')
  rw [union_sdiff_self, union_eq_self_of_subset_left hK] at u
  linarith

end Half

/-- Compactness for ideals of open sets. -/
theorem point {K : Set (Z G)} (hK : IsCompact K) (Bad : Set (Z G) → Prop)
    (emp : Bad ∅)
    (union : ∀ U V, IsOpen U → IsOpen V → Bad U → Bad V → Bad (U ∪ V))
    (good : ∀ U, IsOpen U → K ⊆ U → ¬Bad U) :
    ∃ a ∈ K, ∀ U, IsOpen U → a ∈ U → ¬Bad U := by
  by_contra! h
  have cover : ∃ U, IsOpen U ∧ K ⊆ U ∧ Bad U := by
    apply hK.induction_on (p := fun S ↦ ∃ U, IsOpen U ∧ S ⊆ U ∧ Bad U)
    · exact ⟨_,isOpen_empty,subset_rfl,emp⟩
    · rintro _ _ hs ⟨U,ho,ht,b⟩; exact ⟨U,ho,hs.trans ht,b⟩
    · rintro _ _ ⟨U,hu,hs,b⟩ ⟨V,hv,ht,c⟩
      exact ⟨_,hu.union hv,union_subset_union hs ht,union U V hu hv b c⟩
    · intro a ha
      obtain ⟨U,hu,hau,b⟩ := h a ha
      exact ⟨U,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hau),U,hu,subset_rfl,b⟩
  obtain ⟨U,ho,hs,b⟩ := cover
  exact good U ho hs b

theorem Half.point {r : Set (Z G) → ℝ} (h : Half r)
    {K} (hk : IsCompact K) (hr : 0 < r K) :
    ∃ a ∈ K, ∀ U, IsOpen U → a ∈ U → 0 < r U := by
  simp only [← not_le]
  refine Support.point hk (fun U ↦ r U ≤ 0) h.empty (fun U V hu hv b c ↦ ?_)
    (fun U hu hs ↦ ?_)
  · exact (h.union hu.measurableSet hv.measurableSet).trans (add_nonpos b c)
  · exact (hr.trans_le (h.mono hk.measurableSet hu.measurableSet hs)).not_ge

public theorem rectangle (r : Set (Z G) → Set (Z G) → ℝ)
    (left : ∀ n, Half (r · n)) (right : ∀ m, Half (r m))
    {m n} (hm : MeasurableSet m) (hn : MeasurableSet n) (hr : 0 < r m n) :
    ∃ a ∈ m, ∃ b ∈ n, ∀ U V, IsOpen U → IsOpen V → a ∈ U → b ∈ V → 0 < r U V := by
  obtain ⟨K,sk,hk,p⟩ := (left n).compact hm hr
  obtain ⟨L,sl,hl,q⟩ := (right K).compact hn p
  obtain ⟨a,ha,pa⟩ := (left L).point hk q
  let Bad (V : Set (Z G)) := ∃ U, IsOpen U ∧ a ∈ U ∧ r U V ≤ 0
  have hmono (V U T) (hu : IsOpen U) (ht : IsOpen T) (s : T ⊆ U)
      (h : r U V ≤ 0) : r T V ≤ 0 :=
    ((left V).mono ht.measurableSet hu.measurableSet s).trans h
  have emp : Bad ∅ := ⟨_,isOpen_univ,mem_univ a,(right _).empty⟩
  have union : ∀ V V', IsOpen V → IsOpen V' → Bad V → Bad V' → Bad (V ∪ V') := by
    rintro V V' hv hv' ⟨U,hu,au,b⟩ ⟨U',hu',au',b'⟩
    refine ⟨_,hu.inter hu',⟨au,au'⟩,?_⟩
    exact ((right _).union hv.measurableSet hv'.measurableSet).trans (add_nonpos
      (hmono _ _ _ hu (hu.inter hu') inter_subset_left b)
      (hmono _ _ _ hu' (hu.inter hu') inter_subset_right b'))
  have good : ∀ V, IsOpen V → L ⊆ V → ¬ Bad V := by
    rintro V hv hs ⟨U,hu,au,b⟩
    exact (pa U hu au).not_ge
      (((right U).mono hl.measurableSet hv.measurableSet hs).trans b)
  obtain ⟨b,hb,pb⟩ := point hl Bad emp union good
  exact ⟨a, sk ha, b, sl hb, fun U V hu hv au bv ↦
    lt_of_not_ge (fun h ↦ pb V hv bv ⟨U,hu,au,h⟩)⟩

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.Support
