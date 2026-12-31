module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BarInduction

/-!
# Generic kernel identification

Bridge our kernel definitions with transfer:profile.

* The Borel mask is Boolean, characterized under subband projection by
  the expected cell for rectangles.
* Slot kernel on a finite-valued profile fitting the slot imposes
  vanishing upon restriction to each level mask; pull back these
  kernels under slot evaluations for any finite cover.
* Thus, equivalently, one can recover the kernels using just rectangles
  and rank continuity (bar induction). This explains why the
  candidate method computes the same kernels, regardless of the
  Borel mask construction: they are already determined on bars.

Together with `slot_laws` this gives also all the mask distances
(by `rdist_eq_fit` and the definition using restricted profiles)
and passage to rank limits.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable [LengthComplete R.G] {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {B C : Box L} {w : ℝ} {s s' : Set (TimeGroup G)} {f : Profile G}

omit [LengthComplete R.G] in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.mask_of (l : t.Label G) (B w) (hs : MeasurableSet s) :
    l.mask B w s = l.slotK B w (B.profile.restrict hs.compl) := dite_eq_left hs

omit [LengthComplete R.G] in
lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.mask_compl (l : t.Label G) (B w) (hs : MeasurableSet s) :
    l.mask B w sᶜ = l.slotK B w (B.profile.restrict hs) := by
  rw [l.mask_of _ _ hs.compl]
  congr 1
  ext; simp

include hl ht

lemma mask_univ (B w) : l.mask B w univ = ⊤ := by
  rw [l.mask_of _ _ .univ, ← (hl.slot_laws ht B w).zero]
  congr 1
  ext; simp

lemma mask_empty (B w) : l.mask B w ∅ = ⊥ := by
  rw [l.mask_of _ _ .empty, ← (hl.slot_laws ht B w).profile]
  congr 1
  ext; simp

lemma mask_inter (B w) (hs : MeasurableSet s) (hs' : MeasurableSet s') :
    l.mask B w (s ∩ s') = l.mask B w s ⊓ l.mask B w s' := by
  rw [l.mask_of _ _ (hs.inter hs'), l.mask_of _ _ hs,l.mask_of _ _ hs',
    ← (hl.slot_laws ht B w).sup]
  congr 1
  ext z
  by_cases h : z ∈ s <;> by_cases h' : z ∈ s' <;>
    simp [Set.indicator,h,h',nonneg_apply]

lemma mask_union (B w) (hs : MeasurableSet s) (hs' : MeasurableSet s') :
    l.mask B w (s ∪ s') = l.mask B w s ⊔ l.mask B w s' := by
  rw [l.mask_of _ _ (hs.union hs'), l.mask_of _ _ hs,l.mask_of _ _ hs',
    ← (hl.slot_laws ht B w).inf]
  congr 1
  ext z
  by_cases h : z ∈ s <;> by_cases h' : z ∈ s' <;>
    simp [Set.indicator,h,h',nonneg_apply]

lemma mask_disjoint (B w) (hs : MeasurableSet s) :
    IsCompl (l.mask B w s) (l.mask B w sᶜ) := by
  constructor
  · rw [disjoint_iff, ← hl.mask_inter ht _ _ hs hs.compl, inter_compl_self,hl.mask_empty ht]
  · rw [codisjoint_iff, ← hl.mask_union ht _ _ hs hs.compl, union_compl_self,hl.mask_univ ht]

/-- Restriction to the subband, same age, reads off the (complementary)
rectangle mask from the corresponding cell on the subband. -/
lemma mask_rect_compl (w) (le : C ≤ B) (age : C.age = B.age)
    {s : Set G} (hs : MeasurableSet s) :
    l.mask B w (TimeGroup.rect C.band.lo C.band.hi s)ᶜ = l.test B C w s := by
  rw [l.mask_compl _ _ (TimeGroup.measurableSet_rect hs), ← hl.slot_bar ht w le hs]
  congr 1
  ext z
  rw [coe_restrict]
  by_cases hz : z ∈ TimeGroup.rect C.band.lo C.band.hi s
  · rw [C.bar_mem hs hz, indicator_of_mem hz, Box.profile,
      B.bar_mem _ ⟨(Ioc_subset_Ioc le.1.1 le.1.2) hz.1,mem_univ _⟩, age]
  rw [indicator_of_notMem hz,C.bar_notMem hs hz]

/-- Finite-valued identification. Use a finite list of levels recording
all the positive values. Each level is specified by the box with the same
band and the corresponding age; vanishing is imposed upon restriction to
that box, on the mask for the level set. -/
lemma slot_simple (w) (fit : f ≤ B.profile) (levels : Finset (Box L))
    (band : ∀ C ∈ levels, C.band = B.band)
    (age : ∀ C ∈ levels, C.age ≤ B.age)
    (cover : ∀ z, 0 < f z → ∃ C ∈ levels, f z = C.age) :
    l.slotK B w f = levels.inf fun C =>
      (t.resG B C w).pull (l.mask C w {z | f z = C.age}ᶜ) := by
  have ms (C : Box L) : MeasurableSet {z | f z = C.age} :=
    measurableSet_eq_fun f.measurable measurable_const
  let part (C : Box L) := f.restrict (ms C)
  have join : levels.sup part = f := by
    apply le_antisymm
    · apply Finset.sup_le
      intro C _ z
      simp only [part, coe_restrict]
      unfold indicator; split <;> simp [nonneg_apply]
    · intro z
      by_cases hz : 0 < f z
      · obtain ⟨C,c,e⟩ := cover z hz
        refine le_trans ?_ ((Finset.le_sup (f := part) c) z)
        simp [part,e]
      exact (le_of_not_gt hz).trans (nonneg_apply ..)
  conv => lhs; rw [← join, (hl.slot_laws ht B w).finset_sup]
  refine Finset.inf_congr rfl ?_
  intro C c
  have le : C ≤ B := ⟨le_of_eq (band C c),age C c⟩
  rw [l.mask_compl _ _ (ms C), ← hl.slot_res_fit ht w le]
  · congr 1
    ext z
    simp only [part, coe_restrict]
    by_cases hz : z ∈ {z | f z = C.age}
    · have pos := C.pos.trans_eq (show f z = C.age from hz).symm
      have m := (B.bar_pos_iff _).mp (pos.trans_le (fit z))
      rw [← band C c] at m
      rw [indicator_of_mem hz,indicator_of_mem hz,Box.profile,C.bar_mem _ m]
      exact hz
    rw [indicator_of_notMem hz, indicator_of_notMem hz]
  · intro z
    rw [coe_restrict]
    unfold indicator; split <;> simp [nonneg_apply]

/-- Rectangles and continuity determine the slot kernel. -/
lemma slot_unique (B w) (k : Profile G → (t.S B w).Cut)
    (ck : Continuous k)
    (join : ∀ f g, k (f ⊔ g) = k f ⊓ k g)
    (rect : ∀ C, C ≤ B → ∀ s (hs : MeasurableSet s), k (C.bar hs) = l.test B C w s)
    (fit : f ≤ B.profile) : l.slotK B w f = k f := by
  have K := hl.slot_laws ht B w
  refine Box.bar_induction (P := fun f => l.slotK B w f = k f) ?_ ?_ ?_ fit
  · apply (isClosed_eq K.continuous ck).preimage
    fun_prop
  · intro C le s hs
    rw [hl.slot_bar ht w le hs,rect C le s hs]
  · intro f g _ _ _ hf hg
    rw [K.sup,join,hf,hg]

/-- For a finite band partition covering f, tape kernel is the
intersection of the slot conditions on that partition. -/
lemma kernel_partition (hw : 0 ≤ w) {a b c : ℝ} (hc : 0 < c)
    {s : Finset (FBand L)} (part : FBand.Partition s a b)
    (fit : f ≤ slab a b c) :
    l.kernel w f = s.inf fun I =>
      (t.evG ⟨I,c,hc⟩ w).pull (l.slotK ⟨I,c,hc⟩ w f) := by
  simp only [← hl.kernel_clip ht hw, ← (hl.kernel_laws ht hw).finset_sup,
    part.sup_clip hc fit]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid
