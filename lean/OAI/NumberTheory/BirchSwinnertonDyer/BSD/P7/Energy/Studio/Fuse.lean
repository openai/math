module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import Mathlib.MeasureTheory.Measure.MeasuredSets


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Studio
open P2 SharedCat MeasureTheory Set

section Extend

open scoped symmDiff

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [CompleteSpace L] in
private lemma gap_iff {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {x y : L} (hx : size x = μ.real s) (hy : size y = μ.real t) :
    dist x y = μ.real (s ∆ t) ↔ size (x ⊔ y) = μ.real (s ∪ t) := by
  rw [LengthLattice.dist_eq, show s ∆ t = (s ∪ t) \ (s ∩ t) by ext; simp [mem_symmDiff]; tauto,
    measureReal_sdiff (inter_subset_left.trans subset_union_left) (hs.inter ht)]
  have h := measureReal_union_add_inter (μ := μ) (s := s) ht
  constructor <;> intro e <;> linarith [size_inf_add_size_sup x y]

/-- Extend a dense finite-grid representation via exact gaps. -/
private lemma extend (R : Set α → L → Prop)
    (dense : Dense {s : MeasuredSets μ | ∃ x, R s x})
    (total : R univ ⊤) (meas : ∀ {s x}, R s x → MeasurableSet s)
    (vol : ∀ {s x}, R s x → size x = μ.real s)
    (union : ∀ {s t x y}, R s x → R t y → R (s ∪ t) (x ⊔ y)) :
    ∃ A : Studio L μ, ∀ {s x}, R s x → A.event s = x := by
  classical
  have gap {s t x y} (hs : R s x) (ht : R t y) : dist x y = μ.real (s ∆ t) :=
    (gap_iff (meas hs) (meas ht) (vol hs) (vol ht)).mpr (vol (union hs ht))
  let D := {s : MeasuredSets μ | ∃ x, R s x}
  choose f hf using (fun s : D => s.property)
  have iso : Isometry f := Isometry.of_dist_eq fun s t => gap (hf s) (hf t)
  let g := dense.extend f
  have cont : Continuous g := (dense.uniformContinuous_extend iso.uniformContinuous).continuous
  have lift (s : D) : R s.val (g s.val) := by
    rw [show g s.val = f s from dense.extend_eq iso.continuous s]
    exact hf s
  have mass (s) : size (g s) = μ.real s := dense.denseRange_val.induction_on s
    (isClosed_eq (continuous_size.comp cont) MeasuredSets.lipschitzWith_measureReal.continuous)
    fun a => vol (lift a)
  have dist : ∀ s t, dist (g s) (g t) = dist s t :=
    dense.denseRange_val.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
      fun a b => gap (lift a) (lift b)
  let e (s) := if hs : MeasurableSet s then g ⟨s, hs⟩ else ⊥
  have eq {s x} (hs : R s x) : e s = x := by
    rw [show e s = g ⟨s, meas hs⟩ from _root_.dite_eq_left _]
    have hl : R s _ := lift ⟨⟨s, meas hs⟩, x, hs⟩
    simpa using gap hl hs
  have m {s} (hs : MeasurableSet s) : size (e s) = μ.real s := by
    rw [show e s = g _ from _root_.dite_eq_left hs]; exact mass _
  have u {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      size (e s ⊔ e t) = μ.real (s ∪ t) := by
    apply (gap_iff hs ht (m hs) (m ht)).mp
    unfold e
    rw [_root_.dite_eq_left hs, _root_.dite_eq_left ht, dist]
    rfl
  have mo {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) : e s ≤ e t := by
    rw [← dirDist_eq_zero, dirDist_eq_size_sup_sub, u hs ht, m ht,
      union_eq_self_of_subset_left h, sub_self]
  refine ⟨⟨e, eq total, m, ?_, ?_⟩, eq⟩
  all_goals intro s t hs ht
  · have i := hs.inter ht
    apply eq_of_le_of_size_eq
      (le_inf (mo i hs inter_subset_left) (mo i ht inter_subset_right))
    linarith only [m i, m hs, m ht, u hs ht, size_inf_add_size_sup (e s) (e t),
      measureReal_union_add_inter (μ := μ) (s := s) ht]
  · have i := hs.union ht
    symm
    exact eq_of_le_of_size_eq
      (sup_le (mo hs i subset_union_left) (mo ht i subset_union_right))
      ((u hs ht).trans (m i).symm)

end Extend

open H _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped Score

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {A : Arith} {X Y : A.C}
    (S : Studio (Cut X) μ) (T : Studio (Cut Y) ν)

namespace Fuse

private def rect (a : Set α) (b : Set β) :=
  (a ×ˢ b, S.event a ⊗ₖ T.event b)

local notation "Grid" => Set (α × β) × Cut (X ⊗ Y)
local notation "R" => rect S T

private inductive Tiles : (Set α → Grid) → Prop
  | empty : Tiles ⊥
  | insert {a b f} : MeasurableSet a → MeasurableSet b → Tiles f →
      Tiles (fun s => f s ⊔ R (s ∩ a) b)

private lemma merge {a c : Set α} (ha : MeasurableSet a) (hc : MeasurableSet c) (b) :
    R (a ∪ c) b = R a b ⊔ R c b :=
  Prod.ext (union_prod ..) (by simp only [rect, S.union ha hc, sup_tensorCut]; rfl)

private lemma join (a) {b d : Set β} (hb : MeasurableSet b) (hd : MeasurableSet d) :
    R a (b ∪ d) = R a b ⊔ R a d :=
  Prod.ext (prod_union ..) (by simp only [rect, T.union hb hd, tensorCut_sup]; rfl)

variable {S T} {f g : Set α → Set (α × β) × Cut (X ⊗ Y)} {s t : Set α}

private lemma Tiles.sup (hf : Tiles S T f) (hg : Tiles S T g) : Tiles S T (f ⊔ g) := by
  induction hg with
  | empty => simpa
  | insert ha hb _ ih =>
    convert ih.insert ha hb using 1
    funext s; exact (sup_assoc ..).symm

private lemma Tiles.merge (hf : Tiles S T f) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    f (s ∪ t) = f s ⊔ f t := by
  induction hf with
  | empty => exact (sup_idem _).symm
  | insert ha _ _ ih =>
    dsimp only
    rw [ih, union_inter_distrib_right, Fuse.merge S T (hs.inter ha) (ht.inter ha)]
    ac_rfl

private lemma Tiles.bound (hf : Tiles S T f) (hs : MeasurableSet s) : f s ≤ R s univ := by
  induction hf with
  | empty => exact bot_le
  | insert ha _ _ ih =>
    refine sup_le ih ⟨prod_mono inter_subset_left (subset_univ _), ?_⟩
    exact tensorCut_mono (S.mono (hs.inter ha) hs inter_subset_left) (T.total.symm ▸ le_top)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- To mix the measures on vertical fibers, use zero when their dependence
on the first coordinate is not μ-a.e. measurable. For s-finite ν the fiber
measures depend measurably on the first coordinate. -/
private def gridMeasure (μ : Measure α) (ν : Measure β) : Measure (α × β) :=
  open scoped Classical in
  let f := fun x ↦ ν.map (Prod.mk x)
  Measure.join (if h : AEMeasurable f μ then Measure.mapₗ (h.mk f) μ else 0)

private def good (μ : Measure α) (ν : Measure β) (x : Grid) :=
  MeasurableSet x.1 ∧ size x.2 = (gridMeasure μ ν).real x.1

omit [IsFiniteMeasure μ] in
private lemma good_iff (x : Grid) :
    good μ ν x ↔ MeasurableSet x.1 ∧ size x.2 = (μ.prod ν).real x.1 := by
  have h : AEMeasurable (fun x ↦ ν.map (Prod.mk x)) μ :=
    Measurable.map_prodMk_left.aemeasurable
  simp only [good, gridMeasure, _root_.dite_eq_left h,
    Measure.mapₗ_mk_apply_of_aemeasurable h, Measure.prod, Measure.bind]

private lemma glue (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t)
    {x y} (hx : good μ ν x) (hy : good μ ν y)
    (lx : x ≤ R s univ) (ly : y ≤ R t univ) : good μ ν (x ⊔ y) := by
  rw [good_iff] at hx hy ⊢
  refine ⟨hx.1.union hy.1, ?_⟩
  change size (x.2 ⊔ y.2) = (μ.prod ν).real (x.1 ∪ y.1)
  have d : x.2 ⊓ y.2 = ⊥ := by
    apply bot_unique ((inf_le_inf lx.2 ly.2).trans _)
    simp [rect, ← inf_tensorCut, ← S.inter hs ht, hd.inter_eq, S.empty]
  have h := size_inf_add_size_sup x.2 y.2
  rw [d, size_bot, zero_add] at h
  rw [measureReal_union _ hy.1, ← hx.2, ← hy.2, h]
  exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd (lx.1 ha).1 (ly.1 hb).1

/-- Integrate a grid. To insert a new rectangle split on its first factor.
Strengthened to handle working over any part s of the first marginal,
with a common event u on the second. -/
private lemma Tiles.volume (hf : Tiles S T f) (hs : MeasurableSet s)
    {u} (hu : MeasurableSet u) : good μ ν (f s ⊔ R s u) := by
  induction hf generalizing s u with
  | empty =>
    change good _ _ (⊥ ⊔ _)
    rw [bot_sup_eq]
    rw [good_iff]
    exact ⟨hs.prod hu, by simp [rect, S.mass hs, T.mass hu, Measure.real]⟩
  | @insert a b f ha hb hf ih =>
    have bound {m} (hm : MeasurableSet m) (n) : f m ⊔ R m n ≤ R m univ :=
      sup_le (hf.bound hm)
        ⟨prod_mono Subset.rfl (subset_univ _),
          tensorCut_mono le_rfl (T.total.symm ▸ le_top)⟩
    have hi := hs.inter ha
    have hj := hs.diff ha
    have h : (s ∩ a) ∪ (s \ a) = s := inter_union_sdiff _ _
    have e := hf.merge hi hj
    have d := Fuse.merge S T hi hj u
    rw [h] at e d
    dsimp only
    rw [e, d]
    convert glue hi hj (by exact disjoint_left.mpr fun _ h k => k.2 h.2)
      (ih hi (hb.union hu)) (ih hj hu) (bound hi _) (bound hj _) using 1
    rw [join S T _ hb hu]
    ac_rfl

private lemma semiring : IsSetSemiring (image2 (· ×ˢ ·)
    {a : Set α | MeasurableSet a} {b : Set β | MeasurableSet b}) where
  empty_mem := ⟨_, MeasurableSet.empty, _, MeasurableSet.empty, empty_prod⟩
  inter_mem := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, MeasurableSet.inter ha hc, _, MeasurableSet.inter hb hd, prod_inter_prod.symm⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    use {(a \ c) ×ˢ b, (a ∩ c) ×ˢ (b \ d)}
    rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
    refine ⟨⟨⟨_, MeasurableSet.diff ha hc, _, hb, rfl⟩,
      ⟨_, MeasurableSet.inter ha hc, _, MeasurableSet.diff hb hd, rfl⟩⟩, ?_, ?_⟩
    · have h : Disjoint ((a \ c) ×ˢ b) ((a ∩ c) ×ˢ (b \ d)) :=
        disjoint_left.mpr fun _ h k => h.1.2 k.1.2
      rintro _ (rfl | rfl) _ (rfl | rfl) ne
      exacts [absurd rfl ne, h, h.symm, absurd rfl ne]
    · ext; simp; tauto

end Fuse

open Fuse

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem fuse :
    ∃ F : Studio (Cut (X ⊗ Y)) (μ.prod ν), ∀ {a b}, MeasurableSet a → MeasurableSet b →
      F.event (a ×ˢ b) = S.event a ⊗ₖ T.event b := by
  let P s x := ∃ f, Tiles S T f ∧ f univ = (s, x)
  have vol {s x} (h : P s x) : good μ ν (s, x) := by
    obtain ⟨f, hf, e⟩ := h
    have z : rect S T univ ∅ = ⊥ := Prod.ext prod_empty (by simp [rect, T.empty])
    simpa only [e, z, sup_bot_eq] using hf.volume .univ .empty
  have base {a b} (ha : MeasurableSet a) (hb : MeasurableSet b) :
      P (a ×ˢ b) (S.event a ⊗ₖ T.event b) :=
    ⟨_, Tiles.insert ha hb .empty, by simp [rect]⟩
  have add {s t x y} (h : P s x) (k : P t y) : P (s ∪ t) (x ⊔ y) := by
    obtain ⟨f, hf, e⟩ := h
    obtain ⟨g, hg, d⟩ := k
    exact ⟨_, hf.sup hg, by rw [Pi.sup_apply, e, d]; rfl⟩
  have dense : Dense {s : MeasuredSets (μ.prod ν) | ∃ x, P s x} := by
    apply (dense_of_generateFrom_isSetSemiring semiring
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
        ⟨_, MeasurableSet.univ, _, MeasurableSet.univ, univ_prod_univ⟩, by simp⟩
      generateFrom_prod.symm).mono
    intro s hs
    refine supClosure_min (t := {s | ∃ x, P s x}) ?_ ?_ (mem_preimage.mp hs)
    · rintro _ ⟨_, ha, _, hb, rfl⟩; exact ⟨_, base ha hb⟩
    · rintro _ ⟨_, ha⟩ _ ⟨_, hb⟩; exact ⟨_, add ha hb⟩
  have total : P univ ⊤ := by simpa [S.total, T.total] using base .univ .univ
  simp only [good_iff] at vol
  obtain ⟨F, h⟩ := extend P dense total (fun p => (vol p).1) (fun p => (vol p).2) add
  exact ⟨F, fun ha hb => h (base ha hb)⟩

theorem fuse_flag :
    ∃ F : Studio (Cut (X ⊗ Y)) (μ.prod ν), ∀ {f : α → ℝ} {g : β → ℝ},
      Measurable f → Measurable g →
      F.flag (fun z => f z.1 + g z.2) = S.flag f ⊠ₛ T.flag g := by
  obtain ⟨F, h⟩ := fuse S T
  refine ⟨F, fun {f g} hf hg => ?_⟩
  have hf' : Measurable ((f ∘ Prod.fst) : α × β → ℝ) := hf.comp measurable_fst
  have hg' : Measurable ((g ∘ Prod.snd) : α × β → ℝ) := hg.comp measurable_snd
  refine (F.flag_add hf' hg').trans ?_
  rw [Score.boxtimes]
  congr 1
  · ext1 r
    rw [F.level hf', Score.level_leftCy, S.level hf, preimage_comp, ← prod_univ,
      h (hf measurableSet_Ici) .univ, T.total]
  · ext1 r
    rw [F.level hg', Score.level_rightCy, T.level hg, preimage_comp, ← univ_prod,
      h .univ (hg measurableSet_Ici), S.total]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Studio
