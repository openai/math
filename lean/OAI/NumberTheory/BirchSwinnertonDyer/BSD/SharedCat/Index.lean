module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFr
public import Mathlib.Data.Fintype.Prod


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

variable {I : Type*} [LinearOrder I]

/-- Faces of the deleted join of simplices on `J` and `K`. The two parts are called
source and target; no label may occur as both a source and a target vertex in a
single face. -/
structure Mix (J K : Finset I) where
  src : Finset I
  tgt : Finset I
  src_sub : src ⊆ J
  tgt_sub : tgt ⊆ K
  disjoint : Disjoint src tgt
  nonempty : (src ∪ tgt).Nonempty
  /-- Union (stored to make fold on pure faces definitionally the inclusion). -/
  label : Finset I
  label_eq : label = src ∪ tgt

namespace Mix

variable {J K : Finset I}

@[ext] lemma ext {x y : Mix J K} (h : x.src = y.src) (g : x.tgt = y.tgt) : x = y := by
  have l : x.label = y.label := by rw [x.label_eq,y.label_eq,h,g]
  cases x; cases y
  simp_all

instance : PartialOrder (Mix J K) :=
  PartialOrder.lift (fun x => (x.src, x.tgt)) <| fun _ _ e => ext (congrArg Prod.fst e) (congrArg Prod.snd e)

instance : Finite (Mix J K) :=
  Finite.of_injective (fun x =>
    ((⟨x.src, Finset.mem_powerset.mpr x.src_sub⟩ : ↥J.powerset),
     (⟨x.tgt, Finset.mem_powerset.mpr x.tgt_sub⟩ : ↥K.powerset))) (by intro x y; simp; exact fun h g => ext h g)

lemma le_def {x y : Mix J K} : x ≤ y ↔ x.src ⊆ y.src ∧ x.tgt ⊆ y.tgt := .rfl

lemma nonempty_label (x : Mix J K) : x.label.Nonempty := by rw [x.label_eq]; exact x.nonempty

lemma label_mono : Monotone (label (J := J) (K := K)) :=
  fun x y h => show x.label ≤ y.label from by rw [x.label_eq,y.label_eq]; exact Finset.union_subset_union h.1 h.2

@[simp] lemma card_label (x : Mix J K) : x.label.card = x.src.card + x.tgt.card :=
  by rw [x.label_eq]; exact Finset.card_union_of_disjoint x.disjoint

lemma le_iff_of_le {x y z : Mix J K} (hx : x ≤ z) (hy : y ≤ z) :
    x ≤ y ↔ x.label ≤ y.label := by
  refine ⟨fun h => label_mono h, fun h => ⟨?_, ?_⟩⟩
  all_goals rw [x.label_eq,y.label_eq] at h
  · intro i hi
    refine (Finset.mem_union.mp (h (Finset.mem_union_left _ hi))).resolve_right ?_
    exact fun h' => Finset.disjoint_left.mp z.disjoint (hx.1 hi) (hy.2 h')
  · intro i hi
    refine (Finset.mem_union.mp (h (Finset.mem_union_right _ hi))).resolve_left ?_
    exact fun h' => Finset.disjoint_left.mp z.disjoint (hy.1 h') (hx.2 hi)

lemma label_injOn (z : Mix J K) : Set.InjOn label (Set.Iic z) :=
  fun _ hx _ hy e => le_antisymm ((le_iff_of_le hx hy).mpr e.le) ((le_iff_of_le hy hx).mpr e.ge)

lemma label_exists {z : Mix J K} {t : Finset I} (ht : t ⊆ z.label) (ht' : t.Nonempty) :
    ∃ x ≤ z, x.label = t := by
  have he : t ∩ z.src ∪ t ∩ z.tgt = t := by
    rw [z.label_eq] at ht
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr ht]

  let x : Mix J K :=
    { src := t ∩ z.src
      tgt := t ∩ z.tgt
      src_sub := Finset.inter_subset_right.trans z.src_sub
      tgt_sub := Finset.inter_subset_right.trans z.tgt_sub
      disjoint := z.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      label := _
      label_eq := rfl
      nonempty := by rw [he]; exact ht' }
  exact ⟨x, ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩, he⟩

/-- Deleted join cell, with incidence numbers given by sorting by label. -/
def cell (J K : Finset I) : Cell (Mix J K) :=
  (cube I).localPull label (by
    intro x z hx
    refine ⟨label_mono.mapsTo_Icc, (label_injOn z).mono Set.Icc_subset_Iic_self, ?_⟩
    rintro t ⟨ht₁, ht₂⟩
    obtain ⟨y, hy, rfl⟩ := label_exists ht₂ (x.nonempty_label.mono ht₁)
    exact ⟨y, ⟨(le_iff_of_le hx hy).mpr ht₁, hy⟩, rfl⟩)

@[simp] lemma cell_deg (x : Mix J K) : (cell J K).deg x = x.label.card := rfl

lemma cell_inc {x y : Mix J K} (h : x ≤ y) :
    (cell J K).inc x y = (cube I).inc x.label y.label := _root_.ite_eq_left h

/-- Pure source inclusion. -/
def source (J K : Finset I) : Faces J ↪o Mix J K where
  toFun t := ⟨t.1, ∅, t.2.1, by simp, by simp, by simpa using t.2.2, t.1, by simp⟩
  inj' := fun _ _ h => Subtype.ext (congrArg src h)
  map_rel_iff' := by simp [le_def]

@[simp] lemma source_src (t : Faces J) : (source J K t).src = t.1 := rfl
@[simp] lemma source_tgt (t : Faces J) : (source J K t).tgt = ∅ := rfl
@[simp] lemma source_label (t : Faces J) : (source J K t).label = t.1 := rfl

@[simp] lemma mem_range_source {x : Mix J K} :
    x ∈ Set.range (source J K) ↔ x.tgt = ∅ := by
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · intro h
    exact ⟨⟨x.src, x.src_sub, by simpa [h] using x.nonempty⟩, Mix.ext rfl h.symm⟩

lemma lower_source : IsLowerSet (Set.range (source J K)) := by
  intro x y h hx
  rw [mem_range_source] at *
  exact Finset.subset_empty.mp (hx ▸ h.2)

/-- Pure target inclusion. -/
def target (J K : Finset I) : Faces K ↪o Mix J K where
  toFun t := ⟨∅, t.1, by simp, t.2.1, by simp, by simpa using t.2.2, t.1, by simp⟩
  inj' := fun _ _ h => Subtype.ext (congrArg tgt h)
  map_rel_iff' := by simp [le_def]

@[simp] lemma target_tgt (t : Faces K) : (target J K t).tgt = t.1 := rfl
@[simp] lemma target_src (t : Faces K) : (target J K t).src = ∅ := rfl
@[simp] lemma target_label (t : Faces K) : (target J K t).label = t.1 := rfl

@[simp] lemma mem_range_target {x : Mix J K} :
    x ∈ Set.range (target J K) ↔ x.src = ∅ := by
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · intro h
    exact ⟨⟨x.tgt, x.tgt_sub, by simpa [h] using x.nonempty⟩, Mix.ext h.symm rfl⟩

lemma lower_target : IsLowerSet (Set.range (target J K)) := by
  intro x y h hx
  rw [mem_range_target] at *
  exact Finset.subset_empty.mp (hx ▸ h.1)

variable {J' K' : Finset I}

/-- Inclusion of deleted joins. -/
def incl (hj : J ⊆ J') (hk : K ⊆ K') : Mix J K ↪o Mix J' K' where
  toFun x := ⟨x.src, x.tgt, x.src_sub.trans hj, x.tgt_sub.trans hk, x.disjoint, x.nonempty, x.label, x.label_eq⟩
  inj' := by rintro ⟨⟩ ⟨⟩; simp
  map_rel_iff' := Iff.rfl

section

variable (hj : J ⊆ J') (hk : K ⊆ K')

@[simp] lemma incl_src (x : Mix J K) : (incl hj hk x).src = x.src := rfl
@[simp] lemma incl_tgt (x : Mix J K) : (incl hj hk x).tgt = x.tgt := rfl
@[simp] lemma incl_label (x : Mix J K) : (incl hj hk x).label = x.label := rfl

lemma lower_incl : IsLowerSet (Set.range (incl hj hk)) := by
  rintro _ x h ⟨y,rfl⟩
  exact ⟨⟨x.src, x.tgt, h.1.trans y.src_sub, h.2.trans y.tgt_sub, x.disjoint, x.nonempty, x.label, x.label_eq⟩, rfl⟩

end

variable {L : Finset I} (hj : J ⊆ L) (hk : K ⊆ L)

/-- Collapse to an ordinary simplex by taking labels. -/
def fold (hj : J ⊆ L) (hk : K ⊆ L) : Mix J K → Faces L :=
  fun x => ⟨x.label,
    by rw [x.label_eq]; exact Finset.union_subset (x.src_sub.trans hj) (x.tgt_sub.trans hk),
    x.nonempty_label⟩

@[simp] lemma fold_val (x : Mix J K) : (fold hj hk x).1 = x.label := rfl

lemma monotone_fold : Monotone (fold hj hk) := fun _ _ h => label_mono h

lemma bijOn_fold (x : Mix J K) :
    Set.BijOn (fold hj hk) (Set.Iic x) (Set.Iic (fold hj hk x)) := by
  refine ⟨fun _ h => monotone_fold hj hk h, ?_, ?_⟩
  · intro y hy z hz e
    apply label_injOn x hy hz
    exact congrArg (fun t : Faces L => t.1) e
  · intro t ht
    obtain ⟨y, hy, e⟩ := label_exists (z := x) ht t.2.2
    exact ⟨y, hy, Subtype.ext e⟩

lemma bijective_fold (h : Disjoint J K) (hl : L ⊆ J ∪ K) :
    Function.Bijective (fold hj hk) := by
  constructor
  · intro x y hxy
    have hx : x.src ∪ x.tgt ⊆ J ∪ K := Finset.union_subset_union x.src_sub x.tgt_sub
    let z : Mix J K := ⟨J, K, le_rfl, le_rfl, h, x.nonempty.mono hx, _, rfl⟩
    exact (bijOn_fold hj hk z).injOn ⟨x.src_sub, x.tgt_sub⟩ ⟨y.src_sub, y.tgt_sub⟩ hxy
  · intro t
    let z : Mix J K := ⟨J, K, le_rfl, le_rfl, h, t.2.2.mono (t.2.1.trans hl), _, rfl⟩
    obtain ⟨x, _, e⟩ := (bijOn_fold hj hk z).surjOn (a := t) (t.2.1.trans hl)
    exact ⟨x, e⟩

end Mix

namespace Cube

/-- Change of orientation from moving fixed labels `a` to the front. -/
def moveSign (a s : Finset I) : ℤˣ :=
  ∏ i ∈ s, (-1) ^ (a.filter (i < ·)).card

lemma sign_union (i : I) {s t : Finset I} (h : Disjoint s t) :
    sign i (s ∪ t) = sign i s * sign i t := by
  unfold sign
  rw [Finset.filter_union, Finset.card_union_of_disjoint, pow_add]
  exact h.mono (Finset.filter_subset ..) (Finset.filter_subset ..)

lemma moveSign_insert (a s : Finset I) {i : I} (hi : i ∉ s) :
    ↑(moveSign a (insert i s)) = sign i a * ↑(moveSign a s) := by
  simp [moveSign, hi, sign]

lemma sign_sq (i : I) (a : Finset I) : sign i a * sign i a = 1 := by
  unfold sign
  rw [← mul_pow]
  simp

lemma inc_union {a s t : Finset I} (hs : Disjoint s a) (ht : Disjoint t a) :
    inc (s ∪ a) (t ∪ a) =
    ↑(moveSign a s) * inc s t * ↑(moveSign a t)⁻¹ := by
  by_cases h : inc s t = 0
  · rw [h, mul_zero, zero_mul]

    by_contra hn
    obtain ⟨i, hi, he⟩ := inc_ne_zero.mp hn
    obtain ⟨his, hia⟩ := Finset.notMem_union.mp hi
    apply (inc_ne_zero.mpr ?_) h
    refine ⟨i, his, ?_⟩
    have e := congrArg (fun t => t \ a) he
    simpa [Finset.union_sdiff_self, Finset.sdiff_eq_self_of_disjoint hs,
      Finset.sdiff_eq_self_of_disjoint ht, Finset.insert_sdiff_of_notMem _ hia] using e
  · obtain ⟨i, hi, rfl⟩ := inc_ne_zero.mp h
    have hia : i ∉ a := Finset.disjoint_left.mp ht (Finset.mem_insert_self ..)
    have hi' : i ∉ s ∪ a := Finset.notMem_union.mpr ⟨hi, hia⟩
    rw [Finset.insert_union, inc_insert _ _ hi', inc_insert _ _ hi, sign_union _ hs]
    symm
    rw [Units.mul_inv_eq_iff_eq_mul, moveSign_insert _ _ hi,
      mul_assoc, ← mul_assoc (sign i a), sign_sq, one_mul, mul_comm]

end Cube

namespace Mix

variable {K : Finset I} (J : Finset I) (A : Faces K)

/-- Embedding of a row (nonempty target face held fixed). -/
def row : Subsets (J \ A.1) ↪o Mix J K where
  toFun s := ⟨s.1, A.1, s.2.trans Finset.sdiff_subset, A.2.1,
    Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp (s.2 h)).2), A.2.2.mono Finset.subset_union_right, _, rfl⟩
  inj' := fun _ _ e => Subtype.ext (congrArg src e)
  map_rel_iff' := by simp [le_def]

@[simp] lemma row_src (s) : (row J A s).src = s.1 := rfl
@[simp] lemma row_tgt (s) : (row J A s).tgt = A.1 := rfl
lemma row_label (s) : (row J A s).label = s.1 ∪ A.1 := rfl
lemma row_empty : row J A ⟨∅, Finset.empty_subset _⟩ = target J K A := Mix.ext rfl rfl

@[simp] lemma mem_range_row {x : Mix J K} :
    x ∈ Set.range (row J A) ↔ x.tgt = A.1 := by
  constructor
  · rintro ⟨_,rfl⟩; rfl
  · intro e
    have h : x.src ⊆ J \ x.tgt := fun _ hi =>
      Finset.mem_sdiff.mpr ⟨x.src_sub hi, Finset.disjoint_left.mp x.disjoint hi⟩
    rw [e] at h
    exact ⟨⟨x.src, h⟩, Mix.ext rfl e.symm⟩

lemma row_ordConnected : (Set.range (row J A)).OrdConnected :=
  ⟨by
    rintro _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ _ ⟨h₁,h₂⟩
    exact (mem_range_row ..).mpr (le_antisymm h₂.2 h₁.2)⟩

/-- The cell on a row, including target vertices in the degree. -/
def rowCell : Cell (Subsets (J \ A.1)) :=
  (cell J K).pull (row J A) (row_ordConnected J A)

lemma rowCell_eq :
    rowCell J A = ((cubeFr (J \ A.1)).reorient
      (fun s => Cube.moveSign A.1 s.1)).offset A.1.card := by
  ext
  · simp [rowCell]
  case inc s t =>
    by_cases h : s ≤ t
    · simp only [rowCell, Cell.pull_inc, cell_inc ((row J A).monotone h)]
      exact Cube.inc_union (row J A s).disjoint (row J A t).disjoint
    · exact (Cell.inc_eq_zero _ h).trans (Cell.inc_eq_zero _ h).symm

end Mix

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
