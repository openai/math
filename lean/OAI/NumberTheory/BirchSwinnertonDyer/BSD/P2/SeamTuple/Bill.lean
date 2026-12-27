module
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance
import Mathlib.SetTheory.Cardinal.Order

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open scoped Classical


variable {I J K P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup P] [PartialOrder P]

namespace SeamTuple
open Function
variable {W : Type*} [AddCommGroup W]

/-- Sum of charges at each axis. -/
def due (U : Set I) (c : I → I → W) (i : I) : W :=
  ∑ᶠ j ∈ U, c i j

@[simp] theorem due_zero [PartialOrder W]
    (U : Set I) : due U (0 : I → I → W) = 0 := by ext; simp [due]

@[simp] theorem due_empty [PartialOrder W]
    (c : I → I → W) : due ∅ c = 0 := by ext; simp [due]

@[simp] theorem due_singleton [PartialOrder W]
    (j) (c : I → I → W) (i) : due {j} c i = c i j := by simp [due]

@[simp] theorem due_finset [PartialOrder W]
    (u : Finset I) (c : I → I → W) (i) :
    due u c i = ∑ j ∈ u, c i j := finsum_mem_coe_finset _ _

theorem due_univ [PartialOrder W]
    (c : I → I → W) (i) :
    due Set.univ c i = ∑ᶠ j, c i j := finsum_mem_univ _

theorem due_univ_eq_sum [PartialOrder W]
    [Fintype I] (c : I → I → W) (i) :
    due Set.univ c i = ∑ j, c i j := by rw [due_univ, finsum_eq_sum_of_fintype]

theorem due_congr [PartialOrder W] {U : Set I} {c c' : I → I → W} {i : I}
    (h : ∀ j ∈ U, c i j = c' i j) : due U c i = due U c' i :=
  finsum_mem_congr rfl h

theorem due_union [PartialOrder W] {U V : Set I} {c : I → I → W} {i : I}
    (h : Disjoint U V)
    (hU : (U ∩ support (c i)).Finite) (hV : (V ∩ support (c i)).Finite) :
    due (U ∪ V) c i = due U c i + due V c i := finsum_mem_union' h hU hV

theorem due_image [PartialOrder W] {c : I → I → W}
    (f : J ↪ I) (V : Set J) (j) :
    due (f '' V) c (f j) = due V (fun i j => c (f i) (f j)) j :=
  finsum_mem_image f.injective.injOn

variable [PartialOrder W] [Mass S W]
variable [Apart S] [Nulls S]
variable {s t : SeamTuple I S}
variable {U V : Set I} {c c' : I → I → W} {b b' : I → W}
variable {i j : I}

section
variable [IsOrderedAddMonoid W]

theorem due_nonneg (h : ∀ j ∈ U, 0 ≤ c i j) : 0 ≤ due U c i := by
  unfold due
  rw [finsum_mem_def]
  apply finsum_nonneg
  intro j
  by_cases hj : j ∈ U
  · simpa [hj] using h j hj
  · simp [hj]

theorem due_le
    (hf : (U ∩ support (c i)).Finite) (hf' : (U ∩ support (c' i)).Finite)
    (h : ∀ j ∈ U, c i j ≤ c' i j) :
    due U c i ≤ due U c' i := by
  unfold due
  rw [finsum_mem_def,finsum_mem_def]
  apply _root_.finsum_le_finsum
  · simpa [HasFiniteSupport, Set.support_indicator]
  · simpa [HasFiniteSupport, Set.support_indicator]
  · intro j
    by_cases hj : j ∈ U
    · simpa [hj] using h j hj
    · simp [hj]
theorem due_subset (hf : (U ∩ support (c i)).Finite)
    (h : ∀ j ∈ U, 0 ≤ c i j) (hv : V ⊆ U) : due V c i ≤ due U c i := by
  have hp : 0 ≤ due (U \ V) c i := due_nonneg (fun j hj => h j hj.1)
  exact (le_add_of_nonneg_right hp).trans (finsum_mem_add_sdiff' hv hf).le

end

namespace Bill

theorem mk_of_finite (hu : U.Finite)
    (h : ∀ i ∈ U, ∀ j ∈ U, Allowance (s i j) (c i j) (c j i)) :
    s.Bill U c :=
  ⟨h, fun _ _ => hu.inter_of_left _⟩

theorem mk_univ [Finite I] (h : ∀ i j, Allowance (s i j) (c i j) (c j i)) :
    s.Bill Set.univ c :=
  mk_of_finite (Set.toFinite _) (fun _ _ _ _ => h _ _)

theorem of_null (h : ∀ i ∈ U, ∀ j ∈ U, s i j ∈ nulls S) :
    s.Bill U 0 :=
  ⟨fun i hi j hj => Allowance.of_null (h i hi j hj), by simp⟩

@[simp] theorem zero : Bill (0 : SeamTuple I S) U 0 :=
  of_null (by simp)

theorem subset (h : s.Bill U c) (hv : V ⊆ U) : s.Bill V c where
  applies i hi j hj := h.applies i (hv hi) j (hv hj)
  finite i hi := (h.finite i (hv hi)).subset (by exact fun _ hj => ⟨hv hj.1,hj.2⟩)

theorem neg (h : s.Bill U c) : (-s).Bill U c :=
  ⟨fun i hi j hj => (h.applies i hi j hj).neg, h.finite⟩

theorem congr (h : s.Bill U c) (ht : ∀ i ∈ U, ∀ j ∈ U, t i j - s i j ∈ nulls S) :
    t.Bill U c :=
  ⟨fun i hi j hj => (h.applies i hi j hj).congr (ht i hi j hj), h.finite⟩

theorem add_null (h : s.Bill U c) (ht : t.Null) : (s+t).Bill U c :=
  h.congr (fun i _ j _ => by simpa using ht i j)

theorem fits_of_le (h : s.Bill U c) (hb : ∀ i ∈ U, due U c i ≤ b i) : s.Fits U b :=
  ⟨c,h,hb⟩

theorem fits (h : s.Bill U c) : s.Fits U (due U c) := h.fits_of_le (fun _ _ => le_rfl)

variable [IsOrderedAddMonoid S]

theorem nonneg (h : s.Bill U c) (hi : i ∈ U) (hj : j ∈ U) : 0 ≤ c i j :=
  (h.applies _ hi _ hj).nonneg_left

variable [IsOrderedAddMonoid W]

theorem due_nonneg (h : s.Bill U c) (hi : i ∈ U) : 0 ≤ due U c i :=
  SeamTuple.due_nonneg (fun _ => h.nonneg hi)

theorem due_subset (h : s.Bill U c) (hi : i ∈ U) (hv : V ⊆ U) :
    due V c i ≤ due U c i :=
  SeamTuple.due_subset (h.finite _ hi) (fun _ => h.nonneg hi) hv
theorem le_due (h : s.Bill U c) (hi : i ∈ U) (hj : j ∈ U) : c i j ≤ due U c i := by
  simpa using h.due_subset hi (Set.singleton_subset_iff.mpr hj)

end Bill

theorem fits_def : s.Fits U b ↔ ∃ c, s.Bill U c ∧ ∀ i ∈ U, due U c i ≤ b i :=
  Iff.rfl

namespace Fits

theorem mono (h : s.Fits U b) (h' : ∀ i ∈ U, b i ≤ b' i) : s.Fits U b' := by
  obtain ⟨_,hc,hb⟩ := h
  exact hc.fits_of_le (fun i hi => (hb i hi).trans (h' i hi))

theorem of_null (hs : ∀ i ∈ U, ∀ j ∈ U, s i j ∈ nulls S) (h : ∀ i ∈ U, 0 ≤ b i) :
    s.Fits U b :=
  (Bill.of_null hs).fits_of_le (by simpa)

@[simp] theorem empty : s.Fits ∅ b := of_null (by simp) (by simp)

@[simp] theorem zero : Fits (0 : SeamTuple I S) U 0 := of_null (by simp) (by simp)

theorem neg (h : s.Fits U b) : (-s).Fits U b := by
  obtain ⟨_,hc,hb⟩ := h
  exact hc.neg.fits_of_le hb

@[simp] theorem neg_iff : (-s).Fits U b ↔ s.Fits U b :=
  ⟨fun h => by simpa using h.neg, neg⟩

theorem congr (h : s.Fits U b) (ht : ∀ i ∈ U, ∀ j ∈ U, t i j - s i j ∈ nulls S) :
    t.Fits U b := by
  obtain ⟨_,hc,hb⟩ := h
  exact (hc.congr ht).fits_of_le hb

theorem add_null (h : s.Fits U b) (ht : t.Null) : (s+t).Fits U b :=
  h.congr (fun i _ j _ => by simpa using ht i j)

variable [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]

theorem subset (h : s.Fits U b) (hv : V ⊆ U) : s.Fits V b := by
  obtain ⟨_,hc,hb⟩ := h
  exact (hc.subset hv).fits_of_le (fun i hi =>
    (hc.due_subset (hv hi) hv).trans (hb i (hv hi)))

theorem nonneg (h : s.Fits U b) (hi : i ∈ U) : 0 ≤ b i := by
  obtain ⟨_,hc,hb⟩ := h
  exact (hc.due_nonneg hi).trans (hb _ hi)

theorem iff_of_null (hs : ∀ i ∈ U, ∀ j ∈ U, s i j ∈ nulls S) :
    s.Fits U b ↔ ∀ i ∈ U, 0 ≤ b i :=
  ⟨fun h _ => h.nonneg, of_null hs⟩

@[simp] theorem singleton : s.Fits {i} b ↔ 0 ≤ b i := by
  rw [iff_of_null (by simp)]
  simp

end Fits

/-! ### Restriction and piecing -/

theorem bill_restrict_iff (f : J ↪ I) (V : Set J) :
    (s.restrict f).Bill V (fun i j => c (f i) (f j)) ↔ s.Bill (f '' V) c := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      exact h.applies i hi j hj
    · rintro _ ⟨i,hi,rfl⟩
      refine ((h.finite i hi).image f).subset ?_
      rintro _ ⟨⟨j,hj,rfl⟩,hne⟩
      exact ⟨j,⟨hj,hne⟩,rfl⟩
  · intro h
    constructor
    · exact fun i hi j hj => h.applies _ ⟨_,hi,rfl⟩ _ ⟨_,hj,rfl⟩
    · intro i hi
      refine ((h.finite _ ⟨_,hi,rfl⟩).preimage f.injective.injOn).subset ?_
      exact fun j hj => ⟨⟨_,hj.1,rfl⟩,hj.2⟩

theorem fits_restrict_iff (f : J ↪ I) (V : Set J) :
    (s.restrict f).Fits V (b ∘ f) ↔ s.Fits (f '' V) b := by
  rw [fits_def,fits_def]
  constructor
  · rintro ⟨c,hc,hb⟩
    let d := Function.extend f (fun i => Function.extend f (c i) 0) 0
    have he : (fun i j => d (f i) (f j)) = c := by
      ext; simp [d,f.injective.extend_apply]
    refine ⟨d,(bill_restrict_iff f V).mp (by rw [he]; exact hc),?_⟩
    rintro _ ⟨j,hj,rfl⟩
    rw [due_image, he]
    exact hb _ hj
  · rintro ⟨_,hc,hb⟩
    refine ⟨_,(bill_restrict_iff f V).mpr hc,fun j hj => ?_⟩
    rw [← due_image]
    exact hb _ ⟨_,hj,rfl⟩

theorem fits_restrict_univ_iff (f : J ↪ I) :
    (s.restrict f).Fits Set.univ (b ∘ f) ↔ s.Fits (Set.range f) b := by
  rw [fits_restrict_iff, Set.image_univ]

theorem Fits.restrict [IsOrderedAddMonoid S] [IsOrderedAddMonoid W] (h : s.Fits U b)
    (f : J ↪ I) (V : Set J) (hv : Set.MapsTo f V U) :
    (s.restrict f).Fits V (b ∘ f) :=
  (fits_restrict_iff f V).mpr (h.subset hv.image_subset)
private theorem paste_row (h : s.Bill U c) (hi : i ∈ U) (hv : U ⊆ V)
    (hc : ∀ j ∈ U, c' i j = c i j ∧ c' j i = c j i)
    (hz : ∀ j ∈ V, j ∉ U → s i j ∈ nulls S ∧ c' i j = 0 ∧ c' j i = 0) :
    (∀ j ∈ V, Allowance (s i j) (c' i j) (c' j i)) ∧
      (V ∩ support (c' i)).Finite ∧ due V c' i = due U c i := by
  refine ⟨?_,(h.finite _ hi).subset ?_,?_⟩
  · intro j hj
    by_cases hu : j ∈ U
    · rw [(hc _ hu).1,(hc _ hu).2]
      exact h.applies _ hi _ hu
    · obtain ⟨hn,h₁,h₂⟩ := hz _ hj hu
      rw [h₁,h₂]
      exact .of_null hn
  · rintro j ⟨hj,hne⟩
    have hu : j ∈ U := by_contra fun hh => hne (hz _ hj hh).2.1
    exact ⟨hu,by simpa [(hc _ hu).1] using hne⟩
  · unfold due
    rw [finsum_mem_def,finsum_mem_def]
    apply finsum_congr
    intro j
    by_cases hu : j ∈ U
    · simp [hv hu,hu,(hc _ hu).1]
    by_cases hj : j ∈ V
    · simp [hu,hj,(hz _ hj hu).2.1]
    · simp [hu,hj]
theorem Fits.union (h : s.Fits U b) (h' : s.Fits V b) (hd : Disjoint U V)
    (hz : ∀ i ∈ U, ∀ j ∈ V, s i j ∈ nulls S ∧ s j i ∈ nulls S) :
    s.Fits (U ∪ V) b := by
  obtain ⟨c,hc,hb⟩ := fits_def.mp h
  obtain ⟨c',hc',hb'⟩ := fits_def.mp h'
  let d := fun i j => if i ∈ U ∧ j ∈ U then c i j
    else if i ∈ V ∧ j ∈ V then c' i j else 0
  have hh (i) (hi : i ∈ U ∪ V) :
      (∀ j ∈ U ∪ V, Allowance (s i j) (d i j) (d j i)) ∧
        ((U ∪ V) ∩ support (d i)).Finite ∧ due (U ∪ V) d i ≤ b i := by
    cases hi with
    | inl hi =>
      have hv := Set.disjoint_left.mp hd hi
      obtain ⟨ha,hf,he⟩ := paste_row (c' := d) hc hi
        (Set.subset_union_left (t := V)) (fun _ hj => by simp [d,hi,hj])
        (fun _ hj hu => ⟨(hz _ hi _ (hj.resolve_left hu)).1, by simp [d,hu,hv]⟩)
      exact ⟨ha,hf,he.le.trans (hb _ hi)⟩
    | inr hi =>
      have hu := Set.disjoint_right.mp hd hi
      obtain ⟨ha,hf,he⟩ := paste_row (c' := d) hc' hi
        (Set.subset_union_right (s := U)) (fun _ hj => by simp [d,hi,hj,hu])
        (fun _ hj hv => ⟨(hz _ (hj.resolve_right hv) _ hi).2, by simp [d,hu,hv]⟩)
      exact ⟨ha,hf,he.le.trans (hb' _ hi)⟩
  exact fits_def.mpr ⟨d,⟨fun _ hi => (hh _ hi).1,fun _ hi => (hh _ hi).2.1⟩,
    fun _ hi => (hh _ hi).2.2⟩

theorem Fits.union_of_zero (h : s.Fits U b) (h' : s.Fits V b) (hd : Disjoint U V)
    (hz : ∀ i ∈ U, ∀ j ∈ V, s i j = 0) : s.Fits (U ∪ V) b :=
  h.union h' hd fun i hi j hj => by
    rw [← s.symm i j,hz _ hi _ hj]
    simp

theorem Fits.enlarge_of_zero (h : s.Fits U b) (hv : U ⊆ V)
    (hz : ∀ i ∈ V, ∀ j ∈ V \ U, s i j = 0) (hb : ∀ i ∈ V \ U, 0 ≤ b i) :
    s.Fits V b := by
  have h' : s.Fits (V \ U) b :=
    of_null (fun _ hi _ hj => by rw [hz _ hi.1 _ hj]; simp) hb
  simpa [Set.union_eq_self_of_subset_left hv] using
    h.union_of_zero h' Set.disjoint_sdiff_right (fun _ hi => hz _ (hv hi))
theorem Fits.extend (f : I ↪ J) {V : Set J} {b : J → W}
    (h : s.Fits (f ⁻¹' V) (b ∘ f))
    (hb : ∀ j ∈ V, j ∉ Set.range f → 0 ≤ b j) :
    (s.extend f).Fits V b := by
  have h₁ : (s.extend f).Fits (V ∩ Set.range f) b := by
    rw [← Set.image_preimage_eq_inter_range, ← fits_restrict_iff, restrict_extend]
    exact h
  refine h₁.enlarge_of_zero Set.inter_subset_left
    (fun _ _ _ hj => extend_eq_zero_right _ _ _ (fun hr => hj.2 ⟨hj.1,hr⟩))
    (fun _ hj => hb _ hj.1 (fun hr => hj.2 ⟨hj.1,hr⟩))

theorem fits_extend_iff [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]
    (f : I ↪ J) (V : Set J) (b : J → W) :
    (s.extend f).Fits V b ↔ s.Fits (f ⁻¹' V) (b ∘ f) ∧
      ∀ j ∈ V, j ∉ Set.range f → 0 ≤ b j :=
  ⟨fun h => ⟨by simpa using h.restrict f (f ⁻¹' V) (fun _ hi => hi),
      fun _ hj _ => h.nonneg hj⟩, fun h => h.1.extend f h.2⟩
/-! ### Assembling bills by pairwise choices -/

variable [SeamSite S]

theorem choose_allowances (R : I → I → W → Prop)
    (h : ∀ i ∈ U, ∀ j ∈ U, ∃ x y, Allowance (s i j) x y ∧ R i j x ∧ R j i y ∧ (i = j → x = y)) :
    ∃ c : I → I → W, (∀ i ∈ U, ∀ j ∈ U, Allowance (s i j) (c i j) (c j i)) ∧
      ∀ i ∈ U, ∀ j ∈ U, R i j (c i j) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  choose! x y hp using h
  let c := fun i j => if i ≤ j then x i j else y j i
  refine ⟨c,?_,?_⟩
  · intro i hi j hj
    rcases lt_trichotomy i j with h'|rfl|h'
    · simpa [c,h'.le,h'.not_ge] using (hp i hi j hj).1
    · simpa [c,(hp i hi i hi).2.2.2 rfl] using (hp i hi i hi).1
    · simpa [c,h'.le,h'.not_ge] using (hp j hj i hi).1.rev
  · intro i hi j hj
    unfold c
    split
    · exact (hp i hi j hj).2.1
    · exact (hp j hj i hi).2.2.1
theorem choose_bill (hu : U.Finite) (R : I → I → W → Prop)
    (h : ∀ i ∈ U, ∀ j ∈ U, ∃ x y, Allowance (s i j) x y ∧ R i j x ∧ R j i y ∧ (i = j → x = y)) :
    ∃ c, s.Bill U c ∧ ∀ i ∈ U, ∀ j ∈ U, R i j (c i j) := by
  obtain ⟨_,ha,hr⟩ := choose_allowances R h
  exact ⟨_,Bill.mk_of_finite hu ha,hr⟩

theorem RowFinite.exists_bill (h : s.RowFinite) :
    ∃ c, s.Bill Set.univ c := by
  let R := fun i j (x : W) => s i j = 0 → x = 0
  have hp : ∀ i ∈ Set.univ, ∀ j ∈ Set.univ,
      ∃ x y, Allowance (s i j) x y ∧ R i j x ∧ R j i y ∧ (i = j → x = y) := by
    intro i _ j _
    by_cases hij : s i j = 0
    · exact ⟨0,0,by rw [hij]; simp,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    · obtain ⟨x,y,ha⟩ := Allowance.exists_allowance (s i j)
      refine ⟨x,y,ha,fun e => (hij e).elim,
        fun e => (hij (by rw [← s.symm,e,map_zero])).elim,?_⟩
      rintro rfl
      simp at hij
  obtain ⟨_,ha,hr⟩ := choose_allowances R hp
  refine ⟨_,ha,fun i _ => (h i).subset ?_⟩
  exact fun j hj e => hj.2 (hr i trivial j trivial e)
theorem exists_bill [Finite I] (s : SeamTuple I S) : ∃ c, s.Bill Set.univ c :=
  (rowFinite_of_finite s).exists_bill

theorem exists_fits [Finite I] (s : SeamTuple I S) : ∃ b, s.Fits Set.univ b := by
  obtain ⟨_,hc⟩ := s.exists_bill
  exact ⟨_,hc.fits⟩

variable [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]

/-- Existence criterion by upper bounds, allowing slack. -/
theorem Fits.of_bounds
    (hf : ∀ i ∈ U, (U ∩ support (c i)).Finite)
    (ha : ∀ i ∈ U, ∀ j ∈ U, ∃ x y, Allowance (s i j) x y ∧ x ≤ c i j ∧ y ≤ c j i)
    (hb : ∀ i ∈ U, due U c i ≤ b i) : s.Fits U b := by
  obtain ⟨d,hd,hdc⟩ := choose_allowances (s := s) (U := U) (fun i j x => x ≤ c i j) (by
    intro i hi j hj
    obtain ⟨x,y,h,hx,hy⟩ := ha i hi j hj
    by_cases hij : i = j
    · subst j
      have hn := h.nonneg_left.trans hx
      exact ⟨0,0,by simp,hn,hn,fun _ => rfl⟩
    · exact ⟨x,y,h,hx,hy,fun e => (hij e).elim⟩)
  have hfd (i) (hi : i ∈ U) : (U ∩ support (d i)).Finite := by
    refine (hf i hi).subset ?_
    rintro j ⟨hj,hne⟩
    exact ⟨hj,fun e => hne (le_antisymm ((hdc i hi j hj).trans e.le)
      (hd i hi j hj).nonneg_left)⟩
  exact fits_def.mpr ⟨d,⟨hd,hfd⟩, fun i hi =>
    (due_le (hfd i hi) (hf i hi) (hdc i hi)).trans (hb i hi)⟩

omit [IsOrderedAddMonoid S] [IsOrderedAddMonoid W] in
/-- Extend a bill, controlling the additional charges to old axes. -/
theorem Bill.enlarge [IsOrderedAddMonoid S] [IsOrderedAddMonoid W]
    (h : s.Bill U c) (hv : U ⊆ V) (hf : V.Finite)
    (ha : ∀ i ∈ U, ∀ j ∈ V \ U, ∃ x y, Allowance (s i j) x y ∧ x ≤ c' i j) :
    ∃ d, s.Bill V d ∧ (∀ i ∈ U, ∀ j ∈ U, d i j = c i j) ∧
      ∀ i ∈ U, due V d i ≤ due U c i + due (V \ U) c' i := by
  let R := fun i j x => i ∈ U → if j ∈ U then x = c i j else x ≤ c' i j
  obtain ⟨d,hd,hr⟩ := choose_bill (s := s) hf R (by
    intro i hi j hj
    by_cases h₁ : i ∈ U
    · by_cases h₂ : j ∈ U
      · exact ⟨_,_,h.applies i h₁ j h₂,by simp [R,h₂],by simp [R,h₁],
          by rintro rfl; rfl⟩
      · obtain ⟨x,y,hx,hx'⟩ := ha i h₁ j ⟨hj,h₂⟩
        exact ⟨x,y,hx,by simp [R,h₂,hx'],by simp [R,h₂],
          by rintro rfl; contradiction⟩
    by_cases h₂ : j ∈ U
    · obtain ⟨x,y,hx,hx'⟩ := ha j h₂ i ⟨hi,h₁⟩
      exact ⟨y,x,by simpa using hx.rev,by simp [R,h₁],by simp [R,h₁,hx'],
        by rintro rfl; contradiction⟩
    by_cases hij : i = j
    · subst j
      exact ⟨0,0,by simp,by simp [R,h₁],by simp [R,h₁],fun _ => rfl⟩
    · obtain ⟨_,_,h⟩ := Allowance.exists_allowance (s i j)
      exact ⟨_,_,h,by simp [R,h₁],by simp [R,h₂],fun e => (hij e).elim⟩)
  have he : ∀ i ∈ U, ∀ j ∈ U, d i j = c i j :=
    fun i hi j hj => by simpa [hj] using hr i (hv hi) j (hv hj) hi
  refine ⟨d,hd,he,fun i hi => ?_⟩
  have he' : due U d i + due (V \ U) d i = due V d i :=
    finsum_mem_add_sdiff' hv (hd.finite i (hv hi))
  rw [← he', due_congr (he i hi)]
  gcongr
  exact due_le (hf.sdiff.inter_of_left _) (hf.sdiff.inter_of_left _)
    (fun j hj => by simpa [hj.2] using hr i (hv hi) j hj.1 hi)
theorem Fits.enlarge [Finite I]
    (h : s.Fits U b) (ε : W) (hε : 0 ≤ ε)
    (ha : ∀ i ∈ U, ∀ j ∉ U, ∃ x y, Allowance (s i j) x y ∧ x ≤ ε) :
    ∃ d, s.Bill Set.univ d ∧ ∀ i ∈ U, due Set.univ d i ≤ b i + Nat.card I • ε := by
  obtain ⟨c,hc,hb⟩ := fits_def.mp h
  obtain ⟨d,hd,_,h⟩ := hc.enlarge (c' := fun _ _ => ε) (Set.subset_univ U) (Set.toFinite _)
    (fun i hi j hj => ha i hi j hj.2)
  let := Fintype.ofFinite I
  refine ⟨d,hd,fun i hi => (h i hi).trans (add_le_add (hb i hi) ?_)⟩
  exact (due_subset (Set.toFinite _) (fun _ _ => hε) (Set.subset_univ _)).trans
    (by simp [due_univ_eq_sum,Nat.card_eq_fintype_card])

end SeamTuple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
