module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import Mathlib.Order.Interval.Set.Union

/-!
# Partitions into frequency bands

Uses half-open intervals (`Set.Ioc`) for the covering condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Band

variable {a b c : ℝ} {ι κ : Type*} {f : ι → Band} {g : κ → Band}
  {I : Band}

namespace Partition

variable (p : Partition a b f)
include p

lemma mem_iff {x : ℝ} : x ∈ Set.Ioc a b ↔ ∃ i, x ∈ (f i).oc := by
  rw [← p.union_oc, Set.mem_iUnion]

lemma cover {x : ℝ} (h : x ∈ Set.Ioc a b) : ∃ i, x ∈ (f i).oc := p.mem_iff.mp h

lemma subset (i : ι) : (f i).oc ⊆ Set.Ioc a b :=
  fun _ h ↦ p.mem_iff.mpr ⟨i, h⟩

lemma unique {i j : ι} {x : ℝ} (hi : x ∈ (f i).oc) (hj : x ∈ (f j).oc) :
    i = j :=
  by_contra fun h ↦ Set.disjoint_left.mp (p.disj h).oc hi hj

lemma injective : Function.Injective f :=
  fun _ _ e ↦ by_contra fun h ↦ (p.disj h).ne e

lemma nonempty (hab : a < b) : Nonempty ι :=
  let ⟨i, _⟩ := p.cover (x := b) ⟨hab, le_rfl⟩
  ⟨i⟩

lemma lo_ge (i : ι) : a ≤ (f i).lo :=
  ((Set.Ioc_subset_Ioc_iff (f i).lo_lt_hi).mp (p.subset i)).2

lemma hi_le (i : ι) : (f i).hi ≤ b :=
  (p.subset i (f i).hi_mem_oc).2

lemma translate (t : ℝ) : Partition (a+t) (b+t) (fun i ↦ (f i).translate t) := by
  refine ⟨fun _ _ h ↦ (p.disj h).translate t, ?_⟩
  ext x
  simp only [Set.mem_iUnion, mem_translate_oc, ← p.mem_iff,
    Set.mem_Ioc, lt_sub_iff_add_lt, sub_le_iff_le_add]

lemma reindex (e : κ ≃ ι) : Partition a b (fun i ↦ f (e i)) :=
  ⟨fun _ _ h ↦ p.disj (e.injective.ne h), (e.surjective.iUnion_comp _).trans p.union_oc⟩

lemma append (q : Partition b c g) (hab : a ≤ b) (hbc : b ≤ c) :
    Partition a c (Sum.elim f g) := by
  have d (i : ι) (j : κ) : (f i).Disj (g j) := Or.inl ((p.hi_le i).trans (q.lo_ge j))
  constructor
  · rintro (i|i) (j|j) h
    · exact p.disj (ne_of_apply_ne _ h)
    · exact d i j
    · exact (d j i).symm
    · exact q.disj (ne_of_apply_ne _ h)
  · rw [Set.iUnion_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, p.union_oc, q.union_oc]
    exact Set.Ioc_union_Ioc_eq_Ioc hab hbc

end Partition

lemma partition_empty [IsEmpty ι] (hab : b ≤ a) : Partition a b f :=
  ⟨fun i ↦ isEmptyElim i, by simp [hab]⟩

lemma subdivision_unique (I : Band) (ι : Type*) [Unique ι] :
    I.Subdivision (fun _ : ι ↦ I) :=
  ⟨fun _ _ h ↦ (h (Subsingleton.elim ..)).elim, by rw [Set.iUnion_const]; rfl⟩

namespace Subdivision

variable (p : I.Subdivision f)
include p

lemma le (i : ι) : f i ≤ I := ⟨p.lo_ge i, p.hi_le i⟩

lemma nonempty_index : Nonempty ι := p.nonempty I.lo_lt_hi

lemma translated (t : ℝ) :
    (I.translate t).Subdivision (fun i ↦ (f i).translate t) := p.translate t

end Subdivision

lemma Partition.sigma (p : Partition a b f) {κ : ι → Type*} {g : ∀ i, κ i → Band}
    (q : ∀ i, (f i).Subdivision (g i)) :
    Partition a b (fun x : Sigma κ ↦ g x.1 x.2) := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    rcases eq_or_ne i k with rfl|h'
    · exact (q i).disj (ne_of_apply_ne _ h)
    · exact (p.disj h').mono ((q i).le j) ((q k).le l)
  · rw [Set.iUnion_sigma]
    exact (Set.iUnion_congr fun i ↦ (q i).union_oc).trans p.union_oc

/-- Extract subdivision on one band by any selection function. -/
lemma Partition.extract (p : Partition a b f) (lo : a ≤ I.lo) (hi : I.hi ≤ b)
    {s : ι → Prop} (sub : ∀ i, s i → f i ≤ I) (out : ∀ i, ¬ s i → (f i).Disj I) :
    I.Subdivision (fun i : Subtype s ↦ f i) := by
  refine ⟨fun _ _ h ↦ p.disj (Subtype.val_injective.ne h), Set.Subset.antisymm ?_ ?_⟩
  · exact Set.iUnion_subset fun i ↦ oc_subset_oc.mpr (sub i i.property)
  · intro x hx
    obtain ⟨i,h⟩ := p.cover (Set.Ioc_subset_Ioc lo hi hx)
    have hs : s i := by_contra fun g ↦ Set.disjoint_left.mp (out i g).oc h hx
    exact Set.mem_iUnion.mpr ⟨⟨i,hs⟩,h⟩

/-- Extract subdivision by band selectors compatible with the geometry. -/
lemma Partition.restrict (p : Partition a b f) (lo : a ≤ I.lo) (hi : I.hi ≤ b)
    (h : ∀ i, f i ≤ I ∨ (f i).Disj I) :
    I.Subdivision (fun i : {i // f i ≤ I} ↦ f i) :=
  p.extract lo hi (fun _ ↦ id) (fun i ↦ (h i).resolve_left)

lemma Partition.fiber (p : Partition a b f) (q : Partition a b g) {π : ι → κ}
    (h : ∀ i, f i ≤ g (π i)) (j : κ) :
    (g j).Subdivision (fun i : {i // π i = j} ↦ f i) :=
  p.extract (q.lo_ge j) (q.hi_le j)
    (fun i e ↦ e ▸ h i)
    (fun i ne ↦ (q.disj ne).mono_left (h i))

lemma Partition.exists_sub (p : Partition a b f) (lo : a ≤ I.lo) (hi : I.hi ≤ b)
    (h : ∀ i, I ≤ f i ∨ I.Disj (f i)) : ∃ i, I ≤ f i := by
  obtain ⟨i, hi⟩ := p.cover (Set.Ioc_subset_Ioc lo hi I.hi_mem_oc)
  exact ⟨i, (h i).resolve_right (fun d ↦ Set.disjoint_left.mp d.oc I.hi_mem_oc hi)⟩

section Sums

namespace Partition

variable (p : Partition a b f)
include p

/-- No interior of a part contains another endpoint. -/
lemma lo_notMem (i j : ι) : (f i).lo ∉ (f j).carrier := by
  rw [mem_carrier]
  rcases eq_or_ne i j with rfl|h
  · simp
  · have := (f i).lo_lt_hi
    rcases p.disj h with h' | h' <;> grind only

lemma hi_notMem (i j : ι) : (f i).hi ∉ (f j).carrier := by
  rw [mem_carrier]
  rcases eq_or_ne i j with rfl|h
  · simp
  · have := (f i).lo_lt_hi
    rcases p.disj h with h' | h' <;> grind only

variable [Fintype ι]

lemma endpoint_sum {G : Type*} [AddCommMonoid G] (hab : a ≤ b) (u : ℝ → G) :
    u a + ∑ i, u (f i).hi = u b + ∑ i, u (f i).lo := by
  let r (j : Option ι) := j.elim a (fun i ↦ (f i).hi)
  let l (j : Option ι) := j.elim b (fun i ↦ (f i).lo)
  have ll i : (f i).lo < b := (f i).lo_lt_hi.trans_le (p.hi_le i)
  have il : Function.Injective l := by
    rintro (_|i) (_|j) h
    · rfl
    · exact ((ll j).ne h.symm).elim
    · exact ((ll i).ne h).elim
    · congr 1
      by_contra n
      change (f i).lo = (f j).lo at h
      exact (not_disj.mpr ⟨h ▸ (f i).lo_lt_hi, h.symm ▸ (f j).lo_lt_hi⟩) (p.disj n)
  have lr (j : Option ι) : ∃ k, r k = l j := by
    have lh : l j ∈ Set.Icc a b := by
      cases j with
      | none => exact ⟨hab,le_rfl⟩
      | some i => exact ⟨p.lo_ge i, (ll i).le⟩
    rcases lh.1.eq_or_lt with e|e
    · exact ⟨none,e⟩
    obtain ⟨k, g⟩ := p.cover ⟨e,lh.2⟩
    refine ⟨some k, le_antisymm ?_ g.2⟩
    cases j with
    | none => exact p.hi_le k
    | some i => exact le_of_not_gt fun lt ↦ p.lo_notMem i k ⟨g.1,lt⟩

  choose e he using lr
  have bij : Function.Bijective e :=
    Finite.injective_iff_bijective.mp (fun i j h ↦ il (by rw [← he, ← he, h]))
  have h := bij.sum_comp (fun i ↦ u (r i))
  simp only [he, Fintype.sum_option] at h
  exact h.symm

lemma sum_diff {G : Type*} [AddCommGroup G] (hab : a ≤ b) (u : ℝ → G) :
    ∑ i, (u (f i).hi - u (f i).lo) = u b - u a := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (u a)]
  exact p.endpoint_sum hab u

lemma sum_ell (hab : a ≤ b) : ∑ i, (f i).ell = b - a := p.sum_diff hab id

lemma sum_dNu (hab : a ≤ b) : ∑ i, (f i).dNu = Real.exp b - Real.exp a :=
  p.sum_diff hab Real.exp

end Partition

namespace Subdivision

variable [Fintype ι] (p : I.Subdivision f)
include p

lemma sum_ell : ∑ i, (f i).ell = I.ell := Partition.sum_ell p I.lo_lt_hi.le
lemma sum_dNu : ∑ i, (f i).dNu = I.dNu := Partition.sum_dNu p I.lo_lt_hi.le

lemma sum_mass (h : ℝ) : ∑ i, ((f i).box h).mass = (I.box h).mass := by
  simp only [Box.mass, h_box, band_box, ← Finset.mul_sum, p.sum_ell]

lemma sum_vol (h : ℝ) : ∑ i, ((f i).box h).vol = (I.box h).vol := by
  simp only [Box.vol, h_box, band_box, ← Finset.mul_sum, p.sum_dNu]

omit p

lemma sum_withBand_mass {B : Box} (q : B.band.Subdivision f) :
    ∑ i, (B.withBand (f i)).mass = B.mass := by
  simp only [Box.mass, Box.h_withBand, Box.band_withBand, ← Finset.mul_sum, q.sum_ell]

lemma sum_withBand_vol {B : Box} (q : B.band.Subdivision f) :
    ∑ i, (B.withBand (f i)).vol = B.vol := by
  simp only [Box.vol, Box.h_withBand, Box.band_withBand, ← Finset.mul_sum, q.sum_dNu]

end Subdivision
end Sums

section Existence

variable {n : ℕ} {δ : ℝ}

/-- Consecutive bands in a chain. -/
lemma partition_chain (x : ℕ → ℝ) (hx : Monotone x) {f : Fin n → Band}
    (lo : ∀ i, (f i).lo = x i) (hi : ∀ i, (f i).hi = x (i.val + 1)) :
    Partition (x 0) (x n) f := by
  constructor
  · intro i j h
    rw [Disj, lo, lo, hi, hi]
    rcases lt_or_gt_of_ne h with h|h
    · exact Or.inl (hx h)
    · exact Or.inr (hx h)
  · refine Set.Subset.antisymm (Set.iUnion_subset (fun i ↦ ?_)) ?_
    · rw [oc, lo, hi]
      exact Set.Ioc_subset_Ioc (hx (Nat.zero_le _)) (hx i.isLt)
    · refine (Ioc_subset_biUnion_Ioc n x).trans (Set.iUnion₂_subset (fun i hi' ↦ ?_))
      let j : Fin n := ⟨i, Finset.mem_range.mp hi'⟩
      refine Set.Subset.trans ?_ (Set.subset_iUnion _ j)
      rw [oc, lo, hi]

/-- Partition `(a, a + n δ]` into equal intervals of length `δ`. -/
lemma partition_uniform (a : ℝ) (n : ℕ) (d : 0 < δ) (s : δ ≤ 0.54) :
    Partition a (a+n*δ) (fun i : Fin n ↦ ofEll (a+i.val*δ) δ d s) := by
  have mono : Monotone (fun i : ℕ ↦ a+i*δ) := by
    intro i j h
    dsimp
    gcongr

  simpa using partition_chain _ mono (f := fun i : Fin n ↦ ofEll (a+i.val*δ) δ d s)
    (fun _ ↦ rfl) (fun _ ↦ by simp [add_mul, add_assoc])

/-- Partition with controlled band length. -/
lemma exists_partition_uniform (hab : δ ≤ b-a) (d : 0 < δ) (s : δ ≤ 0.54) :
    ∃ (n : ℕ) (f : Fin n → Band) (e : ℝ), Partition a b f ∧
        δ/2 < e ∧ e ≤ δ ∧ ∀ i, (f i).ell = e := by
  let n := ⌈(b-a)/δ⌉₊
  have hd : 0 < (b-a)/δ := div_pos (d.trans_le hab) d
  have hn : (0:ℝ) < n := hd.trans_le (Nat.le_ceil _)
  let e := (b-a)/n
  have elo : δ/2 < e := by
    have h : (n:ℝ) - 1 < (b-a)/δ := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hd.le)
    rw [lt_div_iff₀ d] at h
    exact (lt_div_iff₀ hn).mpr (by linarith only [hab, h])
  have ehi : e ≤ δ :=
    (div_le_iff₀' hn).mpr ((div_le_iff₀ d).mp (Nat.le_ceil _))
  have eq : a+n*e = b := by
    rw [← eq_sub_iff_add_eq']
    exact mul_div_cancel₀ _ hn.ne'
  have p := partition_uniform a n ((half_pos d).trans elo) (ehi.trans s)
  rw [eq] at p
  exact ⟨n, _, e, p, elo, ehi, fun _ ↦ ell_ofEll ..⟩

lemma exists_partition_fine (a b : ℝ) (d : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Partition a b f ∧ ∀ i, (f i).ell ≤ δ := by
  rcases le_or_gt b a with h|h
  · exact ⟨Empty, inferInstance, Empty.elim, partition_empty h, fun i ↦ i.elim⟩
  obtain ⟨n, f, _, p, _, ehi, fe⟩ :=
    exists_partition_uniform (a := a) (b := b)
      (δ := min (min δ 0.54) (b-a)) (min_le_right ..)
      (lt_min (lt_min d (by norm_num)) (sub_pos.mpr h))
      (min_le_of_left_le (min_le_right ..))
  exact ⟨_, inferInstance, f, p, fun i ↦
    (fe i).trans_le (ehi.trans (min_le_of_left_le (min_le_left ..)))⟩

lemma exists_partition (a b : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Partition a b f :=
  let ⟨_,inst,_,p,_⟩ := exists_partition_fine a b zero_lt_one
  ⟨_,inst,_,p⟩

lemma exists_subdivision_fine (I : Band) (d : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), I.Subdivision f ∧ ∀ i, (f i).ell ≤ δ :=
  exists_partition_fine _ _ d

/-- Fine partition respecting finitely many break points. -/
lemma exists_partition_cuts (a b : ℝ) (d : 0 < δ) {s : Set ℝ} (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Partition a b f ∧
      (∀ i, (f i).ell ≤ δ) ∧ ∀ x ∈ s, ∀ i, x ∉ (f i).carrier := by
  induction s, hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    obtain ⟨_,inst,_,p,m⟩ := exists_partition_fine a b d
    exact ⟨_,inst,_,p,m, fun _ h ↦ h.elim⟩
  | @insert x s _ _ ih =>
    by_cases h : a < x ∧ x < b
    · obtain ⟨ι,ii,f,p,m,o⟩ := ih a x
      obtain ⟨κ,ik,g,q,n,o'⟩ := ih x b
      refine ⟨ι ⊕ κ,inferInstance,_,p.append q h.1.le h.2.le, ?_, ?_⟩
      · rintro (i|i)
        · exact m i
        · exact n i
      · rintro y (rfl|hs) (i|i)
        · exact fun g ↦ (p.hi_le i).not_gt g.2
        · exact fun g ↦ (q.lo_ge i).not_gt g.1
        · exact o y hs i
        · exact o' y hs i
    · obtain ⟨_,inst,_,p,m,o⟩ := ih a b
      refine ⟨_,inst,_,p,m,?_⟩
      rintro y (rfl|hs) i
      · exact fun g ↦ h ⟨(p.lo_ge i).trans_lt g.1, g.2.trans_le (p.hi_le i)⟩
      · exact o y hs i

/-- Simultaneously compatible with finitely many bands. -/
lemma exists_partition_compatible (a b : ℝ) (d : 0 < δ) {s : Set Band} (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Partition a b f ∧
      (∀ i, (f i).ell ≤ δ) ∧ ∀ J ∈ s, ∀ i, f i ≤ J ∨ (f i).Disj J := by
  obtain ⟨_,inst,_,p,m,o⟩ :=
    exists_partition_cuts a b d ((hs.image lo).union (hs.image hi))
  exact ⟨_,inst,_,p,m, fun J h i ↦
    le_or_disj (o _ (.inl ⟨_,h,rfl⟩) i) (o _ (.inr ⟨_,h,rfl⟩) i)⟩

lemma Partition.common [Finite ι] [Finite κ] (p : Partition a b f) (q : Partition a b g) :
    ∃ (τ : Type) (_ : Fintype τ) (h : τ → Band), Partition a b h ∧
      (∀ k, ∃ i, h k ≤ f i) ∧ ∀ k, ∃ j, h k ≤ g j := by
  obtain ⟨_,inst,_,r,_,c⟩ :=
    exists_partition_compatible a b zero_lt_one ((Set.finite_range f).union (Set.finite_range g))
  exact ⟨_,inst,_,r,
    fun k ↦ p.exists_sub (r.lo_ge k) (r.hi_le k) (fun i ↦ c (f i) (.inl ⟨_,rfl⟩) k),
    fun k ↦ q.exists_sub (r.lo_ge k) (r.hi_le k) (fun j ↦ c (g j) (.inr ⟨_,rfl⟩) k)⟩

/-- Extend a finite disjoint family to a partition. All added bands can be made small. -/
lemma extend_fine [Finite ι] (disj : Pairwise fun i j ↦ (f i).Disj (f j))
    (lo : ∀ i, a ≤ (f i).lo) (hi : ∀ i, (f i).hi ≤ b) (d : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → Band),
      Partition a b (Sum.elim f g) ∧ ∀ j, (g j).ell ≤ δ := by
  classical
  obtain ⟨τ,t,h,r,m,c⟩ := exists_partition_compatible a b d (Set.finite_range f)
  let s k := ∀ i, (h k).Disj (f i)
  refine ⟨Subtype s, inferInstance, fun k ↦ h k, ⟨?_, ?_⟩, fun k ↦ m k⟩
  · rintro (i|i) (j|j) ne
    · exact disj (ne_of_apply_ne _ ne)
    · exact (j.property i).symm
    · exact i.property j
    · exact r.disj (Subtype.val_injective.ne (ne_of_apply_ne _ ne))
  · refine Set.Subset.antisymm (Set.iUnion_subset ?_) ?_
    · rintro (i|i)
      · exact Set.Ioc_subset_Ioc (lo i) (hi i)
      · exact r.subset i
    · intro x hx
      obtain ⟨k,hk⟩ := r.cover hx
      rw [Set.mem_iUnion]
      by_cases sk : s k
      · exact ⟨.inr ⟨k,sk⟩,hk⟩
      · obtain ⟨i,nd⟩ := not_forall.mp sk
        exact ⟨.inl i, oc_subset_oc.mpr ((c (f i) ⟨_,rfl⟩ k).resolve_right nd) hk⟩

lemma extend [Finite ι] (disj : Pairwise fun i j ↦ (f i).Disj (f j))
    (lo : ∀ i, a ≤ (f i).lo) (hi : ∀ i, (f i).hi ≤ b) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → Band), Partition a b (Sum.elim f g) :=
  let ⟨_,inst,_,p,_⟩ := extend_fine disj lo hi zero_lt_one
  ⟨_,inst,_,p⟩

lemma exists_partition_mem (lo : a ≤ I.lo) (hi : I.hi ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Partition a b f ∧ ∃ i, f i = I :=
  let ⟨_,_inst,_,p⟩ := extend (subdivision_unique I Unit).disj (fun _ ↦ lo) (fun _ ↦ hi)
  ⟨_ ⊕ _, inferInstance, _, p, .inl (), rfl⟩

lemma exists_subdivision_mem {J : Band} (h : J ≤ I) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), I.Subdivision f ∧ ∃ i, f i = J :=
  exists_partition_mem h.1 h.2

end Existence

lemma sum_ell_le [Fintype ι] (disj : Pairwise fun i j ↦ (f i).Disj (f j))
    (sub : ∀ i, f i ≤ I) : ∑ i, (f i).ell ≤ I.ell := by
  obtain ⟨κ,ik,g,p⟩ := extend disj (fun i ↦ (sub i).1) (fun i ↦ (sub i).2)
  rw [← Subdivision.sum_ell p, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (g i).ell_pos.le)

lemma sum_dNu_le [Fintype ι] (disj : Pairwise fun i j ↦ (f i).Disj (f j))
    (sub : ∀ i, f i ≤ I) : ∑ i, (f i).dNu ≤ I.dNu := by
  obtain ⟨κ,ik,g,p⟩ := extend disj (fun i ↦ (sub i).1) (fun i ↦ (sub i).2)
  rw [← Subdivision.sum_dNu p, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (g i).dNu_pos.le)

lemma le_of_subdivision (I : Band) (C : ℝ) {x y : ℝ}
    (h : ∀ {κ : Type} [Fintype κ] (g : κ → Band), I.Subdivision g →
      x - y ≤ C * ∑ i, (g i).dNu * (g i).ell) : x ≤ y := by
  let c := max C 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine sub_nonpos.mp (le_of_forall_pos_le_add ?_)
  intro ε hε
  obtain ⟨κ,ik,g,p,m⟩ := I.exists_subdivision_fine (δ := ε / (c * I.dNu)) (by positivity)
  rw [zero_add]
  calc
    _ ≤ _ := h g p
    _ ≤ c * ∑ i, (g i).dNu * (ε / (c * I.dNu)) := by
      exact mul_le_mul (le_max_left ..)
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (m i) (by positivity))
        (Finset.sum_nonneg fun i _ ↦ by positivity) hc.le
    _ = ε := by
      rw [← Finset.sum_mul, p.sum_dNu, ← mul_assoc,
        mul_div_cancel₀ _ (mul_pos hc I.dNu_pos).ne']

/-- Upgrade from frequency upper envelope to exact integral. -/
lemma le_mul_dNu {C x : ℝ} (hc : 0 ≤ C)
    (h : ∀ {κ : Type} [Fintype κ] (g : κ → Band), I.Subdivision g →
      x ≤ C * ∑ i, (g i).nuHi * (g i).ell) : x ≤ C * I.dNu := by
  refine I.le_of_subdivision C ?_
  intro κ ik g p
  refine (sub_le_sub (h g p) le_rfl).trans ?_
  rw [← mul_sub, ← p.sum_dNu, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hc
  simpa [dNu, sub_mul] using (sub_le_sub_left (g i).nuLo_mul_ell_lt_dNu.le
    ((g i).nuHi * (g i).ell))

lemma mul_dNu_le {C x : ℝ} (hc : 0 ≤ C)
    (h : ∀ {κ : Type} [Fintype κ] (g : κ → Band), I.Subdivision g →
      C * ∑ i, (g i).nuLo * (g i).ell ≤ x) : C * I.dNu ≤ x := by
  refine I.le_of_subdivision C ?_
  intro κ ik g p
  refine (sub_le_sub le_rfl (h g p)).trans ?_
  rw [← mul_sub, ← p.sum_dNu, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hc
  simpa [dNu, sub_mul] using (sub_le_sub_right (g i).dNu_lt_nuHi_mul_ell.le
    ((g i).nuLo * (g i).ell))

end OAI.NumberTheory.BSD.RADCOM.Band
