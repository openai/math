module

public import OAI.NumberTheory.HeckeWeil.AR.GapSum
public import Mathlib.Order.SupIndep
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Bridge Mathlib finite modular-lattice independence to RankLat length. -/

public section

open OAI.NumberTheory.HeckeWeil.AR

variable {ι κ L : Type*}

section Len
variable [RankLat L] {f g : ι → L} {x y : L}

lemma disjoint_iff_len_sup : Disjoint x y ↔ len (x ⊔ y) = len x + len y := by
  rw [disjoint_iff, ← len_eq_zero, ← len_val]
  exact ⟨fun h => by rw [h, zero_add], fun h => add_right_cancel (h.symm.trans (zero_add _).symm)⟩

alias ⟨Disjoint.len_sup, _⟩ := disjoint_iff_len_sup

namespace Finset

variable {s : Finset ι}

lemma supIndep_iff_redundancy_zero :
    s.SupIndep f ↔ redundancy s f = 0 := by
  classical

  induction s using Finset.induction_on with
  | empty => simp [redundancy]
  | insert i s hi ih =>
    rw [redundancy_insert hi,
      add_eq_zero_iff_of_nonneg (redundancy_nonneg ..) (len_nonneg _),
      len_eq_zero, ← disjoint_iff, ← ih]
    constructor
    · intro h
      exact ⟨h.subset (subset_insert ..), h (subset_insert ..) (mem_insert_self ..) hi⟩
    · exact fun h => h.1.insert h.2

lemma supIndep_iff_len_sup :
    s.SupIndep f ↔ len (s.sup f) = ∑ i ∈ s, len (f i) := by
  rw [supIndep_iff_redundancy_zero, redundancy, sub_eq_zero, eq_comm]

alias ⟨SupIndep.len_sup, _⟩ := supIndep_iff_len_sup

lemma supIndep_of_sum_le_len_sup
    (h : ∑ i ∈ s, len (f i) ≤ len (s.sup f)) : s.SupIndep f :=
  supIndep_iff_len_sup.mpr ((len_sum ..).antisymm h)

lemma SupIndep.len_biSup (hf : s.SupIndep f) :
    len (⨆ i ∈ s, f i) = ∑ i ∈ s, len (f i) := by
  rw [← sup_eq_iSup]
  exact hf.len_sup

end Finset

section Fintype

variable [Fintype ι]

lemma len_iSup_le (x : ι → L) : len (⨆ i, x i) ≤ ∑ i, len (x i) := by
  simpa [Finset.sup_eq_iSup] using len_sum Finset.univ x

lemma iSupIndep_iff_len_iSup :
    iSupIndep f ↔ len (⨆ i, f i) = ∑ i, len (f i) := by
  rw [iSupIndep_iff_supIndep_univ, Finset.supIndep_iff_len_sup]
  simp [Finset.sup_eq_iSup]

alias ⟨iSupIndep.len_iSup, _⟩ := iSupIndep_iff_len_iSup

lemma iSupIndep_of_sum_le_len_iSup
    (h : ∑ i, len (f i) ≤ len (⨆ i, f i)) : iSupIndep f :=
  iSupIndep_iff_len_iSup.mpr ((len_iSup_le _).antisymm h)

/-- Compare lengths of a candidate basis and a cap. -/
lemma iSupIndep.iSup_eq_of_len (hf : iSupIndep f) (hle : ∀ i, f i ≤ x)
    (hx : len x ≤ ∑ i, len (f i)) : (⨆ i, f i) = x := by
  refine eq_of_len (iSup_le hle) ?_
  rwa [hf.len_iSup]

end Fintype

lemma iSupIndep.iSup_inf_iSup [Finite ι] {b : ι → L} (hb : iSupIndep b)
    (hf : ∀ i, f i ≤ b i) (hg : ∀ i, g i ≤ b i) :
    (⨆ i, f i) ⊓ (⨆ i, g i) = ⨆ i, f i ⊓ g i := by
  cases nonempty_fintype ι
  symm
  refine eq_of_len_eq (iSup_le fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i)) ?_
  apply add_right_cancel (b := len ((⨆ i, f i) ⊔ ⨆ i, g i))
  rw [len_val, (hb.mono hf).len_iSup, (hb.mono hg).len_iSup, ← iSup_sup_eq,
    (hb.mono fun i => inf_le_of_left_le (hf i)).len_iSup,
    (hb.mono fun i => sup_le (hf i) (hg i)).len_iSup,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]

lemma iSupIndep_sum_iff [Finite ι] [Finite κ] (p : ι ⊕ κ → L) :
    iSupIndep p ↔ iSupIndep (fun i => p (.inl i)) ∧ iSupIndep (fun j => p (.inr j)) ∧
      Disjoint (⨆ i, p (.inl i)) (⨆ j, p (.inr j)) := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  constructor
  · intro h
    have l : iSupIndep (fun i => p (.inl i)) := h.comp Sum.inl_injective
    have r : iSupIndep (fun i => p (.inr i)) := h.comp Sum.inr_injective
    refine ⟨l, r, ?_⟩
    rw [disjoint_iff_len_sup, ← iSup_sum, h.len_iSup, l.len_iSup, r.len_iSup,
      Fintype.sum_sum_type]
  · rintro ⟨l, r, d⟩
    rw [iSupIndep_iff_len_iSup, iSup_sum, d.len_sup, l.len_iSup, r.len_iSup,
      Fintype.sum_sum_type]

end Len

section Mod
variable [CompleteLattice L] [IsModularLattice L] {f g : ι → L}

lemma iSupIndep.inf_iSup (hf : iSupIndep f) (h : ∀ i, g i ≤ f i) (i : ι) :
    f i ⊓ (⨆ j, g j) = g i := by
  have hj : (⨆ j, g j) = (⨆ j, ⨆ _ : j ≠ i, g j) ⊔ g i := by
    apply le_antisymm (iSup_le fun j => ?_)
    · exact sup_le (iSup₂_le fun j _ => le_iSup _ j) (le_iSup _ i)
    obtain rfl|hne := eq_or_ne j i
    · exact le_sup_right
    · exact le_sup_of_le_left (le_iSup₂_of_le j hne le_rfl)
  have hd : Disjoint (f i) (⨆ j, ⨆ _ : j ≠ i, g j) :=
    (hf i).mono_right (iSup_mono fun j => iSup_mono fun _ => h j)
  rw [hj, ← inf_sup_assoc_of_le _ (h i), hd.eq_bot, bot_sup_eq]

lemma iSupIndep.iSup_le_iSup_iff {b : ι → L} (hb : iSupIndep b)
    (hf : ∀ i, f i ≤ b i) (hg : ∀ i, g i ≤ b i) :
    (⨆ i, f i) ≤ (⨆ i, g i) ↔ ∀ i, f i ≤ g i := by
  refine ⟨fun h i => ?_, fun h => iSup_mono h⟩
  rw [← hb.inf_iSup hf i, ← hb.inf_iSup hg i]
  exact inf_le_inf_left _ h

lemma iSupIndep_sigma_iff {J : ι → Type*} [Finite ι] [∀ i, Finite (J i)]
    (p : (Σ i, J i) → L) :
    iSupIndep p ↔
      iSupIndep (fun i => ⨆ j : J i, p ⟨i, j⟩) ∧
      ∀ i, iSupIndep (fun j : J i => p ⟨i, j⟩) := by
  cases nonempty_fintype ι
  let := fun i => Fintype.ofFinite (J i)
  rw [iSupIndep_iff_supIndep_univ, ← Finset.univ_sigma_univ, Finset.supIndep_sigma_iff']
  simp [Finset.sup_eq_iSup, iSupIndep_iff_supIndep_univ]

lemma iSupIndep_prod_iff [Finite ι] [Finite κ] (p : ι × κ → L) :
    iSupIndep p ↔ iSupIndep (fun i => ⨆ j : κ, p (i, j)) ∧
      iSupIndep (fun j => ⨆ i : ι, p (i, j)) := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [iSupIndep_iff_supIndep_univ,
    show Finset.univ = _ from (Finset.univ_product_univ (α := ι) (β := κ)).symm]
  simpa [Finset.sup_eq_iSup, iSupIndep_iff_supIndep_univ]
    using Finset.supIndep_product_iff (f := p) (s := Finset.univ) (t := Finset.univ)

/-- Group by fibers of `π`. -/
lemma iSupIndep_fiber_iff [Finite ι] [Finite κ] (π : ι → κ) (p : ι → L) :
    iSupIndep p ↔ iSupIndep (fun j => ⨆ i : {i // π i = j}, p i) ∧
      ∀ j, iSupIndep (fun i : {i // π i = j} => p i) := by
  let e : (Σ j, {i // π i = j}) ≃ ι := Equiv.sigmaFiberEquiv π
  have : iSupIndep p ↔ iSupIndep (p ∘ e) :=
    ⟨fun h => h.comp e.injective, fun h => h.comp' e.surjective⟩
  exact this.trans (iSupIndep_sigma_iff _)

/-- Finite independence from pair separation. Stronger than pairwise
disjointness: every two indices can be separated by *some independent
family of blocks*, each entry lying under the block corresponding to its
label. In particular this handles Cartesian grids with independent
prefixes on each axis (choose an axis distinguishing the pair). -/
lemma iSupIndep_of_separating [Finite ι] (p : ι → L)
    (h : ∀ i j, i ≠ j →
      ∃ (M : Type*) (lab : ι → M) (block : M → L),
        lab i ≠ lab j ∧ iSupIndep block ∧ ∀ k, p k ≤ block (lab k)) :
    iSupIndep p := by
  classical
  cases nonempty_fintype ι
  rw [iSupIndep_iff_supIndep_univ]
  suffices ∀ t : Finset ι, t.SupIndep p from this _
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases le_or_gt t.card 1 with ht | ht
    · have := Finset.card_le_one_iff_subsingleton_coe.mp ht
      rw [← iSupIndep_comp_coe_iff_supIndep]
      exact iSupIndep_subsingleton _
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp ht
    obtain ⟨M, lab, b, hne, hb, hp⟩ := h i j hij
    let P : ι → Prop := fun k => lab k = lab i
    have h₀ : t.filter P ⊂ t :=
      ⟨Finset.filter_subset .., fun he => hne.symm (Finset.mem_filter.mp (he hj)).2⟩
    have h₁ : t.filter (fun k => ¬P k) ⊂ t :=
      ⟨Finset.filter_subset .., fun he => (Finset.mem_filter.mp (he hi)).2 rfl⟩
    rw [← Finset.filter_union_filter_not_eq P t]
    refine (ih _ h₀).union (ih _ h₁) ((hb (lab i)).mono ?_ ?_)
    · refine Finset.sup_le fun k hk => ?_
      have he : lab k = lab i := (Finset.mem_filter.mp hk).2
      rw [← he]
      exact hp k
    · refine Finset.sup_le fun k hk => ?_
      exact le_iSup₂_of_le _ (Finset.mem_filter.mp hk).2 (hp k)

end Mod

section Reduce
/-! A monotone specialization scaling lengths needn't preserve joins;
independence of the *images* suffices. -/
variable [RankLat L] {M : Type*} [RankLat M] [Finite ι]
  {f : ι → L} {c : ℝ} {r : L → M}

lemma iSupIndep.image_iSup (hf : iSupIndep (fun i => r (f i)))
    (hr : Monotone r) (hc : 0 ≤ c) (hlen : ∀ x, len (r x) = c * len x) :
    r (⨆ i, f i) = ⨆ i, r (f i) := by
  cases nonempty_fintype ι
  symm
  refine hf.iSup_eq_of_len (fun i => hr (le_iSup _ i)) ?_
  simp_rw [hlen, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (len_iSup_le _) hc

lemma iSupIndep.of_image (hf : iSupIndep (fun i => r (f i)))
    (hr : Monotone r) (hc : 0 < c) (hlen : ∀ x, len (r x) = c * len x) :
    iSupIndep f := by
  cases nonempty_fintype ι
  rw [iSupIndep_iff_len_iSup]
  apply mul_left_cancel₀ hc.ne'
  rw [← hlen, hf.image_iSup hr hc.le hlen, hf.len_iSup]
  simp_rw [hlen, Finset.mul_sum]

lemma iSupIndep.image_biSup (hf : iSupIndep (fun i => r (f i)))
    (hr : Monotone r) (hc : 0 ≤ c) (hlen : ∀ x, len (r x) = c * len x)
    (s : ι → Prop) :
    r (⨆ i, ⨆ _ : s i, f i) = ⨆ i, ⨆ _ : s i, r (f i) := by
  have hs : iSupIndep (fun i : Subtype s => r (f i)) := hf.comp Subtype.val_injective
  simpa [iSup_subtype] using hs.image_iSup hr hc hlen

lemma iSupIndep_image_iff
    (hr : Monotone r) (hc : 0 ≤ c) (hlen : ∀ x, len (r x) = c * len x) :
    iSupIndep (fun i => r (f i)) ↔
      ∀ i, Disjoint (r (f i)) (r (⨆ j, ⨆ _ : j ≠ i, f j)) := by
  constructor
  · intro h i
    rw [h.image_biSup hr hc hlen (· ≠ i)]
    exact h i
  · intro h i
    exact (h i).mono_right (iSup₂_le fun j hj => hr (le_iSup₂_of_le j hj le_rfl))

end Reduce
