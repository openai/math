module

public import OAI.LieTheory.Langlands.SubTor.Chamber.Orthogonality
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Weyl character formula for irreducibles
-/

@[expose] public noncomputable section

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open NumberTheory.Langlands

open AddMonoidAlgebra Classical Function _root_.MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
open Complex (I)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G} (C : T.Chamber)


section Alternant

variable [IsCompactLie G] [ConnectedSpace G] [RootGeometry.{u}] (hT : T.IsMax)
include hT

lemma injective_orbit_strict {m : T.h} (hm : C.Strict m) :
    Injective (fun w : T.W ↦ w.val m) := by
  intro w w' he
  apply inv_mul_eq_one.mp
  apply hT.eq_one_of_regular (C.strict_iff_dominant_regular.mp hm).2
  change w.val.symm (w'.val m) = m
  dsimp only at he
  rw [← he, w.val.symm_apply_apply]

lemma coeff_alternant_orbit {m : T.h} (hm : C.Strict m) (w : T.W) :
    (C.alternant m).coeff (w.val m) = C.sign w := by
  let := Fintype.ofFinite T.W
  simp only [alternant, finsum_eq_sum_of_fintype, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply, (C.injective_orbit_strict hT hm).eq_iff,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit hT [ConnectedSpace G] in
lemma coeff_alternant_of_ne (m n : T.h) (h : ∀ w : T.W, w.val m ≠ n) :
    (C.alternant m).coeff n = 0 := by
  let := Fintype.ofFinite T.W
  simp [alternant, finsum_eq_sum_of_fintype, h]

lemma coeff_alternant_dominant {m n : T.h} (hm : C.Strict m) (hn : C.Dominant n) :
    (C.alternant m).coeff n = if m = n then 1 else 0 := by
  split
  · subst n
    exact (C.coeff_alternant_orbit hT hm 1).trans (C.sign_one hT)
  · rename_i h
    apply C.coeff_alternant_of_ne
    rintro w rfl
    exact h (C.eq_of_dominant hT hm.dominant w hn).symm

end Alternant

lemma exists_maximal_weight (x : URep.Class G) {n : T.h} (hn : n ∈ T.weights x) :
    ∃ m ∈ T.weights x, C.RootLE n m ∧ ∀ b ∈ T.weights x, C.RootLE m b → m = b := by
  obtain ⟨z, hz⟩ := C.exists_strict
  have he (b : T.h) : b ∈ (T.weights x).toFinset.filter (C.RootLE n) ↔
      b ∈ T.weights x ∧ C.RootLE n b := by simp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun b ↦ ⟪b, z⟫)
    ⟨n, (he n).mpr ⟨hn, RootLE.refl C n⟩⟩
  obtain ⟨hwm, hle⟩ := (he m).mp hm
  refine ⟨m, hwm, hle, fun b hb h ↦ by_contra fun hne ↦ ?_⟩
  exact (h.inner_lt hne hz).not_ge (hmax b ((he b).mpr ⟨hb, hle.trans h⟩))

variable [IsCompactLie G] [ConnectedSpace G] [RootTheory.{u}] (hT : T.IsMax)
include hT

/-- A positive coefficient of the numerator at a strictly dominant weight
exhausts the ℓ² norm over its orbit. -/
lemma denChar_eq_alternant (σ : UDual G) {m : T.h} (hm : C.Strict m)
    (hp : 0 < (C.denChar σ.val).coeff m) :
    C.denChar σ.val = C.alternant m := by
  let := Fintype.ofFinite T.W
  let c := (C.denChar σ.val).coeff
  change 0 < c m at hp
  have he (w : T.W) : c (w.val m) = C.sign w * c m :=
    C.coeff_denominator_mul_formalChar_w σ.val w m
  let s := Finset.univ.image (fun w : T.W ↦ w.val m)
  have hc : s.card = Nat.card T.W := by
    rw [Finset.card_image_of_injOn (C.injective_orbit_strict hT hm).injOn,
      Finset.card_univ, Nat.card_eq_fintype_card]
  have hs : s ⊆ c.support := by
    intro n hn
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hn
    rw [Finsupp.mem_support_iff, he]
    exact mul_ne_zero (C.sign_ne_zero w) hp.ne'
  have hl (n : T.h) (hn : n ∈ c.support) : 1 ≤ c n ^ 2 :=
    Int.add_one_le_iff.mpr (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hn))
  have heq : s = c.support := by
    refine Finset.eq_of_subset_of_card_le hs ?_
    have h : (↑c.support.card : ℤ) ≤ s.card := by
      simpa [c, hc, C.sum_sq_denChar hT] using Finset.sum_le_sum hl
    exact_mod_cast h
  have hsq : 1 = c m ^ 2 := by
    refine (Finset.sum_eq_sum_iff_of_le hl).mp ?_ m (Finsupp.mem_support_iff.mpr hp.ne')
    rw [show ∑ n ∈ c.support, c n ^ 2 = _ from C.sum_sq_denChar hT σ]
    simp [← heq, hc]
  have hcm : c m = 1 := by nlinarith
  ext n
  change c n = _
  by_cases hn : n ∈ s
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hn
    rw [C.coeff_alternant_orbit hT hm, he, hcm, mul_one]
  rw [Finsupp.notMem_support_iff.mp (by rwa [← heq]), C.coeff_alternant_of_ne]
  exact fun w hw ↦ hn (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩)

private lemma positive_of_maximal (σ : UDual G) {m : T.h} (hm : m ∈ T.weights σ.val)
    (h : ∀ n ∈ T.weights σ.val, C.RootLE m n → m = n) :
    C.Strict (m + C.rho) ∧ 0 < (C.denChar σ.val).coeff (m + C.rho) := by
  constructor
  · exact (C.strict_add_rho_iff hT (T.mem_X_of_mem_weights _ hm)).mpr
      (C.dominant_of_maximal_weight hT hm h)
  · rw [denChar, C.coeff_denominator_mul_formalChar_of_maximal _ _ h]
    exact Int.natCast_pos.mpr (Multiset.count_pos.mpr hm)

/-- Irreducibles have a unique maximal weight with multiplicity one.
Their characters satisfy the Weyl formula. -/
lemma weyl_character (σ : UDual G) :
    C.IsTopWeight σ.val (C.highest σ) ∧ C.Strict (C.highest σ + C.rho) ∧
      C.denChar σ.val = C.alternant (C.highest σ + C.rho) := by
  obtain ⟨n, hn⟩ : ∃ n, n ∈ T.weights σ.val :=
    Multiset.card_pos_iff_exists_mem.mp (by rw [T.card_weights]; exact σ.dim_pos)
  obtain ⟨m, hm, -, h⟩ := C.exists_maximal_weight _ hn
  obtain ⟨hs, hp⟩ := C.positive_of_maximal hT σ hm h
  have he := C.denChar_eq_alternant hT σ hs hp
  have htop : C.IsTopWeight σ.val m := by
    constructor
    · have hc : (C.denChar σ.val).coeff (m + C.rho) = 1 := by
        rw [he, C.coeff_alternant_dominant hT hs hs.dominant, ite_eq_left rfl]
      rw [denChar, C.coeff_denominator_mul_formalChar_of_maximal _ _ h] at hc
      exact_mod_cast hc
    · intro b hb
      obtain ⟨a, ha, hle, h'⟩ := C.exists_maximal_weight _ hb
      obtain ⟨hs', hp'⟩ := C.positive_of_maximal hT σ ha h'
      simp only [he, C.coeff_alternant_dominant hT hs hs'.dominant, add_left_inj] at hp'
      split at hp'
      · subst a; exact hle
      · exact (lt_irrefl _ hp').elim
  have heq : m = C.highest σ :=
    htop.isHighest.unique (Classical.epsilon_spec ⟨m, htop.isHighest⟩)
  rw [← heq]
  exact ⟨htop, hs, he⟩

lemma coeff_denChar_dominant (σ : UDual G) {m : T.h} (hm : C.Dominant (m + C.rho)) :
    (C.denChar σ.val).coeff (m + C.rho) = if C.highest σ = m then 1 else 0 := by
  obtain ⟨-, hs, he⟩ := C.weyl_character hT σ
  simp only [he, C.coeff_alternant_dominant hT hs hm, add_left_inj]

lemma injective_highest : Injective C.highest := by
  intro σ τ he
  apply C.denChar_injective_on_irreducibles hT
  rw [(C.weyl_character hT σ).2.2, (C.weyl_character hT τ).2.2, he]

end OAI.LieTheory.Langlands.SubTor.Chamber
