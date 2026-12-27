module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDistance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-!
# Herbrand's theorem

For an extension of Galois levels, upper groups at the larger level
surject onto the upper groups at the smaller. By recovery, it suffices to
compute the mass function (equivalently normalized jumps).

The key computation: in the inertia group of a Galois level L, take a
subgroup H of order d. For a uniformizer π, put P(X)=∏_{h∈H}(X−hπ).
Its constant coefficient has valuation d. For σ in inertia, compare
σP(π) with σP(π)−P(π). The first side gives the total jumps of σH.
The second side has valuation given by displacement of P's constant
coefficient; among H-fixed integers, that coefficient has maximal
displacement (as does any H-fixed integer of valuation d).

Taking H to be the kernel on inertia, a downstairs uniformizer indeed
has valuation d upstairs; thus downstairs jump times d is the sum of
jumps over the fiber.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open LocalFld IntermediateField Common.Herbrand Polynomial WithZero

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]
    (L : Type*) [NontriviallyNormedField L] [LocalFld L]
    [NormedAlgebra F L] [FiniteDimensional F L] [IsGalois F L]


lemma exp_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, exp_add, ih]

private lemma norm_eval (P : L[X]) (h : ∀ i, ‖P.coeff i‖ ≤ ‖P.coeff 0‖)
    (x : L) (hx : ‖x‖ < 1) :
    ‖P.eval x‖ = ‖P.coeff 0‖ := by
  by_cases hp : P.coeff 0 = 0
  · have : P = 0 := by ext i; simpa [hp] using h i
    simp [this]
  apply LocalFld.norm_eq_of_close
  rw [dist_eq_norm, eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
  have hp' := norm_pos_iff.mpr hp
  generalize P.natDegree = n
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    apply max_lt ih
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right (h _) (by positivity)).trans_lt
      (mul_lt_of_lt_one_right hp' (pow_lt_one₀ (norm_nonneg _) hx (by omega)))


omit [FiniteDimensional F L] in
private lemma exists_poly (π : L) (hπ : val L π = exp (-1))
    (H : Subgroup Gal(L/F)) [Fintype H] :
    ∃ P : L[X], P = ∏ h : H, (X - C (h.1 π)) ∧
      (∀ i, P.coeff i ∈ fixedField H) ∧
      (∀ i, ‖P.coeff i‖ ≤ 1) ∧
      val L (P.coeff 0) = exp (-(Nat.card H : ℤ)) := by
  let P : L[X] := ∏ h : H, (X - C (h.1 π))
  refine ⟨P,rfl,?_,?_,?_⟩
  · intro i
    refine (mem_fixedField_iff ..).mpr (fun g hg ↦ ?_)
    have he : P.map (g : L →+* L) = P := by
      simp only [P,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨g,hg⟩ : H)) _ _ (fun _ ↦ rfl)
    exact (coeff_map ..).symm.trans (congrArg (fun p ↦ coeff p i) he)
  · let c (h : H) : LocalInt L := ⟨h.1 π, by
      change ‖_‖ ≤ _
      rw [norm_gal_apply, ← val_le_one,hπ,← exp_zero,exp_le_exp]; decide⟩
    let Q : Polynomial (LocalInt L) := ∏ h : H, (X - C (c h))
    have he : Q.map (algebraMap (LocalInt L) L) = P := by
      simp only [Q,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
      rfl
    intro i
    rw [← he, coeff_map]
    exact (Q.coeff i).2

  · have he (h : Gal(L/F)) : val L (h π) = exp (-1) :=
      ((val_eq_val L).mpr (norm_gal_apply ..)).trans hπ
    rw [coeff_zero_eq_eval_zero]
    simp only [P, eval_prod, eval_sub, eval_X, eval_C, zero_sub, _root_.map_prod,
      Valuation.map_neg, he, Finset.prod_const, ← exp_nsmul]
    simp [Nat.card_eq_fintype_card]

lemma sum_jump_coset (σ : Gal(L/F)) (hσ : σ ∈ localLower F L 0)
    (H : Subgroup Gal(L/F)) [Fintype H] (hH : H ≤ localLower F L 0) (hs : σ ∉ H)
    (x : L) (hx : x ∈ fixedField H) (hx' : val L x = exp (-(Nat.card H : ℤ))) :
    exp (-((∑ h : H, jump (localLower F L) (σ * h.1) : ℕ) : ℤ)) = val L (σ x - x) := by
  obtain ⟨π,hπ⟩ := val_surjective L (exp (-1))
  obtain ⟨P,rP,hf,h1,h0⟩ := exists_poly F L π hπ H
  let Q := P.map (σ : L →+* L) - P
  have coeff (i) : Q.coeff i = σ (P.coeff i) - P.coeff i := by rw [coeff_sub,coeff_map]; rfl
  have hπ' : ‖π‖ < 1 := by rw [← val_lt_one,hπ,← exp_zero,exp_lt_exp]; decide
  have hm := norm_displacement_le F L σ hσ H hH
  have hval : val L (Q.eval π) = val L (σ x - x) := by
    rw [val_eq_val,norm_eval L Q _ π hπ',coeff]
    · exact (hm _ _ hx (hf 0) hx' (h1 0)).antisymm (hm _ _ (hf 0) hx h0
        (by rw [← val_le_one,hx',← exp_zero,exp_le_exp]; simp))
    · intro i
      rw [coeff,coeff]
      exact hm _ _ (hf 0) (hf i) h0 (h1 i)
  have he : P.eval π = 0 := by
    rw [rP,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)

  rw [← hval, Nat.cast_sum, ← Finset.sum_neg_distrib, exp_int_sum,
    eval_sub, he, sub_zero, rP, Polynomial.map_prod, eval_prod, _root_.map_prod]
  refine Finset.prod_congr rfl (fun h _ ↦ ?_)
  rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C,
    ← neg_sub, Valuation.map_neg]
  refine (val_displacement F L (σ * h.1) ((localLower ..).mul_mem hσ (hH h.2)) ?_ π hπ).symm
  intro a
  exact hs (by rw [eq_inv_of_mul_eq_one_left a]; exact H.inv_mem h.2)

lemma ker_inf_card {G G' : Type*} [Group G] [Group G'] [Finite G]
    (I : Subgroup G) (φ : G →* G') :
    Nat.card (φ.ker ⊓ I : Subgroup G) * Nat.card (I.map φ) = Nat.card I := by
  apply mul_right_cancel₀ (show I.index ≠ 0 from Nat.card_pos.ne')
  rw [← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_right,
    mul_assoc, Subgroup.relIndex_mul_index inf_le_right,
    Subgroup.card_mul_index, Subgroup.card_mul_index]

variable {F L} {E : Type*} [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]

omit [LocalFld F] [LocalFld L] [FiniteDimensional F L] [LocalFld E] [FiniteDimensional F E] in
lemma quotient_factor (i : E →ₐ[F] L) (j : L →ₐ[F] AlgebraicClosure F)
    (φ : Gal(L/F) →* Gal(E/F)) (hφ : ∀ σ x, i (φ σ x) = σ (i x)) :
    φ.comp (GalAbs.quotient j).toMonoidHom = (GalAbs.quotient (j.comp i)).toMonoidHom := by
  apply MonoidHom.ext
  intro σ
  apply AlgEquiv.ext
  intro x
  change φ (GalAbs.quotient j σ) x = GalAbs.quotient (j.comp i) σ x
  apply (show Function.Injective (j.comp i) from (j.comp i).injective)
  rw [GalAbs.quotient_apply, AlgHom.comp_apply, hφ, GalAbs.quotient_apply]
  rfl

lemma map_localLower_zero (i : E →ₐ[F] L) (φ : Gal(L/F) →* Gal(E/F))
    (hφ : ∀ σ x, i (φ σ x) = σ (i x)) :
    (localLower F L 0).map φ = localLower F E 0 := by
  rw [← map_localInertia_quotient F L IsAlgClosed.lift, Subgroup.map_map,
    quotient_factor i _ φ hφ, map_localInertia_quotient]


private lemma val_map (i : E →ₐ[F] L) (φ : Gal(L/F) →* Gal(E/F))
    (hφ : ∀ σ x, i (φ σ x) = σ (i x)) (x : E) :
    val L (i x) = val E x ^ Nat.card (φ.ker ⊓ localLower F L 0 : Subgroup Gal(L/F)) := by
  let : NormedAlgebra E L :=
    { i.toRingHom.toAlgebra with
      norm_smul_le := by
        intro a z
        change ‖i a * z‖ ≤ _
        rw [norm_mul,norm_algHom] }
  let : IsScalarTower F E L :=
    .of_algebraMap_eq (fun x ↦ (i.commutes x).symm)
  have h := ker_inf_card (localLower F L 0) φ
  rw [map_localLower_zero i φ hφ, card_localLower_zero,card_localLower_zero,
    localRam_mul F E L, mul_comm (localRam F E)] at h
  rw [mul_right_cancel₀ (NeZero.ne _) h]
  exact LocalFld.val_algebraMap E L x

lemma sum_jump (i : E →ₐ[F] L) (φ : Gal(L/F) →* Gal(E/F))
    (hφ : ∀ σ x, i (φ σ x) = σ (i x)) (τ : Gal(E/F)) (hτ : τ ≠ 1)
    [Fintype Gal(L/F)] [DecidableEq Gal(E/F)] :
    ∑ σ with φ σ = τ, jump (localLower F L) σ =
      jump (localLower F E) τ * Nat.card (φ.ker ⊓ localLower F L 0 : Subgroup Gal(L/F)) := by
  classical
  let I := localLower F L 0
  have hi : I.map φ = _ := map_localLower_zero i φ hφ
  have he :
      ∑ σ with φ σ = τ, jump (localLower F L) σ =
        ∑ σ with φ σ = τ ∧ σ ∈ I, jump (localLower F L) σ := by
    rw [← Finset.filter_filter]
    refine (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
    intro σ hσ hn
    exact jump_of_notMem (fun h ↦ hn (Finset.mem_filter.mpr ⟨hσ,h⟩))
  rw [he]
  by_cases ht : τ ∈ localLower F E 0; swap
  · rw [jump_of_notMem ht, zero_mul]
    exact Finset.sum_eq_zero fun σ hσ ↦ by
      obtain ⟨_,he,h⟩ := Finset.mem_filter.mp hσ
      exact (ht (hi.le ⟨σ,h,he⟩)).elim
  obtain ⟨σ,hσ,e⟩ := hi.ge ht
  let H := φ.ker ⊓ I
  trans ∑ h : H, jump (localLower F L) (σ * h.1)

  · symm
    refine Finset.sum_bij (fun h _ ↦ σ * h.1) ?_
      (fun _ _ _ _ he ↦ Subtype.ext (mul_left_cancel he)) ?_ (fun _ _ ↦ rfl)
    · intro h _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,I.mul_mem hσ h.2.2⟩
      rw [map_mul, show φ h.1 = 1 from h.2.1,mul_one,e]
    · intro b hb
      obtain ⟨_,eb,hb⟩ := Finset.mem_filter.mp hb
      refine ⟨⟨σ⁻¹*b,?_,I.mul_mem (I.inv_mem hσ) hb⟩,Finset.mem_univ _,mul_inv_cancel_left ..⟩
      change φ _ = 1
      rw [map_mul,map_inv,e,eb,inv_mul_cancel]
  obtain ⟨π,hπ⟩ := val_surjective E (exp (-1))
  rw [← Int.ofNat_inj,← neg_inj,← exp_inj,
    sum_jump_coset F L σ hσ H inf_le_right _ (i π)]
  · rw [← hφ,e,← map_sub,val_map i φ hφ,val_displacement F E τ ht hτ π hπ,
      ← exp_nsmul]
    congr 1; rw [Nat.cast_mul,nsmul_eq_mul,mul_neg,mul_comm]
  · refine (mem_fixedField_iff ..).mpr (fun g hg ↦ ?_)
    rw [← hφ, show φ g = 1 from hg.1]; rfl
  · rw [val_map i φ hφ,hπ,← exp_nsmul]; simp [H,I]
  · exact fun hs ↦ hτ (e.symm.trans hs.1)

/-- Herbrand's theorem. -/
theorem map_localUpperOver (i : E →ₐ[F] L) (φ : Gal(L/F) →* Gal(E/F))
    (hφ : ∀ σ x, i (φ σ x) = σ (i x)) (r : ℝ) :
    (localUpperOver F L r).map φ = localUpperOver F E r := by
  refine congrFun (((isUpper_localUpperOver F L).map φ).eq_of_mass
    (isUpper_localUpperOver F E) fun τ hτ ↦ ?_) r
  classical
  let := Fintype.ofFinite Gal(L/F)
  rw [(isUpper_localUpperOver F L).mass_map φ τ hτ]
  unfold localUpperOver
  rw [(isLower_localLower F E).mass_eq hτ]
  trans ∑ σ with φ σ = τ, (jump (localLower F L) σ : ℝ) / Nat.card (localLower F L 0)
  · refine Finset.sum_congr rfl (fun σ hσ ↦ (isLower_localLower F L).mass_eq ?_)
    rintro rfl; exact hτ ((Finset.mem_filter.mp hσ).2.symm.trans (map_one φ))
  rw [← Finset.sum_div,← Nat.cast_sum,sum_jump i φ hφ τ hτ,
    ← ker_inf_card (localLower F L 0) φ,map_localLower_zero i φ hφ,
    Nat.cast_mul, Nat.cast_mul, mul_comm, mul_div_mul_left]
  exact (Nat.cast_pos.mpr Nat.card_pos).ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
