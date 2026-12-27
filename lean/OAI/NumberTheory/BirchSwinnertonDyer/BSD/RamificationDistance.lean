module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-!
# Inertia and displacement

Cardinality and fixed field behavior of local inertia. Displacement
on a uniformizer dominates displacement on any integer; its valuation
is the jump.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open IntermediateField LocalFld WithZero Common.Herbrand IsLocalRing
open scoped LocalNorm LocalIntAlgebra

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]
    (E : Type*) [NontriviallyNormedField E] [LocalFld E]
    [NormedAlgebra F E] [FiniteDimensional F E] [IsGalois F E]

omit [LocalFld E] [FiniteDimensional F E] in
lemma quotient_localFrob (i : E →ₐ[F] AlgebraicClosure F) (x : E) (hx : ‖x‖ ≤ 1) :
    ‖GalAbs.quotient i (localFrob F) x - x ^ Nat.card (LocalRes F)‖ < 1 := by
  rw [← norm_algHom i, map_sub, map_pow, GalAbs.quotient_apply]
  exact localFrob_spec F _ (by rwa [norm_algHom])


lemma localDeg_of_inertia (h : ∀ σ, σ ∈ localLower F E 0) :
    localDeg F E = 1 := by
  let := Fintype.ofFinite (LocalRes F)
  let i : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let σ := GalAbs.quotient i (localFrob F)
  rw [localDeg, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, orderOf_eq_one_iff]
  ext x
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ← Nat.card_eq_fintype_card]
  obtain ⟨x,rfl⟩ := residue_surjective x
  change _ = residue _ x
  rw [← map_pow, LocalInt.residue_eq, ← LocalInt.norm_coe]
  change ‖(x : E) ^ _ - (x : E)‖ < 1
  rw [← sub_add_sub_cancel _ (σ x)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [max_lt_iff,norm_sub_rev]
  exact ⟨quotient_localFrob F E i _ x.2, (mem_localLower_zero ..).mp (h σ) _ x.2⟩

lemma localDeg_fixed (H : Subgroup Gal(E/F)) (h : H ≤ localLower F E 0) :
    localDeg (fixedField H) E = 1 := by
  apply localDeg_of_inertia
  intro σ
  let σ' := (fixedField H).fixingSubgroupEquiv.symm σ
  have hσ' := h ((fixingSubgroup_fixedField H).le σ'.2)
  rw [mem_localLower_zero] at hσ' ⊢
  exact hσ'


lemma localRam_fixed (H : Subgroup Gal(E/F)) (h : H ≤ localLower F E 0) :
    localRam (fixedField H) E = Nat.card H := by
  rw [localRam_eq_iff, localDeg_fixed F E H h, mul_one,
    ← IsGalois.card_aut_eq_finrank,
    ← Nat.card_congr (fixedField H).fixingSubgroupEquiv.toEquiv,
    fixingSubgroup_fixedField]

private lemma card_map_localInertia (i : E →ₐ[F] AlgebraicClosure F) :
    Nat.card ((localInertia F).map (GalAbs.quotient i).toMonoidHom) = localRam F E := by
  have hidx : ((localInertia F).map (GalAbs.quotient i).toMonoidHom).index = localDeg F E := by
    rw [Subgroup.index_map, MonoidHom.range_eq_top.mpr (GalAbs.quotient_surjective i),
      Subgroup.index_top, mul_one, sup_comm]
    obtain ⟨j,rfl⟩ := GalAbs.embedding_surjective i
    have hk : (GalAbs.quotient (GalAbs.embedding j)).toMonoidHom.ker =
        (GalAbs.restrict j).range := by
      ext σ
      rw [GalAbs.mem_range_restrict]
      simp_rw [← GalAbs.quotient_apply]
      exact ⟨fun (h : GalAbs.quotient _ σ = 1) x ↦ by rw [h]; rfl,
        fun h ↦ AlgEquiv.ext fun x ↦ (GalAbs.embedding j).injective (h x)⟩
    rw [hk,index_range_restrict_sup_localInertia]
  rw [eq_comm,localRam_eq_iff, ← hidx, Subgroup.card_mul_index, IsGalois.card_aut_eq_finrank]


lemma map_localInertia_quotient (i : E →ₐ[F] AlgebraicClosure F) :
    (localInertia F).map (GalAbs.quotient i).toMonoidHom = localLower F E 0 := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨σ,hσ,rfl⟩
    rw [mem_localLower_zero]
    intro x hx
    change ‖GalAbs.quotient i σ x - x‖ < 1
    rw [← norm_algHom i, map_sub, GalAbs.quotient_apply]
    exact hσ _ (by rwa [norm_algHom])
  · rw [card_map_localInertia, ← localRam_fixed F E _ le_rfl,
      localRam_mul F (fixedField (localLower F E 0)) E]
    exact Nat.le_mul_of_pos_left _ (localRam_pos ..)

lemma card_localLower_zero :
    Nat.card (localLower F E 0) = localRam F E := by
  rw [← map_localInertia_quotient F E IsAlgClosed.lift, card_map_localInertia]

omit [FiniteDimensional F E] [IsGalois F E] in
lemma exists_residue_eq (h : localDeg F E = 1) (x : E) (hx : ‖x‖ ≤ 1) :
    ∃ y : F, ‖x - algebraMap F E y‖ < 1 := by
  have hs : Function.Surjective (algebraMap (LocalRes F) (LocalRes E)) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2
  obtain ⟨z,hz⟩ := hs (residue (LocalInt E) ⟨x,hx⟩)
  obtain ⟨y,rfl⟩ := residue_surjective z
  rw [← LocalRes.map_algebraMap,LocalRes.map_residue,eq_comm,LocalInt.residue_eq] at hz
  exact ⟨y,hz⟩


lemma step_Zm0 {x : ℤᵐ⁰} {n : ℤ} (h : x < exp n) : x ≤ exp (n-1) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← exp_log hx, exp_lt_exp] at h
  rwa [← exp_log hx, exp_le_exp, Int.le_sub_one_iff]

lemma norm_displacement_le (σ : Gal(E/F)) (hσ : σ ∈ localLower F E 0)
    (H : Subgroup Gal(E/F)) (hH : H ≤ localLower F E 0)
    (x y : E) (hx : x ∈ fixedField H) (hy : y ∈ fixedField H)
    (hx' : val E x = exp (-(Nat.card H : ℤ))) (hy' : ‖y‖ ≤ 1) :
    ‖σ y - y‖ ≤ ‖σ x - x‖ := by
  have hx0 : x ≠ 0 := by rintro rfl; exact exp_ne_zero (hx'.symm.trans (map_zero _))
  have hx1 : ‖x‖ < 1 := by
    rw [← val_lt_one,hx',← exp_zero,exp_lt_exp]
    simp
  let M := fixedField H
  have hc : Continuous (fun z : M ↦ ‖σ z - z‖) := by
    exact ((σ.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).sub
      continuous_subtype_val).norm

  have hcomp : IsCompact {z : M | ‖z‖ ≤ 1} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : M) 1
  obtain ⟨z,hz,hmax⟩ := hcomp.exists_isMaxOn ⟨⟨y,hy⟩,hy'⟩ hc.continuousOn
  apply (hmax (a := ⟨y,hy⟩) hy').trans
  change ‖σ z - z‖ ≤ _
  by_contra! b
  obtain ⟨w,hw⟩ := exists_residue_eq _ E (localDeg_fixed F E _ le_rfl) z hz
  let t : M := z - ⟨w, (mem_fixedField_iff _ _).mpr fun g hg ↦
    (mem_fixedField_iff _ _).mp w.2 g (hH hg)⟩
  have ht : ‖(t : E)‖ ≤ ‖x‖ := by
    change ‖algebraMap M E t‖ ≤ _
    rw [← val_le_val,hx',LocalFld.val_algebraMap,localRam_fixed F E H hH]
    have ht' : LocalFld.val M t ≤ exp (-1) := step_Zm0 (n := 0) (by rw [exp_zero, val_lt_one]; exact hw)
    simpa [← exp_nsmul] using pow_le_pow_left' ht' (Nat.card H)
  let u : E := (t : E) / x
  have hu : ‖u‖ ≤ 1 := by simpa [u,div_le_one (norm_pos_iff.mpr hx0)] using ht
  have hu' : ‖σ u - u‖ ≤ ‖σ z - z‖ := hmax (a := ⟨u,M.div_mem t.2 hx⟩) hu
  have e : σ z - z = (σ x - x) * σ u + x * (σ u - u) := by
    have hz : (z : E) = u*x + w := by simp [u,hx0,t]
    rw [hz,map_add,map_mul,(mem_fixedField_iff _ _).mp w.2 σ hσ]
    ring

  apply lt_irrefl ‖σ z - z‖
  conv_lhs => rw [e]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [max_lt_iff,norm_mul,norm_mul,norm_gal_apply]
  exact ⟨(mul_le_of_le_one_right (norm_nonneg _) hu).trans_lt b,
    (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt b) hx1)⟩

omit [FiniteDimensional F E] in
lemma mem_localLower_val (σ : Gal(E/F)) (i : ℕ) :
    σ ∈ localLower F E i ↔ ∀ x : E, ‖x‖ ≤ 1 → val E (σ x - x) ≤ exp (-((i+1 : ℕ) : ℤ)) := by
  let := galIntAction F E
  constructor
  · intro h x hx
    exact (mem_pow_iff ..).mp (h ⟨x,hx⟩)
  · intro h x
    exact (mem_pow_iff ..).mpr (h _ x.2)

lemma mem_localLower_uniformizer (σ : Gal(E/F)) (hσ : σ ∈ localLower F E 0)
    (π : E) (hπ : val E π = exp (-1)) (i : ℕ) :
    σ ∈ localLower F E i ↔ val E (σ π - π) ≤ exp (-((i+1 : ℕ) : ℤ)) := by
  rw [mem_localLower_val]
  constructor
  · intro h
    exact h π (by rw [← val_le_one,hπ,← exp_zero,exp_le_exp]; decide)
  · intro h x hx
    refine le_trans ((val_le_val E).mpr ?_) h
    exact norm_displacement_le F E σ hσ ⊥ bot_le π x (by simp) (by simp) (by simp [hπ]) hx

/-- For a nonidentity inertia element, jump is uniformizer-displacement valuation. -/
lemma val_displacement (σ : Gal(E/F)) (hσ : σ ∈ localLower F E 0) (hs : σ ≠ 1)
    (π : E) (hπ : val E π = exp (-1)) :
    val E (σ π - π) = exp (-(jump (localLower F E) σ : ℤ)) := by
  have h (i) := ((isLower_localLower F E).lt_jump hs i).trans
    (mem_localLower_uniformizer F E σ hσ π hπ i)

  apply le_antisymm
  · have hp := ((isLower_localLower F E).lt_jump hs _).mpr hσ
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hj]
    exact (h j).mp (by omega)
  · by_contra! b
    have := step_Zm0 b
    exact lt_irrefl _ ((h (jump (localLower F E) σ)).mpr (by
      rw [Nat.cast_add,Nat.cast_one,neg_add,← sub_eq_add_neg]
      exact this))

omit [FiniteDimensional F E] in
lemma normal_localLower (i : ℕ) : (localLower F E i).Normal where
  conj_mem σ hσ g := by
    rw [mem_localLower_val] at hσ ⊢
    intro x hx
    obtain ⟨x,rfl⟩ := g.surjective x
    rw [norm_gal_apply] at hx
    simpa only [AlgEquiv.mul_apply,show g⁻¹ (g x) = x from g.symm_apply_apply x,← map_sub,
      show ∀ y, val E (g y) = val E y from fun _ ↦ (val_eq_val E).mpr (norm_gal_apply ..)]
      using hσ x hx

omit [FiniteDimensional F E] in
lemma normal_localUpperOver (r : ℝ) : (localUpperOver F E r).Normal :=
  normal_localLower F E _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
