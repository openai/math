module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Closure
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Effective search space for test fields

The Minkowski strategy to find small generators follows Mathlib,
`NumberTheory.NumberField.Discriminant.Basic`, last section.
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

open NumberField Module Polynomial IntermediateField

section

open scoped ENNReal NNReal
open mixedEmbedding

variable (L : Type) [Field L] [NumberField L]

private theorem small_generator {n D : ℕ}
    (hn : finrank ℚ L ≤ n) (hd : (discr L).natAbs ≤ D) :
    ∃ x : 𝓞 L, ℚ⟮(x:L)⟯ = ⊤ ∧ ∀ w : InfinitePlace L, w x ≤ 2^n * (D+1) + (1:ℝ) := by
  let B : ℝ≥0 := 2^n * (D+1)
  have hb : minkowskiBound L 1 < B := by
    have hc : NNReal.sqrt ‖discr L‖₊ < D + (1:ℝ≥0) := by
      have : ‖discr L‖ ≤ (D:ℝ) := by
        rw [← Nat.cast_le (α := ℝ)] at hd
        simpa [Int.norm_eq_abs] using hd
      rw [← NNReal.coe_lt_coe]
      push_cast
      exact Real.sqrt_lt (norm_nonneg _) (by positivity) |>.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) D])
    simp only [minkowskiBound, mixedEmbedding.finrank,
      volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis]
    simp
    calc
      _ ≤ (NNReal.sqrt ‖discr L‖₊ : ℝ≥0∞) * 2^n :=
        mul_le_mul'
          (mul_le_of_le_one_left' (pow_le_one₀ (by positivity) (by simp)))
          (pow_le_pow_right₀ (by norm_num) hn)
      _ < (B : ℝ≥0∞) := by
        rw [mul_comm]
        simpa using ENNReal.coe_lt_coe.mpr
          (show (2^n) * NNReal.sqrt ‖discr L‖₊ < B from mul_lt_mul_of_pos_left hc (by positivity))
  have extend (f : ℝ≥0) (hf : 1 ≤ f) : minkowskiBound L 1 < (f : ℝ≥0∞) * B :=
    hb.trans_le (le_mul_of_one_le_left' (by exact_mod_cast hf))
  have bm : (B : ℝ) = 2^n * (D+1) := by simp [B]
  rw [← bm]
  let w : InfinitePlace L := Classical.ofNonempty
  by_cases h : w.IsReal
  · obtain ⟨x, hx, hi⟩ := exists_primitive_element_lt_of_isReal L h
      (extend _ (one_le_convexBodyLTFactor L))
    refine ⟨x, hx, fun v ↦ (hi v).le.trans ?_⟩
    simp
  · obtain ⟨x, hx, hi⟩ := exists_primitive_element_lt_of_isComplex L
      (InfinitePlace.not_isReal_iff_isComplex.mp h) (extend _ (one_le_convexBodyLT'Factor L))
    refine ⟨x, hx, fun v ↦ (hi v).le.trans ?_⟩
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [B.coe_nonneg]

theorem primitive_of_discr_bound {n D : ℕ}
    (hn : finrank ℚ L ≤ n) (hd : (discr L).natAbs ≤ D) :
    ∃ P, Box n (2^n * (D+1) + 1) P ∧ ∃ x : L, aeval x P = 0 ∧ ℚ⟮x⟯ = ⊤ := by
  obtain ⟨x, hx, hw⟩ := small_generator L hn hd
  let p := minpoly ℚ (x:L)
  let Q := p.map (algebraMap ℚ ℂ)
  have hp : p.Monic := minpoly.monic (IsIntegral.of_finite _ _)
  have hz (z : ℂ) (h : z ∈ Q.roots) : IsIntegral ℤ z ∧ ‖z‖ ≤ ((2^n * (D+1) + 1 : ℕ) : ℝ) := by
    obtain ⟨φ, rfl⟩ := exists_algHom_of_splits_of_aeval
      (fun s ↦ ⟨IsIntegral.of_finite _ _, IsAlgClosed.splits _⟩)
      (show aeval z p = 0 from (mem_roots_map hp.ne_zero).mp h)
    push_cast
    exact ⟨x.isIntegral_coe.map φ, hw (InfinitePlace.mk φ.toRingHom)⟩
  have hq : Q.natDegree ≤ n :=
    ((hp.natDegree_map _).trans_le (minpoly.natDegree_le _)).trans hn
  obtain ⟨P, hP, e⟩ := exists_box (hp.map _) hq ⟨p, rfl⟩
    (fun z h ↦ (hz z h).1) (fun z h ↦ (hz z h).2)
  have h : P.map (algebraMap ℤ ℚ) = p := by
    apply Polynomial.map_injective _ (algebraMap ℚ ℂ).injective
    rw [Polynomial.map_map, Subsingleton.elim ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))
      (Int.castRingHom ℂ)]
    exact e
  exact ⟨P, hP, x, by rw [← aeval_map_algebraMap ℚ, h]; exact minpoly.aeval .., hx⟩

end

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem family_primitive {S : Finset (FPlace K)} {d} {L}
    (hf : Family (standard K) S d L) :
    let n := finrank ℚ K * d
    let R := (discr K).natAbs * ∏ v ∈ S, v.p.val
    let D := (n.factorial * R)^n.factorial
    ∃ P, Box n (2^n * (D+1) + 1) P ∧
      ∃ x : AlgebraicClosure K, aeval x P = 0 ∧ K⟮x⟯ = L.1 := by
  have := NumberField.of_module_finite K L
  have hn : finrank ℚ L ≤ finrank ℚ K * d := by
    rw [← finrank_mul_finrank ℚ K L, ← IsGalois.card_aut_eq_finrank K L]
    exact Nat.mul_le_mul_left _ hf.2
  obtain ⟨P, hP, x, he, hx⟩ := primitive_of_discr_bound L hn (family_discr_bound hf)
  refine ⟨P, hP, x, (aeval_algebraMap_eq_zero_iff _ x P).mpr he, le_antisymm
    (adjoin_simple_le_iff.mpr x.2) ?_⟩
  let B := K⟮(x : AlgebraicClosure K)⟯
  have h : (⊤ : IntermediateField ℚ L) ≤
      (B.comap L.1.val).restrictScalars ℚ := by
    rw [← hx]
    exact adjoin_simple_le_iff.mpr (mem_adjoin_simple_self _ _)
  exact fun y hy ↦ h (mem_top (x := (⟨y, hy⟩ : L)))

theorem hermite (S : Finset (FPlace K)) (d : ℕ) :
    {L | Family (standard K) S d L}.Finite := by
  let n := finrank ℚ K * d
  let D := (n.factorial * ((discr K).natAbs * ∏ v ∈ S, v.p.val))^n.factorial
  let b := 2^n * (D+1) + 1
  let Ω := AlgebraicClosure K
  have := finite_box n b
  have h := Set.finite_iUnion fun P : {P // Box n b P} ↦ P.1.rootSet_finite Ω
  have hi : Function.Injective (fun L : Ext K ↦ L.1) := by rintro ⟨L⟩ ⟨N⟩ rfl; rfl
  refine ((h.image fun x ↦ K⟮x⟯).preimage hi.injOn).subset ?_
  intro L hf
  obtain ⟨P, hP, x, he, hx⟩ := family_primitive hf
  exact ⟨x, Set.mem_iUnion.mpr ⟨⟨P, hP⟩, mem_rootSet.mpr ⟨hP.monic.ne_zero, he⟩⟩, hx⟩

theorem least_cover (S : Finset (FPlace K)) (d : ℕ) :
    ∃ L, IsLeast {L | Cover (standard K) S d L} L := by
  let hf := hermite S d
  refine ⟨hf.toFinset.sup id, ⟨?_, fun R h ↦ Finset.le_sup (f := id)
      (hf.mem_toFinset.mpr h)⟩, fun R h ↦
      Finset.sup_le fun N hn ↦ h.2 N (hf.mem_toFinset.mp hn)⟩
  intro v hv σ hσ
  rw [← MonoidHom.mem_ker, restr_ker]
  apply Finset.sup_induction (p := fun L : Ext K ↦ σ ∈ L.1.fixingSubgroup)
  · change σ ∈ (⊥ : IntermediateField K (AlgebraicClosure K)).fixingSubgroup
    rw [fixingSubgroup_bot]
    trivial
  · intro L hL N hN
    change σ ∈ (L.1 ⊔ N.1).fixingSubgroup
    rw [fixingSubgroup_sup]
    exact ⟨hL, hN⟩
  · intro N hn
    rw [← restr_ker]
    exact (hf.mem_toFinset.mp hn).1 v hv σ hσ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
