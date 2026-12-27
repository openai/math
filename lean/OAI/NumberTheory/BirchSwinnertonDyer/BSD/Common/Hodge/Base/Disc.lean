module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
public import Mathlib.RingTheory.Discriminant

/-! # Discriminant exponent of a local base -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base

open Module
open scoped LocalIntAlgebra

variable {p : Nat.Primes} (K : Base p) {ι : Type} [Fintype ι]

/-- Valuation of discriminant of an integral basis (see `discVal_eq`). -/
def discVal : ℤ :=
  sInf {z | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι ℚ_[p] K),
    (∀ x : K, ‖x‖ ≤ 1 ↔ ∀ i, ‖b.repr x i‖ ≤ 1) ∧
    z = Padic.valuation (Algebra.discr ℚ_[p] b)}


variable [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]

private theorem disc_le (b : Basis ι ℚ_[p] K)
    (hb : ∀ x : K, ‖x‖ ≤ 1 ↔ ∀ i, ‖b.repr x i‖ ≤ 1)
    (c : Basis κ ℚ_[p] K)
    (hc : ∀ x : K, ‖x‖ ≤ 1 ↔ ∀ i, ‖c.repr x i‖ ≤ 1) :
    Padic.valuation (Algebra.discr ℚ_[p] b) ≤ Padic.valuation (Algebra.discr ℚ_[p] c) := by
  have hc' (i) : ‖c i‖ ≤ 1 := (hc _).mpr fun j => by
    simp [Finsupp.single_apply]
    split <;> simp
  let e := c.indexEquiv b
  let P : Matrix ι ι ℤ_[p] :=
    .of fun i j => ⟨_, (hb _).mp (hc' (e.symm i)) j⟩
  let Q : Matrix ι ι ℚ_[p] := (algebraMap _ _).mapMatrix P
  have cmp :
      (Q.map (algebraMap _ K)).mulVec b = c ∘ e.symm := by
    funext i
    simpa only [Algebra.smul_def] using! b.sum_repr (c (e.symm i))
  have h := Algebra.discr_of_matrix_mulVec b Q
  rw [cmp, Algebra.discr_reindex] at h
  have hq : Q.det ^ 2 ≠ 0 := left_ne_zero_of_mul
    (h ▸ Algebra.discr_not_zero_of_basis ℚ_[p] c)
  rw [h, Padic.valuation_mul hq (Algebra.discr_not_zero_of_basis ℚ_[p] b)]
  rw [le_add_iff_nonneg_left, ← Padic.norm_le_one_iff_val_nonneg]
  unfold Q; rw [← RingHom.map_det, ← map_pow]
  exact (P.det ^ 2).property

theorem discVal_eq (b : Basis ι ℚ_[p] K)
    (hb : ∀ x : K, ‖x‖ ≤ 1 ↔ ∀ i, ‖b.repr x i‖ ≤ 1) :
    K.discVal = Padic.valuation (Algebra.discr ℚ_[p] b) := by
  unfold discVal
  apply IsLeast.csInf_eq
  refine ⟨⟨_, inferInstance, inferInstance, b, hb, rfl⟩, ?_⟩
  rintro _ ⟨κ,_,_,c,hc,rfl⟩
  exact disc_le K b hb c hc

omit [DecidableEq ι] in
lemma integralBasis_extends (b : Basis ι (LocalInt ℚ_[p]) (LocalInt K)) :
    ∃ d : Basis ι ℚ_[p] K, (∀ i, d i = b i) ∧
      (∀ x : K, ‖x‖ ≤ 1 ↔ ∀ i, ‖d.repr x i‖ ≤ 1) := by
  let v (i) : K := b i
  have := LocalInt.scalarTower ℚ_[p] K
  let f := (IsScalarTower.toAlgHom (LocalInt ℚ_[p]) (LocalInt K) K).toLinearMap
  have hli : LinearIndependent (LocalInt ℚ_[p]) v :=
    b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hr (x : LocalInt K) : (∑ i, (b.repr x i : ℚ_[p]) • v i) = (x : K) := by
    simpa only [map_sum, map_smul] using! congrArg f (b.sum_repr x)
  have hv : ⊤ ≤ Submodule.span ℚ_[p] (Set.range v) := by
    intro x _
    obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt ℚ_[p] (show 0 < 1 / (1+‖x‖) by positivity)
    have hx : ‖a • x‖ ≤ 1 := by
      rw [norm_smul]
      rw [lt_div_iff₀ (by positivity)] at ha'
      linarith
    apply (Submodule.smul_mem_iff _ (norm_pos_iff.mp ha)).mp
    change (↑(⟨_,hx⟩ : LocalInt K) : K) ∈ _
    rw [← hr]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let d := Basis.mk (hli.localization ℚ_[p] (nonZeroDivisors (LocalInt ℚ_[p]))) hv
  have hd (i) : d i = v i := Basis.mk_apply ..
  refine ⟨d, hd, fun x => ⟨fun hx i => ?_, fun hx => ?_⟩⟩
  · let y : LocalInt K := ⟨x, hx⟩
    have eq : d.equivFun x = fun i => (b.repr y i : ℚ_[p]) := by
      apply d.equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply]
      simp_rw [hd]
      exact (hr y).symm
    change ‖d.equivFun x i‖ ≤ 1
    rw [eq]
    exact (b.repr y i).property
  · rw [← d.sum_repr x]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ?_)
    rw [norm_smul, hd]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (hx i)) (b i).property

theorem discVal_eq' (b : Basis ι (LocalInt ℚ_[p]) (LocalInt K)) :
    K.discVal = Padic.valuation (Algebra.discr ℚ_[p] (fun i => (b i : K))) := by
  obtain ⟨d, hd, hz⟩ := K.integralBasis_extends b
  rw [K.discVal_eq d hz, funext hd]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
