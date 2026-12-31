module

public import OAI.LieTheory.Langlands.SubTor.Chamber.Character
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Principal specialization and the Weyl dimension formula
-/

@[expose] public noncomputable section

namespace OAI.LieTheory.Langlands.SubTor.Chamber

open NumberTheory.Langlands

open AddMonoidAlgebra Classical Function _root_.MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
open Complex (I)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {T : SubTor G} (C : T.Chamber)


open Filter Topology

variable [IsCompactLie G] [ConnectedSpace G] [RootTheory.{u}] (hT : T.IsMax)
include hT

lemma denominator_eq : C.denominator = C.alternant C.rho := by
  let σ : UDual G := ⟨1, (URep.Class.simple_toClass 1).mp FRep.Class.simple_one⟩
  obtain ⟨hm, -, he⟩ := C.weyl_character hT σ
  have h0 := hm.isHighest.unique C.isTopWeight_one.isHighest
  rw [h0, zero_add] at he
  simpa [denChar, show σ.val = 1 from rfl] using he

lemma alt_swap (a b : T.h) (t : ℝ) :
    C.alt a (t • b) = C.alt b (t • a) := by
  let := Fintype.ofFinite T.W
  simp only [alt, finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv (Equiv.inv T.W) _ _ fun w ↦ ?_
  change _ = (C.sign w⁻¹ : ℂ) * Complex.exp (⟪w.val.symm b, t • a⟫ * I)
  rw [C.sign_inv hT, real_inner_smul_right, real_inner_smul_right,
    inner_w_symm, real_inner_comm]

lemma principal_specialization (σ : UDual G) (t : ℝ) :
    T.eval (t • C.rho) C.denominator * σ.val.char (T.exp (t • C.rho)).val =
      T.eval (t • (C.highest σ + C.rho)) C.denominator := by
  rw [← T.eval_formalChar, ← map_mul, ← denChar, (C.weyl_character hT σ).2.2,
    C.denominator_eq hT, C.eval_alternant, C.eval_alternant, C.alt_swap hT]

omit [IsCompactLie G] [ConnectedSpace G] [RootTheory.{u}] hT in
lemma limit_denominator (x : T.h) :
    Tendsto (fun t : ℝ ↦ T.eval (t • x) C.denominator / (t : ℂ)^C.pos.card)
      (𝓝[≠] 0) (𝓝 (∏ a ∈ C.pos, (⟪a, x⟫ : ℂ) * I)) := by
  simp_rw [C.eval_denominator, mul_div_assoc, ← Finset.prod_const, ← Finset.prod_div_distrib]
  have hp : Continuous (fun t : ℝ ↦ Complex.exp (⟪C.rho, t • x⟫ * I)) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ Complex.exp (⟪C.rho, t • x⟫ * I)) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
    simpa using (hp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [← one_mul (∏ a ∈ C.pos, (⟪a, x⟫ : ℂ) * I)]
  refine ht.mul (tendsto_finsetProd _ fun a _ ↦ ?_)
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - Complex.exp (-⟪a, t • x⟫ * I))
      (⟪a, x⟫ * I) 0 := by
    simp_rw [real_inner_smul_right]
    simpa using (((hasDerivAt_id' 0).mul_const ⟪a, x⟫).ofReal_comp.neg.mul_const I).cexp.const_sub 1
  simpa [Complex.real_smul, div_eq_inv_mul] using hd.tendsto_slope_zero

lemma dimension_formula (σ : UDual G) :
    (σ.dim : ℝ) = ∏ a ∈ C.pos, ⟪a, C.highest σ + C.rho⟫ / ⟪a, C.rho⟫ := by
  have ht : Tendsto (fun t : ℝ ↦ σ.val.char (T.exp (t • C.rho)).val)
      (𝓝[≠] 0) (𝓝 (σ.val.dim : ℂ)) := by
    have hc : Continuous (fun t : ℝ ↦ σ.val.char (T.exp (t • C.rho)).val) :=
      σ.val.continuous_char.comp ((continuous_subtype_val.comp T.continuous_exp).comp
        (continuous_id.smul continuous_const))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have he := tendsto_nhds_unique_of_eventuallyEq ((C.limit_denominator C.rho).mul ht)
    (C.limit_denominator (C.highest σ + C.rho)) (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [div_mul_eq_mul_div, C.principal_specialization hT])
  rw [Finset.prod_div_distrib, eq_div_iff_mul_eq
    (Finset.prod_pos (fun a ha ↦ C.strict_rho hT a ha)).ne']
  apply Complex.ofReal_injective
  push_cast
  apply mul_right_cancel₀ (pow_ne_zero C.pos.card Complex.I_ne_zero)
  rw [mul_assoc, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, mul_comm]
  exact he

end OAI.LieTheory.Langlands.SubTor.Chamber
