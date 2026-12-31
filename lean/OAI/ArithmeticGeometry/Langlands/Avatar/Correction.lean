module

public import OAI.NumberTheory.Langlands.Embedding
public import OAI.NumberTheory.Langlands.Slope
public import OAI.NumberTheory.Langlands.LocalFieldTime
public import Mathlib.Algebra.BigOperators.Expect

import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.AdeleLevel

public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.AdeleBasic

/-! # Algebraic corrections to smooth idèle characters -/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Avatar

open NumberTheory.Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]



private abbrev Emb (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :=
  (Σ v : FinPlace F, PEmbedding p v.Comp)

private noncomputable local instance : Fintype (Emb F p) :=
  have : Finite (Emb F p) := Finite.of_injective _ pEmbeddingRes_injective
  Fintype.ofFinite _

variable (k : (F →+* QpBar p) → ℤ)

private def fac (t : Emb F p) (x : Idele F) : (QpBar p)ˣ :=
  Units.map t.2.1.toMonoidHom (Idele.eval t.1.toPlace x) ^ k (pEmbeddingRes t)

set_option backward.isDefEq.respectTransparency.types false in
/-- The p-adic label correction (positive powers). -/
@[no_expose]
def pCorr : Idele F →ₜ* (QpBar p)ˣ where
  toFun x := ∏ t : Emb F p, fac k t x
  map_one' := by simp [fac]
  map_mul' x y := by simp [fac,mul_zpow,Finset.prod_mul_distrib]
  continuous_toFun := by
    refine continuous_finsetProd _ fun t _ => ?_
    exact ((Units.continuous_map t.2.2.continuous).comp (Idele.eval _).continuous).zpow _

private lemma pCorr_val (x) :
    (pCorr k x : QpBar p) = ∏ t : Emb F p,
      t.2.1 (x t.1.toPlace) ^ k (pEmbeddingRes t) := by

  change ((∏ t : Emb F p, fac k t x) : (QpBar p)ˣ).val = _
  simp [fac]

lemma pCorr_single (v : FinPlace F) (x : v.Compˣ) :
    (pCorr k (Idele.single v.toPlace x) : QpBar p) =
      ∏ᶠ τ : PEmbedding p v.Comp, τ.1 x ^ k (pEmbeddingRes ⟨v, τ⟩) := by
  have hinj : Function.Injective (Sigma.mk v : _ → Emb F p) := sigma_mk_injective
  have := Finite.of_injective _ hinj
  let := Fintype.ofFinite (PEmbedding p v.Comp)
  rw [pCorr_val,finprod_eq_prod_of_fintype]
  symm
  apply Fintype.prod_of_injective _ hinj
  · rintro ⟨w, τ⟩ h
    have hne : w ≠ v := by rintro rfl; exact h ⟨_,rfl⟩
    have hne' : w.toPlace ≠ v.toPlace := by simpa
    simp [Idele.single_of_ne hne']
  · intro τ; simp

lemma pCorr_principal (hs : Function.Surjective (pEmbeddingRes (F := F) (p := p))) (x : Fˣ) :
    (pCorr k (Idele.principal F x) : QpBar p) = ∏ τ, τ x ^ k τ := by
  rw [pCorr_val]
  exact Fintype.prod_equiv (Equiv.ofBijective _ ⟨pEmbeddingRes_injective,hs⟩)
    _ _ (fun _ => rfl)

lemma pCorr_inf (v : InfinitePlace F) (x : v.Compˣ) :
    pCorr k (Idele.single v.toPlace x) = 1 := by
  apply Units.ext
  rw [pCorr_val]
  exact Finset.prod_eq_one (fun t _ => by simp [Idele.single_of_ne (show t.1.toPlace ≠ v.toPlace by simp)])


open Topology Filter

/-- Criterion used for characters after correction: trivial near 1 in each component,
and even trivial on units nearly everywhere. -/
lemma eventually_one {M : Type*} [CommMonoid M] [TopologicalSpace M] [T2Space M]
    (f : Idele F →ₜ* M)
    (h : ∀ v : Place F, ∀ᶠ x in 𝓝 (1 : v.Compˣ), f (Idele.single v x) = 1)
    (ha : ∀ᶠ v : FinPlace F in cofinite, ∀ x ∈ v.toPlace.ringUnits, f (Idele.single v.toPlace x) = 1) :
    ∀ᶠ x in 𝓝 1, f x = 1 := by
  let s := {v : Place F | ∀ x ∈ v.ringUnits, f (Idele.single v x) = 1}
  have hs : sᶜ.Finite := Place.eventually_iff_finite.mpr ha
  have hx : ∀ᶠ x : Idele F in 𝓝 1, ∀ v ∈ sᶜ, f (Idele.single v (x v)) = 1 :=
    (eventually_all_finite hs).mpr fun v _ => (Idele.eval v).continuous.tendsto' _ _ (map_one (Idele.eval v)) (h v)
  filter_upwards [hx,(Idele.isOpen_level sᶜ).mem_nhds (Idele.level sᶜ).one_mem] with x h1 h2
  rw [← ((Idele.hasProd_single x).map f f.continuous).tprod_eq]
  refine Eq.trans (tprod_congr (g := fun _ => 1) ?_) (by simp)
  intro v
  by_cases hv : v ∈ sᶜ
  · exact h1 _ hv
  · exact (not_not.mp hv) _ (h2 _ hv)


open scoped BigOperators

section Slope
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
  (ι : A →+* QpBar p) (v : FinPlace F)

private lemma bijOn (hs : Function.Surjective (pEmbeddingRes (F := F) (p := p))) :
    Set.BijOn (fun τ : PEmbedding p v.Comp => (embComp F ι).symm (pEmbeddingRes ⟨v,τ⟩))
      Set.univ (v.labelFiber ι) := by
  refine ⟨fun τ _ => ?_, ?_, ?_⟩
  · rw [Finset.mem_coe,FinPlace.mem_labelFiber]; intro x; simp [norm_pEmbeddingRes]
  · exact (((embComp F ι).symm.injective.comp pEmbeddingRes_injective).comp
      sigma_mk_injective).injOn
  · intro τ hτ
    obtain ⟨⟨w,t⟩,ht⟩ := hs (embComp F ι τ)
    have : w = v := by
      ext x
      rw [← FinPlace.abv_int_lt_one_iff, ← FinPlace.abv_int_lt_one_iff,
        ← norm_pEmbeddingRes w t, ht]
      rw [Finset.mem_coe,FinPlace.mem_labelFiber] at hτ
      rw [← hτ]; rfl
    subst w
    exact ⟨t, trivial, (congrArg _ ht).trans ((embComp F ι).symm_apply_apply τ)⟩


lemma log_norm_pCorr_single (hs : Function.Surjective (pEmbeddingRes (F := F) (p := p)))
    (hc : Nat.card (PEmbedding p v.Comp) = absDegree v.Comp)
    (l : (F →+* A) → ℤ) (x : v.Compˣ) :
    Real.log ‖(pCorr (fun τ => l ((embComp F ι).symm τ))
        (Idele.single v.toPlace x) : QpBar p)‖ =
      -(localTime _ x).toAdd * (𝔼 τ ∈ v.labelFiber ι, (l τ : ℝ)) := by
  have hi : Function.Injective (Sigma.mk v : _ → Emb F p) := sigma_mk_injective
  have := Finite.of_injective _ hi
  let := Fintype.ofFinite (PEmbedding p v.Comp)
  let s (τ : PEmbedding p v.Comp) := l ((embComp F ι).symm (pEmbeddingRes ⟨v,τ⟩))
  have he : (𝔼 τ, (s τ : ℝ)) = (𝔼 τ ∈ v.labelFiber ι, (l τ : ℝ)) := by
    obtain ⟨h₁,h₂,h₃⟩ := bijOn ι v hs
    exact Finset.expect_bij (fun τ _ => (embComp F ι).symm (pEmbeddingRes ⟨v,τ⟩)) (fun τ _ => h₁ (Set.mem_univ τ))
      (fun _ _ => rfl)
      (fun τ _ σ _ => h₂ trivial trivial)
      (fun τ hτ => let ⟨a,_,ha⟩ := h₃ hτ; ⟨a,Finset.mem_univ _,ha⟩)

  have hd : (absDegree v.Comp : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos v.Comp).ne'
  rw [pCorr_single,finprod_eq_prod_of_fintype,norm_prod, Real.log_prod,
    ← he,Finset.expect_eq_sum_div_card,localTime_norm,neg_neg,Finset.card_univ,
    ← Nat.card_eq_fintype_card,hc,mul_comm (absDegree v.Comp : ℝ),mul_assoc,
    mul_div_cancel₀ _ hd,Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [norm_zpow,Real.log_zpow,τ.2.norm_map_of_map_zero (map_zero _),mul_comm]
  · intro τ _
    exact norm_ne_zero_iff.mpr (zpow_ne_zero _ ((map_ne_zero _).mpr x.ne_zero))

end Slope
end OAI.ArithmeticGeometry.Langlands.Avatar
