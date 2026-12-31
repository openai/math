module

public import OAI.NumberTheory.Langlands.CMOrbit
public import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Enlarge the coefficient field inside an algebraic closure of ℚ

`cmFilter` is a nontrivial filter concentrating on finite Galois CM fields.
We automatically have `E ≤ K` eventually along this filter, for any prescribed
finite collection of finite totally real or CM fields E.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter NumberField IntermediateField

variable (Q : Type) [Field Q] [CharZero Q]

def cmFilter : Filter (IntermediateField ℚ Q) :=
  Filter.map (fun E : FiniteGaloisIntermediateField ℚ Q =>
    E.toIntermediateField ⊓ maximalCM Q) atTop

instance : (cmFilter Q).NeBot := by
  unfold cmFilter
  infer_instance

variable {Q} [IsAlgClosure ℚ Q]

theorem cmFilter_eventually_inf_le (E : IntermediateField ℚ Q) [FiniteDimensional ℚ E] :
    ∀ᶠ F in cmFilter Q, E ⊓ maximalCM Q ≤ F := by
  let E' : FiniteGaloisIntermediateField ℚ Q := {
    normalClosure ℚ E Q with
    finiteDimensional := normalClosure.is_finiteDimensional ℚ E Q
    isGalois := IsGalois.normalClosure ℚ E Q
  }
  rw [cmFilter, eventually_map]
  exact (eventually_ge_atTop E').mono fun F h => inf_le_inf_right _
    ((IntermediateField.le_normalClosure E).trans h)

theorem cmFilter_eventually_le (E : IntermediateField ℚ Q) [FiniteDimensional ℚ E]
    (h : E ≤ maximalCM Q) :
    ∀ᶠ F in cmFilter Q, E ≤ F := by
  simpa [inf_eq_left.mpr h] using cmFilter_eventually_inf_le E

theorem cmFilter_eventually_mem {x : Q} (h : x ∈ maximalCM Q) :
    ∀ᶠ F in cmFilter Q, x ∈ F := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  exact (cmFilter_eventually_inf_le ℚ⟮x⟯).mono fun _ hle =>
    hle ⟨mem_adjoin_simple_self ℚ _, h⟩

lemma maximalCM_isGalois : IsGalois ℚ (maximalCM Q) :=
  (InfiniteGalois.normal_iff_isGalois _).mp fixingSubgroup_maximalCM_normal

private lemma galois_inf {k K : Type} [Field k] [Field K] [Algebra k K]
    (E : FiniteGaloisIntermediateField k K) (F : IntermediateField k K)
    (h : IsGalois k F) : IsGalois k ↥(E.toIntermediateField ⊓ F) := by infer_instance

private lemma cmFilter_eventually_aux :
    ∀ᶠ (F : IntermediateField ℚ Q) in cmFilter Q, FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ F ≤ maximalCM Q := by
  rw [cmFilter, eventually_map]
  exact Eventually.of_forall fun E =>
    ⟨inferInstance, galois_inf E _ maximalCM_isGalois, inf_le_right⟩

theorem cmFilter_eventually :
    ∀ᶠ (F : IntermediateField ℚ Q) in cmFilter Q,
      FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ IsCMField F := by
  have : IsAlgClosed Q := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Q) (n := 2) (by decide)
  have hnorm (σ : Q →+* ℂ) : ‖σ i‖^2 = ((1 : ℚ) : ℝ) := by
    rw [← norm_pow, ← map_pow, hi, map_neg, map_one, norm_neg, norm_one, Rat.cast_one]
  have hm := mem_maximalCM_of_norm_sq (Algebra.IsAlgebraic.isAlgebraic _) _ hnorm
  apply (cmFilter_eventually_aux.and (cmFilter_eventually_mem hm)).mono
  rintro F ⟨⟨hd, hg, hle⟩, hiF⟩
  refine ⟨hd, hg, ?_⟩
  obtain h|h := real_or_CM_of_maximalCM_top ((intermediate_le_maximalCM_iff F).mp hle)
  · obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    let τ := (IsTotallyReal.complexEmbedding_isReal σ).embedding
    have : (τ ⟨i, hiF⟩) ^ 2 = -1 := by
      rw [← map_pow, show (⟨i, hiF⟩ : F) ^ 2 = -1 from Subtype.ext hi, map_neg, map_one]
    exact False.elim (not_lt_of_ge (sq_nonneg _) (this.trans_lt (by norm_num)))
  exact h

theorem exists_cm_enlargement (E : IntermediateField ℚ Q) [FiniteDimensional ℚ E]
    (h : E ≤ maximalCM Q) :
    ∃ F : IntermediateField ℚ Q, (FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ IsCMField F) ∧ E ≤ F :=
  (cmFilter_eventually.and (cmFilter_eventually_le E h)).exists

end OAI.NumberTheory.Langlands
