module

public import OAI.NumberTheory.Langlands.Arch.ModerateGrowth.Growth
import OAI.NumberTheory.Langlands.Arch.Growth.Triangular
import OAI.NumberTheory.Langlands.Continuity
import OAI.NumberTheory.Langlands.HilbRep.SemiTopology
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Moderate growth bounds for Hilbert representations (closure)

Both operator norm and adjoint-action norm are submultiplicative weights,
so have polynomial growth. Use the seminorm estimates on smooth vectors.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open MGL LieAlg

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

private lemma operator (π : HilbRep (MGL n K)) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g, ‖π.ρ g‖ ≤ C * localHeight g ^ d := by
  refine Growth.moderate_arch (f := fun g => ‖π.ρ g‖) (fun g => norm_nonneg _) ?_ ?_
  · intro g h
    rw [map_mul]
    exact norm_mul_le ..
  · intro S hS
    obtain ⟨A,hA⟩ := π.bound_of_isCompact hS
    exact ⟨|A|, abs_nonneg _, fun g hg => (hA g hg).trans (le_abs_self _)⟩

private def adjInv (g : MGL n K) : LieAlg (MGL n K) →L[ℝ] LieAlg (MGL n K) :=
  (Ad g⁻¹).toLinearMap.toContinuousLinearMap

private lemma adj_bound :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : MGL n K,
      1 + ‖adjInv g‖ ≤ C * localHeight g ^ d := by
  refine Growth.moderate_of_continuous (f := fun g => 1 + ‖adjInv g‖)
    (fun g => by positivity) ?_ ?_
  · intro g h
    have he : adjInv (g*h) = (adjInv h).comp (adjInv g) := by
      ext X
      change Ad _ X = Ad _ (Ad _ X)
      rw [mul_inv_rev, Ad_mul]
    rw [he]
    linarith [(adjInv h).opNorm_comp_le (adjInv g), norm_nonneg (adjInv g), norm_nonneg (adjInv h)]
  · refine continuous_const.add (continuous_clm_apply.mpr (fun X => ?_)).norm
    change Continuous (fun g : MGL n K => Ad g⁻¹ X)
    have hh : Continuous (fun g : MGL n K => (g⁻¹, X)) := continuous_inv.prodMk continuous_const
    have hh' := (continuous_Ad (G := MGL n K)).comp hh
    exact hh'

public theorem moderateGrowth : ModerateGrowth where
  op := operator
  coeff_bound {K} _ _ _ {n} π T := by
    obtain ⟨d,C,hC,h⟩ := operator π
    obtain ⟨e,A,hA,ha⟩ := adj_bound (n := n) (K := K)
    obtain ⟨l,B,hB,hb⟩ := π.exists_norm_le_semi T
    refine ⟨d+e*l,B*C*A^l,π.semi l, by positivity, π.continuous_semi l, fun g v => ?_⟩
    let c := A * localHeight g ^ e
    have hc : 1 ≤ c := (by simp : 1 ≤ 1 + ‖adjInv g‖).trans (ha g)
    have had X : ‖Ad g⁻¹ X‖ ≤ c * ‖X‖ :=
      ((adjInv g).le_opNorm X).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left zero_le_one).trans (ha g)) (norm_nonneg _))
    calc
      _ ≤ B * (‖π.ρ g‖ * c ^ l * π.semi l v) :=
        (hb _).trans (mul_le_mul_of_nonneg_left (π.semi_sρ_le l g v hc had) hB.le)
      _ ≤ B * (C * localHeight g ^ d * c ^ l * π.semi l v) := by
        have := apply_nonneg (π.semi l) v
        have : 0 ≤ c := zero_le_one.trans hc
        gcongr
        exact h g
      _ = _ := by dsimp [c]; rw [mul_pow, pow_add, pow_mul]; ring

end OAI.NumberTheory.Langlands.Arch
