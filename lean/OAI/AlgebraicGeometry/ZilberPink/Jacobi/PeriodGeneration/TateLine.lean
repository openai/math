module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.TateSummand

/-!
# Injecting a Tate panel from a vector
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Pink PurePeriod Period
open Purity Arith.Local
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

-- ar adapts Polarizations.Book.book_isHom.
lemma inject (V : Panel 2 H n) (b : ℤ)
    (v : n → ℂ) (rat : IsRationalPoint ℚ v) (nz : v ≠ 0) (d : n → H.A)
    (tr : ∀ x y w, (dyad (V.tr x y w)).val *ᵥ v =
      ((stdEmbInt 2 (H.chi 2 w).val) ^ b) • v)
    (act : ∀ x u, ((V.fiber x).action u).val *ᵥ v = hodgeChar (-b,-b) u • v)
    (period : ∀ x, (V.P x).val *ᵥ ((H.eval x) ∘ d) = (tatePeriod ^ (-b)) • v) :
    ∃ f : (Panel.tate _ _ b).Map V, f.Mono := by
  have : IsRationalPoint ℚ (replicateCol Unit v) :=
    fun σ h => congrArg (replicateCol Unit) (rat σ h)
  obtain ⟨β,e⟩ := isRationalPoint_matrix_iff_range.mp this
  refine ⟨⟨⟨β,?_,?_⟩,replicateCol Unit d,?_⟩,?_⟩
  · intro x y w
    apply Matrix.map_injective (stdEmb 2).injective
    simp only [Matrix.map_mul]
    suffices (dyad (V.tr x y w)).val * β.map (algebraMap ℚ ℂ) =
        β.map (algebraMap ℚ ℂ) * (dyad ((Panel.tate _ _ b).tr x y w)).val by
      rw [Subsingleton.elim (algebraMap ℚ ℂ)
        ((stdEmb 2).comp (algebraMap ℚ ℚ_[2]))] at this
      exact this
    rw [e,tate_tr,scalar_val, Matrix.mul_smul,Matrix.mul_one,← replicateCol_mulVec,
      tr,replicateCol_smul,Units.val_zpow_eq_zpow_val]
    rfl
  · intro x
    refine isHom_of_intertwine β fun u => ?_
    rw [e,tate_act,Matrix.mul_smul,Matrix.mul_one,← replicateCol_mulVec,
      act,replicateCol_smul]
  · intro x
    change (V.P x).val * replicateCol Unit ((H.eval x) ∘ d) = β.map _ * _
    rw [e,Panel.tate,Panel.powers_P,scalar_val,Matrix.mul_smul,Matrix.mul_one,
      ← replicateCol_mulVec,period,replicateCol_smul, Units.val_zpow_eq_zpow_val]
    rfl
  · apply (injective_mulVec_map_iff β (algebraMap ℚ ℂ)).mp
    rw [e,mulVec_injective_iff,linearIndependent_unique_iff]
    exact nz

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
