module

public import OAI.NumberTheory.ABC.Residual.Formal
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import OAI.NumberTheory.ABC.Witt.Eval

/-!
# Substituting after truncation

The terms discarded from `formal` are high-weight in the increment.
If this increment itself vanishes to high weighted order in each slot
(as it will, by §2 and the relation at each label), the substitution
of the formal residual gives the desired identity on Witt jets.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Residual

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime]

/-- The discarded terms are of high weight in the increment. -/
theorem high_formal_sub_kept [Fintype ι] (r : ℝ)
    (e : ι → ℕ) (f : WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)

theorem waeval_formal [Fintype ι] {A : Type*} [CommRing A] [Algebra R A]
    (e : ι → ℕ) (f : WP (Fin 2) s R) (g : ι → W p s A) (Δ y : W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i, g i ^ e i) + Δ, y] f := by
  rw [formal, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign], by simp [Var.assign]⟩

variable [Fintype ι] {σ : Type*}

/-- Substituting after extraction recovers the original jets. It's
enough that the slot polynomials substituted for the increment are low
after shifting. That is, their indices respect the slot weights. -/
theorem jet_substitute [NeZero s]
    {e b : ι → ℕ} {f : WP (Fin 2) s R} {r : ℝ}
    (hextract : (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f)
    {z : σ → W p s R}
    (g : ι → W p s (WP σ s R)) (Δ y : W p s (WP σ s R))
    (hΔ : WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i, g i ^ e i) + Δ, y] f)
      ((∏ i, W.base (g i) ^ b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq : (∏ i, W.base (g i) ^ b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract, Var.base, Var.assign, W.base_apply]
  rw [eq, ← waeval_formal, Jet, ← map_sub, algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i : σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v, j⟩
  cases v
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw

end OAI.NumberTheory.ABC.Residual
