module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Seeds
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Generated

/-!
# FieldRecovery budget from finite seeds
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

lemma ballast : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ (u : ★ ℝ), X.formCoeffs ∪ ReturnEstimates.tinyInts u ⊆ ReturnEstimates.tinyField u := by
  eventually M =>
  intro X lim u z hz
  let F := adjoin ℚ (ReturnEstimates.tinyInts u)
  change z ∈ algebraicClosure F (★ ℂ)
  rcases hz with n|i
  · exact mem_algebraicClosure_iff.mpr ((‡algebraic_formCoeffs lim z n).tower_top F)
  · exact (algebraicClosure F (★ ℂ)).algebraMap_mem ⟨z,subset_adjoin _ _ i⟩

lemma ripe : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {i : Ix} {x : ReturnEstimates.Space i} {u}, Huge u →
    ReturnEstimates.Pays (.poly u) x → ∀ {F}, Seeds X u x F →
    ∃ n : ℕ, ∀ k : ★ ℝ, u^n ≤ k →
      u ≤ k ∧ ∀ z : F, cnorm z ≤ OrderBound.ScaleError k := by
  eventually M =>
  rintro X lim i x u huge pay F ⟨S,s,rfl,seed⟩
  have := ‡ReturnEstimates.book
  obtain ⟨κ,dews⟩ := ‡ReturnEstimates.poly_generated_bound huge s (by
    intro z hz
    rcases seed hz with c|⟨a,rfl⟩
    · have q := (‡ReturnEstimates.tinyField_mem huge).mp (‡ballast lim u c)
      exact (q.low huge).poly
    · exact pay _)
  refine ⟨κ*2+1,fun k hk => ⟨(le_self_pow₀ huge.one_le (by omega)).trans hk,fun z =>
    (dews z z.property).trans ?_⟩⟩
  have sq : (u^κ)^2 ≤ k := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ huge.one_le (Nat.le_succ _)).trans hk
  unfold OrderBound.ScaleError swell
  transfer [sq]
  apply Real.exp_le_exp.mpr
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by simpa using sq)

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
