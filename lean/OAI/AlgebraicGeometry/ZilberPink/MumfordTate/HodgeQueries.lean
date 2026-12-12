module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Target
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix
import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarExtension
import OAI.AlgebraicGeometry.ZilberPink.Period.FieldVelocity

/-!
# Hodge calls
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

lemma cov_std {I K : Type} [Fintype I] [Field K] [CharZero K]
    {d : I → ℤ} (D : Derivation ℚ K K) {B : Matrix I I K}
    (h : ∀ i j, d i < d j - 1 → B i j = 0) :
    ModuleFlag.Griff (FlagInterpolation.std d) (cov D B) := by
  intro p v y
  rw [mem_std] at y ⊢
  intro i b
  rw [cov_apply,Pi.add_apply, Function.comp_apply, y i (by omega), _root_.map_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  change B i j * v j = 0
  by_cases a : d j < p
  · rw [y j a, mul_zero]
  rw [h i j (by omega), zero_mul]

lemma high_std : ∀ᵂ M, ∀ {X : InternalSystem} [Finite X.index.E], ☆(X.X.Good) →
    ∀ {e : ★TensorExpr} [Finite (X.track e).E] {d w}, MarkGrades X e d w →
    ∀ {K : Type} [Field K] [CharZero K] {f : K →+* ★ℂ} {x}, PlaceIn f X x →
    High X e f x d (FlagInterpolation.std d) := by
  eventually M =>
  intro X _ g e _ d w grades K _ _ f x hx
  refine ⟨?_, le_rfl, fun A h D => cov_std D ?_⟩
  · obtain ⟨a,b,c⟩ := finite_std (R:=K) (d:=d)
    exact ⟨a,c,b⟩
  obtain ⟨u,hu⟩ := ‡exists_tempo hx D
  intro i j hij
  have tij : asVec ℤ (X.track e).E ✧(wt e X.X.grade) i <
      asVec ℤ (X.track e).E ✧(wt e X.X.grade) j - 1 := by
    rw [← grades.grade]
    change (d i : ★ℤ) < (d j : ★ℤ) - 1
    exact_mod_cast hij
  apply f.injective
  change (A D).map f i j = f 0
  rw [h D u hu, _root_.map_zero]
  lin_transfer [g,tij]
  intro g tij
  apply lieAction_support _ _ _ _ tij
  intro i j lt
  simp [Form.atVec, Matrix.sum_apply, g.adapted _ _ _ lt]

lemma awake_std [M : World] [Arith M] (X : InternalSystem) (e : ★TensorExpr) [Finite (X.track e).E]
    {K : Type} [Field K] (σ : K →+* ★ℂ) (d) (y) :
    awake X e σ (FlagInterpolation.std d) y = asleep X e d y := by
  have t := shows_scale σ (Shows.one (d:=d))
  rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)] at t
  have u := t.2
  rw [awake, ← u, push_one]; rfl

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
