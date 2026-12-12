module

public import OAI.AlgebraicGeometry.ZilberPink.Period.AlgebraicCoefficients
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Coordinate
import OAI.AlgebraicGeometry.ZilberPink.Period.Coefficients

/-!
# Equivariance of the tensorSystem form

External automorphisms over the tiny field. Compare
Echo.echo_entry (in particular expand_form
has adapted proof from there).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

abbrev form [M : World] (X : InternalSystem) (x d : Space X.index) :=
  asMat ℂ X.rank.E X.rank.E ✧(X.X.ω.atVec x d)

lemma expand_form : ∀ᵂ M, ∀ (X : InternalSystem) [Finite X.index.E] (x d : Space X.index) r c,
    form X x d r c = ∑ j, atIdx d j * (X.entryPoly j r c).eval x := by
  eventually M =>
  intro X _ x d r c
  refine (‡via_sum ✧(fun a => d a * MvPolynomial.eval x (X.X.ω a r c)) ?_ ?_).symm
  · transfer; intros; rfl
  · simp only [form, asMat, of_apply, id_toIx, Equiv.refl_apply]
    transfer
    simp [Form.atVec, Matrix.sum_apply]

abbrev Aut [M : World] [Arith M] (u : ★ ℝ) :=
  (★ ℂ) ≃ₐ[tinyField u] ★ ℂ
abbrev Aut.hom [M : World] [Arith M] {u} (a : Aut u) :=
  a.toAlgHom.toRingHom

lemma map_form : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {u} (a : Aut u) {x y d e : Space X.index},
      (∀ j, a.hom (atIdx x j) = atIdx y j) →
      (∀ j, a.hom (atIdx d j) = atIdx e j) →
      (form X x d).map a.hom = form X y e := by
  eventually M =>
  intro X h u a x y d e hy he
  have := ‡indexWorld
  have := ‡finite_index h
  ext r c
  rw [Matrix.map_apply, ‡expand_form X, ‡expand_form X, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, he, ‡mv_map_eval X.index.standard _ hy (‡degree_entryPoly h j r c) ?_]
  intro b
  exact a.commutes ⟨(X.entryPoly j r c).coeff b, tiny_of_algebraic u (‡algebraic_formCoeffs h _ (by
    rw [InternalSystem.formCoeffs,Set.mem_ofPred]
    transfer; exact ⟨j,r,c,b,rfl⟩))⟩

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
