module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.LogDerivative
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.ExternalCurve
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalEstimates
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Cov

/-!
# Infinitesimal action
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open FormalFlags

abbrev vnorm [M : World] {i : Ix} (v : iVec ℤ i.E) : ★ ℝ := ☆‖v‖

abbrev raise [M : World] {i : Ix} (v : iVec ℤ i.E) :=
  asVec ℂ i.E ✧(Int.cast ∘ v)

lemma infinitesimal : ∀ᵂ M, ∀ (X : InternalSystem) [Finite X.rank.E]
    {e : ★TensorExpr} [Finite (X.track e).E], Standard ☆(stock e) →
    ∀ {u} (D : Derivation (tinyField u) (★ ℂ) (★ ℂ))
      {v : iVec ℤ (X.track e).E}, Poly u (vnorm v) →
    ∀ (g : iGL ℂ X.rank.E) {z w : Space (X.track e)},
      ☆(z = (e.eval g).val *ᵥ column v) →
      (∀ j, D (atIdx z j) = atIdx w j) →
      ☆(∃ A, w = lieAction e A *ᵥ z) := by
  eventually M =>
  intro X _ e _ he u D v poly g z w ze hx
  obtain ⟨A,h⟩ := ‡derivative_log (D.restrictScalars ℚ) g
  let m := asMat ℂ (X.track e).E (X.track e).E ✧(e.eval g).val
  have d : m.map (D.restrictScalars ℚ) = asMat ℂ _ _ ✧(lieAction e A * (e.eval g).val) := by
    ext i j
    simp only [m, Matrix.map_apply, asMat, of_apply, id_toIx, Equiv.refl_apply]
    apply h he
    transfer; exact ⟨i,j,rfl,rfl⟩

  have c : D.restrictScalars ℚ ∘ raise v = 0 :=
    funext fun j => D.map_algebraMap ⟨_, ‡tiny_vec poly j⟩
  have l : asVec ℂ _ z = m *ᵥ raise v := by
    unfold m raise
    lin_transfer [ze]
    exact id
  have k : D.restrictScalars ℚ ∘ asVec ℂ _ z = asVec ℂ (X.track e).E w := funext hx
  rw [l, deriv_mulVec, c, mulVec_zero, zero_add, d] at k
  unfold raise at k
  lin_transfer [ze,k]
  rintro rfl rfl
  erw [← mulVec_mulVec]
  exact ⟨_,rfl⟩

theorem moves (l : Bridges) : ∀ᵂ M, ∀ (X : InternalSystem) [Finite X.rank.E]
    {e : ★TensorExpr} [Finite (X.track e).E], Standard ☆(stock e) →
    ∀ {i}, StdArity i → ∀ {u}, Huge u →
      ∀ {x : Space i} {θ}, Captures (.tiny u) θ x →
      ∀ {v : iVec ℤ (X.track e).E}, Poly u (vnorm v) →
      ∀ {s : Selector (X.track e) i},
        ☆(∃ g, x ∘ s = (e.eval g).val *ᵥ column v) →
        ☆(∀ d ∈ θ.tan x, ∃ A, d ∘ s = lieAction e A *ᵥ (x ∘ s)) := by
  eventually M =>
  intro X _ e _ he i hi u hu x θ cap v poly s h
  obtain ⟨g,k⟩ : ∃ g : iGL ℂ X.rank.E, ☆(x ∘ s = (e.eval g).val *ᵥ column v) := by
    transfer [h]; exact h
  have a (d : Space i) (hd : ☆(d ∈ θ.tan x)) :
      ☆(∃ A, d ∘ s = lieAction e A *ᵥ (x ∘ s)) := by
    obtain ⟨D,dx⟩ := (‡(l.tangent) hi hu cap d).mp hd
    have t := ‡infinitesimal X he D poly g (by transfer [k]; exact k) (‡via_read s dx)
    transfer [t]; exact t
  transfer [a]; exact a

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
