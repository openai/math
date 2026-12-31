module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw

/-!
# Parameter dependence of the compact response

The response has been postulated as a choice rather than by uniqueness. For
that choice we also need control as parameters and sources change. The first
parameter h is only used to impose caps, not by the response itself. We
state uniform control even for Taylor tests: if inputs are made from short
polynomial arcs with small coefficients (in the width-dependent norms),
the outputs admit polynomial approximations of like degree.

See also `RawTheory`, which does not mention these additional tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

variable [Respond]

/-- Mixed Lipschitz estimate: we can vary the spin too. Asking smallness of the
difference instead of the new input simplifies use with a changing h (as the
response does not depend on h). -/
def Mixed (α ε C h : ℝ) : Prop :=
  ∀ {a Λ S H}, Allowed α ε h a Λ S H →
    ∀ {d : ℝ}, d ≤ ε → ∀ {a' Λ' S' H'}, SourceM S' → SourceV H' →
      |a - a'| ≤ d → |Λ - Λ'| ≤ d → Y α h d (S - S') → Y1 α h d (H - H') →
      X α h (C*d) (cr h a Λ S H - cr h a' Λ' S' H')

/-- Taylor polynomial evaluation through degree n. -/
def crPoly {E : Type} [AddCommMonoid E] [SMul ℝ E] (n : ℕ) (p : ℕ → E)
    (t : ℝ) : E :=
  ∑ i ∈ Finset.range (n+1), t^i • p i

/-- Belt output Taylor estimate, including tolerance to input errors (as in `Mixed`).
Only values, not spatial derivatives, are tested here. -/
def TaylorBelt (n : ℕ) (α ε C h : ℝ) : Prop :=
  ∀ (a Λ : ℕ → ℝ) (S : ℕ → FieldM) (H : ℕ → FieldV),
    (∀ i ≤ n, Allowed α ε h (a i) (Λ i) (S i) (H i)) →
    ∃ g : ℕ → FieldM, (∀ i ≤ n, ∀ x ∈ belt, ‖g i x‖ ≤ C) ∧
    ∀ {t d : ℝ}, |t| ≤ 1 → d ≤ ε →
    ∀ {a' Λ' S' H'}, SourceM S' → SourceV H' →
      |a' - crPoly n a t| ≤ d → |Λ' - crPoly n Λ t| ≤ d →
      Y α h d (S' - crPoly n S t) → Y1 α h d (H' - crPoly n H t) →
    ∀ x ∈ belt, ‖cr h a' Λ' S' H' x - crPoly n g t x‖ ≤ C * (|t|^(n+1) + d)

/-- Uniform estimates for testing parameter dependence. -/
class MoreTheory : Prop where
  same (h h' : ℝ) : cr h = cr h'
  mixed {α : ℝ} : 0 < α → α ≤ 0.01 →
    ∃ ε > 0, ∃ C > 0, ∀ h ∈ Set.Ioc 0 1, Mixed α ε C h
  taylor (n : ℕ) {α : ℝ} : 0 < α → α ≤ 0.01 →
    ∃ ε > 0, ∃ C > 0, ∀ h ∈ Set.Ioc 0 1, TaylorBelt n α ε C h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
