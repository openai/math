module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Match

/-!
# Residual tensors

The finite-rank bilinear residual used between numerical bounds and
spectator cancellation. Also, the audit-induced numerical condition.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation

variable {β : ℝ}

/-- A finite collection of bilinear functions on letter probes,
with a global weight. -/
structure Residual (σ : Type) where
  ι : Type
  [finite : Fintype ι]
  tensor : ι → QCol σ →ₗ[ℝ] QCol σ →ₗ[ℝ] ℝ
  coeff : ℝ

attribute [instance] Residual.finite

namespace Residual

variable {σ I : Type} [Finite σ] [Fintype I] (r : Residual σ)

/-- Residual payment: square *after* summing over letters. -/
def cost (x y : QCol (I × σ)) : ℝ :=
  r.coeff * ∑ a, (∑ i : I, r.tensor a (QMat.slot σ i * x) (QMat.slot σ i * y)) ^ 2

def Covers (e : QEuler σ) (f : QEuler (I × σ)) : Prop :=
  ∀ x y : QCol (I × σ), e.word I x.cov y.cov - r.cost x y ≤ f x.cov y.cov

end Residual

structure PairData.Control (P : PairData β) : Prop where
  small {I : Type} [Finite I] [Nonempty I] (x y : QCol (I × Bool)) :
    P.diff I x.cov y.cov ≤ P.err * ‖x‖^2 * ‖y‖^2
  stable {I : Type} [Finite I] [Nonempty I] (i : I)
      (x y z : QCol (I × Bool)) :
    QMat.slot Bool i * y = 0 →
    (∀ j, j ≠ i → QMat.slot Bool j * z = 0) →
    ∃ C : ℝ, ∀ t : ℝ, P.diff I (x + t • z).cov y.cov ≤ C

end OAI.NumberTheory.BSD.RADCOM.Variation
