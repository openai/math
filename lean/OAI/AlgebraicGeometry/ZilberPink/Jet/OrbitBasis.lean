module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.ReturnData
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.Shift

/-!
# Orbit request seam
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

section
variable [M : World] [Arith M] [BandRules M]

variable {X : InternalSystem} {H : Hall'} {f : Pass' H X} {k δ : ★ ℝ}

abbrev Lower (G : GSpace X) (e : ★ TensorExpr) (p : Z X e) (d : ℕ) :=
  (d : ★ ℕ) ≤ ☆(MumfordTate.orbitDim G e (Int.cast ∘ p))

end

/-- Goal seam: design a small request satisfying the laboratory hit requirements
for every anchor fulfilling the request. -/
def OrbitColumns (M : World) [Arith M] [BandRules M] : Prop :=
  ∀ {X : InternalSystem} {H : Hall'} {f : Pass' H X} {k δ : ★ ℝ},
    ☆(X.X.Good) → Huge k → 0 < st δ →
    ∀ {G : GSpace X}, Compensates k G f →
    ∀ {e : ★ TensorExpr} [Finite (IxOf X e)], FinStock e →
    ∀ {p : Z X e}, Poly k ☆‖p‖ →
    ∀ {d}, Lower G e p d →
    ∃ (I Q : Ix) (_ : Finite I.E) (_ : Finite Q.E)
      (o : Ask H I) (pin : Q.E → I.E)
      (m : ★ ℤ) (reach : ★ ℝ) (A : Matrix (IxOf X e) Q.E (★ ℤ_[2])),
      d ≤ Fintype.card Q.E ∧ Allows k δ o ∧ 0 < level (sLog k) m ∧ Limited reach ∧
        ∀ i a, Routes o i a → ∀ J D T : Band,
          J.Split D T → reach < J.right (sLog k) - D.right (sLog k) →
          OrderBound.Hit k m J D ((rider f a e).val * A) (column p) pin i

end OAI.AlgebraicGeometry.ZilberPink.Jet
