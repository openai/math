module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke

/-!
# Making masked projectors in the symbol ring

A Pantry helper for Cup. Input a static mask χ (worth 1) within
a larger mask where K does not vanish. Build the masked orthogonal
projector off K.

Guards:
* Spatially, within the petite shifts through points where χ
  doesn't vanish, ‖K‖ is no bigger than at that point.
* Temporal rays there directly meet the budget for the normalized
  expression: K has Fare at some size and 1/K² has Fare at
  reciprocal square size, up to a cost.

Then the symbol files at that cost. Lit can be verified separately
using the masked inverse square. Tameness through prefix.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I}

open MovingDomain

namespace Shield

def RayBound (y : 𝓡 → AsymptoticVector3) (C : ℝ) : Prop :=
  ∃ a b, Fare y a ∧ Fare (fun t => (y t ⬝ᵥ y t)⁻¹) b ∧ a^2 * b ≤ C

variable (χ : w.Sym) (K : Vec w.Sym)

def atPt (p : Pt I) := A.vec (w.here p) K

def mu (p : Pt I) : 𝓡 :=
  χ (w.here p) * (atPt K p ⬝ᵥ atPt K p)⁻¹

def value (p : Pt I) : AsymptoticMatrix3 :=
  χ (w.here p) • Stroke.projector (atPt K p)

def project := w.writeM (value χ K)

structure Guards (l : Pantry w) (c : ℝ) : Prop where
  nn : 0 ≤ c
  mask : (l.stock.test 0 0).B χ 0
  fixed : A.start χ = χ
  ready : VPred l.Ready K
  buffer : ∃ ψ : w.Sym,
    (∀ p ∈ w.S, χ (w.here p) ≠ 0 → ψ (w.here p) = 1) ∧
    (∀ p ∈ w.S, ψ (w.here p) = 1 → atPt K p ≠ 0)
  space : ∀ p ∈ w.S, χ (w.here p) ≠ 0 → ∀ x ∈ (Ledger.pet l.ledger) p.1,
    ‖atPt K (p.1, p.2 + x)‖ ≤ ‖atPt K p‖
  time : ∀ p ∈ w.S, χ (w.here p) ≠ 0 → ∀ a ∈ l.ledger.clock.width p.1,
    RayBound (fun t => atPt K (p.1 + t * a, p.2)) (Real.exp c)
  lit : ∀ s ∈ l.stars, Lit s (mu χ K)

structure Result (l : Pantry w) (c : ℝ) : Prop where
  eval : ∀ p ∈ w.S, A.mat (w.here p) (project χ K) = value χ K p
  pref {J : ℕ} {s : Score w J} {i} :
    s.OK → s.stack.pref i χ → VPred (s.stack.pref i) K →
    MPred (s.stack.pref i) (project χ K)
  price : MPred l.tame (project χ K) →
    (l.stock.test 0 0).mat3.B (project χ K) c

end Shield
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
