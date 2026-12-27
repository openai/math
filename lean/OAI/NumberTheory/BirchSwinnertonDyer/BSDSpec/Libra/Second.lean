module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Arrows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Exp

/-!
# Second jet action for the finite calibration

The action is on all continuous functions with values in
B_dR⁺ modulo t², accessed through functions into B_dR.
No Galois equivariance required. The compatibility on
algebraic numbers uses the supplied Atlas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSDSpec.Libra

open SAC Laurent Samples Ports

variable {P : Plaza} {K : Alphabet P} {R : Board K ℝ} {B L : Grain R}
variable {a : Atlas} {p : Nat.Primes} (M : Fontaine p (a.zeta p))

/-- Membership, modulo t², in p^n times the image of A_inf. -/
def Fine (n : ℕ) (x : M.D) : Prop :=
  ∃ z : M.A, (x - (p : M.D)^n * M.f z) / M.t^2 ∈ M.plus

/-- Plus-valued and continuous modulo t². -/
def Smooth (x : G → M.D) : Prop :=
  (∀ g, x g ∈ M.plus) ∧ ∀ g n, ∀ᶠ h in 𝓝 g, Fine M n (x h - x g)

/-- A continuous action extending that on algebraic numbers.
Multiplication by t identifies L with the kernel of shortening. -/
structure JetAction (s : QMap B L) (α : Qbar → QMap B B) where
  act : (G → M.D) → QTw p B B
  through {x y} : Smooth M x → Smooth M y →
    (∀ g, (x g - y g) / M.t^2 ∈ M.plus) → act x = act y
  one : act 1 = QTw.id p B
  mul {x y} : Smooth M x → Smooth M y → act (x*y) = QTw.comp (act y) (act x)
  add {x y} : Smooth M x → Smooth M y → act (x+y) = act x + act y
  small (n : ℕ) :
    ∃ m, ∀ x, Smooth M x → (∀ g, Fine M m (x g)) → QTw.Close n (act x)
  algebraic (z : Qbar) :
    act (fun g => M.ι (a.prolong p ((g⁻¹) z))) = (α z).fin p
  layer :
    ∃ (i : QTw p L B) (r : QTw p B L) (u : QTw p L B),
      QTw.comp i r = QTw.id p L ∧
      QTw.comp u (s.fin p) = QTw.id p L ∧
      QTw.comp i (s.fin p) = 0 ∧
      QTw.comp r i + QTw.comp (s.fin p) u = QTw.id p B ∧
      act (fun _ => M.t) = QTw.comp (s.fin p) i

end BSDSpec.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
