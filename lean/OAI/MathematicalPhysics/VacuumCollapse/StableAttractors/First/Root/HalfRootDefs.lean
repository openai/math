module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef

/-!
# Reduced symbol specifications ([V] C2, D1)

Pointwise algebra (and smooth dependence) for a temporal metric `g`.
Frequency convention uses `exp (+i ξ·x)`.
These are raw covariant metric components and contravariant density
source components. On antisymmetric tensors the operator was extended
elliptically (`Tay.lsym`).

Specs below obtained in `Root`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root

set_option autoImplicit false

open Tay

def q (g : Mat 4) (ξ : X 4) : ℝ := g.inv.bil ξ ξ

/-- DeWitt pairing. -/
def dw (g u v : Mat 4) : ℝ := g.pair u v - g.trace u * g.trace v / 2

/-- Nonzero null frequency. -/
structure Char (g : Mat 4) (ξ : X 4) : Prop where
  temp : Temporal g
  ne : ξ ≠ 0
  null : Root.q g ξ = 0

/-- Spec of polarization frame: Parseval, 'two' and kernel are requested
only on characteristics; we request smoothness on the larger region of nonzero
spatial frequency. -/
structure PolarSpec (p : Mat 4 → X 4 → Polar → Mat 4) : Prop where
  smooth {g ξ} : Temporal g → ξ.tail ≠ 0 → CAt ⊤ (Function.uncurry p) (g, ξ)
  homo (g ξ) {t : ℝ} : t ≠ 0 → p g (t • ξ) = p g ξ
  kernel {g ξ} : Char g ξ → ∀ i, lsym g ξ (p g ξ i) = 0
  parseval {g ξ u} :
    Char g ξ → lsym g ξ u = 0 → ∑ i, dw g (p g ξ i) u • p g ξ i = u
  two {g ξ} : Char g ξ → ∑ i, dw g (p g ξ i) (p g ξ i) = 2

/-- Kernel representatives, Parseval normalized. -/
def pol := Classical.epsilon PolarSpec

/-- Spec of inverse numerator: composes with the principal symbol to multiplication by `q`. -/
structure ResSpec (r : Mat 4 → X 4 → Mat 4 → Mat 4) : Prop where
  smooth {g ξ} (u) : Temporal g → ξ ≠ 0 →
    CAt ⊤ (fun t : Mat 4 × X 4 × Mat 4 => r t.1 t.2.1 t.2.2) (g, ξ, u)
  homo (g ξ) {t : ℝ} : t ≠ 0 → r g (t • ξ) = r g ξ
  add (g ξ u v) : r g ξ (u + v) = r g ξ u + r g ξ v
  smul (g ξ) (t : ℝ) (u) : r g ξ (t • u) = t • r g ξ u
  left {g ξ} : Temporal g → ξ ≠ 0 → ∀ u, r g ξ (lsym g ξ u) = Root.q g ξ • u
  right {g ξ} : Temporal g → ξ ≠ 0 → ∀ u, lsym g ξ (r g ξ u) = Root.q g ξ • u

/-- Inverse numerator (`q` times inverse off characteristics). -/
def res := Classical.epsilon ResSpec

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
