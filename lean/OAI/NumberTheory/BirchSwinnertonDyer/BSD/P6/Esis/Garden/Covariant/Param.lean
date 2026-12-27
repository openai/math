module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Covariant

/-!
# Algebraizing the modular parametrization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Topology Topology
open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

open Edge Polar

variable {D : ℕ} [Tall D]

theorem Covariant.algebraize {E : QP ℚ} (hp : E.Proj)
    {r} {f : Label D → ℂ → E.space.pt r} (h : Covariant E.space r f) :
    ∃ g : vine D 0 ⟶ E, ∀ M (z : ℂ), 0 < z.im →
      g.hom.app r (rootPt r M z) = f M z := by
  unfold rootPt ch vine; rw [seed_eq]; exact Y.Wave.param hp h

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
