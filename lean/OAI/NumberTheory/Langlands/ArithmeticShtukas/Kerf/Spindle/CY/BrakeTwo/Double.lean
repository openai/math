module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Brake

/-!
Both sides of the braking conclusion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle.CY

variable [Brew] [GeneralizedBooleanAlgebra M]
  {d : Spindle K S M} {w : Win} {l : d.Reel w} (z : CY l)

/-- Two-sided estimate (cut can differ). -/
def BrakeTwo (a : d.wr) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in small,
    ∀ (Z : z.C) (_ : z.i.obj Z ≅ (d.widenX h w).h.obj (d.seedX h))
      (r : Win) (k : r ≤ w)
      (f : tip d.U d.R.P w k a ⟶ z.Γ.obj Z)
      (B : d.cy w) (g : _ ⟶ B),
        (d.cy w).tri (z.L.map f ≫ z.β Z) g →
          (∃ b ∈ Set.Icc (0.71 : ℝ) 0.73,
            l.yy ((d.price w).lower b B) ≤ ε * h) ∧
          (∃ b ∈ Set.Icc (0.71 : ℝ) 0.73,
            -(ε * h.val) ≤ l.yy ((d.price w).lower b B))

end Spindle.CY

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
