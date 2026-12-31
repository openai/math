module

public import OAI.ArithmeticGeometry.Langlands.Script.Offset

/-!
# Seats: homogeneous evaluation at marked reads, with frames
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Code Filter

abbrev Param (d : Type) := d → P

variable [Division] [TorsionData]

/-- A framed reader of width forms. Products are respected up to fixed units
depending on widths; only homogeneous-polynomial identities will be used.
The action on arbitrary functions (extending homogeneous evaluation
from the relevant linear spaces) is immaterial. -/
structure Seat (d : Type) [Fintype d] (R : Type) [CommRing R] [Algebra K0 R] where
  read (W : Width d) : (Param d → K0) →ₗ[K0] R
  one : read 0 1 = 1
  mul (W U : Width d) (hW : W.Nonneg) (hU : U.Nonneg) :
    ∃ e : Rˣ, ∀ f ∈ gamma W, ∀ g ∈ gamma U,
      read (W+U) (f*g) = ↑e * (read W f * read U g)
  coprime (v : d → P) :
    IsCoprime
      (read ((2:ℕ) • Width.sq v) (fun x => thetaFn (v ⬝ᵥ x) ^ 2))
      (read ((2:ℕ) • Width.sq v) (fun x => thetaX (v ⬝ᵥ x)))

variable {d : Type} [Fintype d]

/-- Unisolvent parameter. -/
def Uni (l : Ultrafilter (Param d)) : Prop :=
  ∀ (W : Width d), W.Nonneg → ∀ f ∈ gamma W, f =ᶠ[(l : Filter _)] 0 → f = 0

end OAI.ArithmeticGeometry.Langlands.Script.Generic
