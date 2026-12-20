module
public import OAI.NumberTheory.BSD.C05.Var.Border.Stability
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Direction

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Plot

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage Term
open scoped Matrix

variable {M : MarkAlg} {C : Stage} [C.Tensor] {κ : Bool → Type} [∀ b, Fintype (κ b)]

/-- Appended point and curve values of an old term. -/
structure Profiles (W : Ground M C) (P : Plot κ) : Prop extends Stability W P where
  ap_point {s : P.Lot} {X : Bundle W} {U : X.Cut} (hu : PP s.scope U)
      {ι : Bool → Type} [∀ b, Finite (ι b)]
      (Z : DCols κ ι) (x : Vtx ι) (hx : x.face.val.Point) :
    s.μ * len (U (s.ap Z x)) = x.face.val.b * s.center U
  ap_curve_dir {s : P.Lot} {X : Bundle W} {U : X.Cut} (hu : PP s.scope U)
      {ι : Bool → Type} [∀ b, Finite (ι b)] {b : Bool} [Fintype (ι b)] {u}
      (Z : DCols κ ι) (x : Vtx ι) (hx : x.face.val.Direction b u) :
    s.μ * len (U (s.ap Z x)) =
      x.face.val.b * s.profile U b (Z b *ᵥ u) ((x.width b).quad u)

theorem Lot.intercept_bot {W : Ground M C} {X : Bundle W}
    {P : Plot κ} (s : P.Lot) (b q t) :
    s.intercept (⊥ : X.Cut) b q t = 0 := by
  simp [Lot.intercept, chi, Lot.mass_bot]

end OAI.NumberTheory.BSD.C05.Plot
