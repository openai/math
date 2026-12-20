module
public import OAI.NumberTheory.BSD.C05.Var.Border.Append

/-!
# Stability specification
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Plot

open Filter HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage Term
open scoped Topology

variable {M : MarkAlg} {C : Stage} [C.Tensor]
    {κ : Bool → Type} [∀ b, Fintype (κ b)]

structure Lot.Spectator {P : Plot κ} (s : P.Lot) (W : Ground M C)
    (b : Bool) (q : κ b → ℝ) (p : s.ax b → ℝ) (h : ℝ) where
  t : P.Lot
  le : s ≤ t
  wall : DWall t.ax
  center {X : Bundle W} {U : X.Cut} (hu : PP s.scope U)
      {a : ℝ} (ha : 0 < 1 + a) :
    let r := a / (1 + a)
    t.center (U.pull (shiftWidth (a • wall.cost))) =
      (1+a) * s.mass U (s.B.A + DWidth.single b (r • Herm.outer p))
  profile {X : Bundle W} {U : X.Cut} (hu : PP s.scope U)
      {a : ℝ} (ha : 0 < 1 + a) (T : ℝ) :
    let r := a / (1 + a)
    t.profile (U.pull (shiftWidth (a • wall.cost))) b q T =
      (1+a) * curve (s.mass U) (s.B.A + DWidth.single b (r • Herm.outer p)) b
        (s.cross b q + (r*h) • p) (s.tail b q T + r*h^2)
  intercept {X : Bundle W} {U : X.Cut} (hu : PP s.scope U)
      {a : ℝ} (ha : 0 < 1 + a) (T : ℝ) :
    let r := a / (1 + a)
    t.intercept (U.pull (shiftWidth (a • wall.cost))) b q T =
      (1+a) * chi (s.mass U) (s.B.A + DWidth.single b (r • Herm.outer p)) b
        (s.cross b q + (r*h) • p) (s.tail b q T + r*h^2)

/-- Regularity of PP masses. -/
structure MassLaws (W : Ground M C) (P : Plot κ) : Prop where
  mono_mass {s : P.Lot} {X : Bundle W} {U : X.Cut} (hu : PP s.scope U) :
    Monotone (s.mass U)
  cont_mass {s : P.Lot} {X : Bundle W} {U : X.Cut} (hu : PP s.scope U) :
    Continuous (s.mass U)
  diff_mass {s : P.Lot} {X : Bundle W} {U : X.Cut} (hu : PP s.scope U) (A) :
    DifferentiableWithinAt ℝ (s.mass U) (Set.Iic A) A

/-- Stability and spectator assertions. -/
structure Stability (W : Ground M C) (P : Plot κ) : Prop extends MassLaws W P where
  center {s t : P.Lot} (le : s ≤ t) {X : Bundle W} {U : X.Cut} (hu : PP s.scope U) :
    t.center U = s.center U
  profile {s t : P.Lot} (le : s ≤ t) {X : Bundle W} {U : X.Cut} (hu : PP s.scope U) (b q T) :
    t.profile U b q T = s.profile U b q T
  intercept {s t : P.Lot} (le : s ≤ t) {X : Bundle W} {U : X.Cut} (hu : PP s.scope U) (b q T) :
    t.intercept U b q T = s.intercept U b q T
  spectator_exists (s : P.Lot) {b : Bool} {q : κ b → ℝ} (hq : q ≠ 0)
      (p : s.ax b → ℝ) (h : ℝ) :
    Nonempty (s.Spectator W b q p h)

variable {W : Ground M C} {P : Plot κ} {s : P.Lot}
variable {X : Bundle W} {U : X.Cut}

/-- Affine errors vanish for any supported cut. -/
theorem MassLaws.tendsto_profile (m : MassLaws W P) (hu : PP s.scope U) (b q T) :
    Tendsto (fun r => s.profile U b q (T+r) - r * s.center U)
      atTop (𝓝 (s.intercept U b q T)) :=
  s.tendsto_profile U b q T (m.diff_mass hu _)

end OAI.NumberTheory.BSD.C05.Plot
