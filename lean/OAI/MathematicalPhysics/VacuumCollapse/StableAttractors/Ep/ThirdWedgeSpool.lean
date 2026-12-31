module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDraft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutRates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Split
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame

/-!
# Spools (slow estimates regime)

Slow classes for ESlow, and auxiliary constraint-wave classes. Wedge shape
(`drum 100`) fixed using the station, but estimates are in aligned variables,
i.e. potentially varying chart. All bounds up to subpower. `w`: size as a
function of time (e.g. for retarded solutions). We keep distinct the tail order
and the ambient regularity required at the axis; see `Split`.

Think of weaving with a spool of thread: choose the spool to set the slow
derivative costs; apply e.g. `S.Small w` to drafts and `S.Force w` to accelerations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER

/-- Choice of slow cap and stripes. -/
structure Spool where
  R : ℋ ℝ
  stripe : ℋ (ℝ → X 2 → ℝ)

variable [Epoch]

/-- Tail order of cusp subtraction remainder. -/
abbrev nTail := Tail.order cfg

/-- Ambient smoothness required of remainder on axis. -/
def kRem := 65 * root / 100

/-- Ambient smoothness required of reduced acceleration on axis. -/
def kAcc := 60 * root / 100

/-- Tail order for auxiliary (constraint wave). -/
def nAux : ℝ := 0.8 * root

/-- Ambient smoothness required on axis for auxiliary solution.
Input source requires `kAux - 2`. -/
def kAux := 55 * root / 100

namespace Spool

/-- Unstriped, unit costs (even in comoving). E.g. for the station. -/
def plain : Spool := ⟨1, fun _ _ ↦ 1⟩

variable (S : Spool)

/-- Slow setup. -/
def slow : ℋ Slow :=
  { toDrum := drum 100
    radi := rimTail
    R := S.R
    stripe := S.stripe }

/-- Acceptable costs. -/
structure Ok : Prop extends Striped K.g S.slow where
  rate : K.g.Dom S.R RSolver

variable (w : ℋ (ℝ → ℝ))

/-- Frame bounds (no validity condition). -/
def Frame (z : ℋ (ℝ → Source.Frame cfg)) : Prop :=
  ∀ t : ℋ ℝ, K.g.Sym ⊤ z t (fun _ ↦ S.R) (w t)

/-- Profile bounds. Include placement relative to lower barrier
and subpower control of support (including inverse angular radius).
Profile independent of time, so must fit *every* size `w t`.
As in `Second.Source.Profile`, using the primitive for vanishing moments. -/
structure Msg (φ : ℋ Source.Profile) : Prop where
  fits : Ev (Tail.FitsLow (drum 100) φ)
  support : Tail.Contained K.g φ
  bound (x : ℋ (X 3)) (t : ℋ ℝ) : K.g.Sym ⊤ φ x (fun _ ↦ S.R) (w t)

/-- Draft bounds, with explicit witness for the regular part of `rem`. -/
structure Tiny (x : ℋ Draft) (B : ℋ TenF) : Prop where
  frame : S.Frame w x.frame
  rem : Splits K.g S.slow kRem nTail w x.rem B
  msg : S.Msg w x.msg

/-- Draft bounds (some witness). -/
def Small (x : ℋ Draft) : Prop :=
  ∃ B : ℋ TenF, S.Tiny w x B

/-- Host class. The tail order is now that of the cusp, not `nTail`. -/
abbrev Host (g : ℋ TenF) : Prop :=
  Split K.g S.slow kRem (Source.m rates) w g

/-- Acceleration class. Tail order like that of `rem` minus one, despite
the cusp and the second-order operator. -/
abbrev Force (g : ℋ TenF) : Prop :=
  Split K.g S.slow kAcc (nTail - 1) w g

/-- Auxiliary class. -/
abbrev Aux (h : ℋ VecF) : Prop :=
  Split K.g S.slow kAux nAux w h

/-- Auxiliary source class. -/
abbrev AuxForce (h : ℋ VecF) : Prop :=
  Split K.g S.slow ↑(kAux - 2 : ℕ) (nAux - 1) w h

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
