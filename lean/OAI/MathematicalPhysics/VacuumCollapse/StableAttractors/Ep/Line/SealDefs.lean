module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketPanel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchDefs

/-!
# Test for geometric cancellation

Definitions for the comparison with radiation, EResolver.3.
Conclusion in `Seal`: agreement with injection to a positive gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false

public section
noncomputable section

open Packet ER Fifth
open scoped Matrix.Norms.Elementwise

@[expose] section
variable [Epoch]

def weight [Cur] (γ : ℝ) (i : BID) : ℝ :=
  Real.exp (γ * (birth i).slot)

def tiny [Cur] : ℝ := K.val ^ (-b)

/-- Local data, after dividing by the slot weight. -/
structure SetUp (b : ℋ Birth) (l : ℋ LF) (F : ℋ FVec) : Prop where
  frame : K.Bd nine F
  smooth {t : ℋ ℝ} : Ev (t ∈ seg b) → ∀ x : ℋ (X 4),
    K.Bd (-0.8 * Ep.l) (x - X.cons t Cyl.focus) →
    K.Sym z nine l (chart x)

namespace Face

abbrev Slots := Source.Slots cfg

/-- Signature of pose motion and message rescaling. -/
def motion (s ds : Slots) (a : ℝ) : FVec :=
  .record (s.1.action ds.1) a

section
variable [Cur]

def pos (i : BID) (y : X 3) : X 3 :=
  (birth i).pos (birth i).early y

/-- Displacement in aligned coordinates at the early time, normalized by depth weight.
Still Eulerian components. -/
def coord (i : BID) (u : CLight) (x : X 3) : Ten ℂ :=
  let b := birth i
  b.d b.early ^ (-Source.m rates) • u (chart (X.cons b.early x))

/-- Add back advection at the early time, to allow principal comparison. -/
def deAdvect (i : BID) (s ds : Slots) (du : CLight) (x : X 3) : Ten ℂ :=
  coord i du x + fderiv ℝ (coord i (baseBeam i)) x (s.pose.field ds.pose x)

/-- Source columns on axis. -/
def boxMat (i : BID) (s : Slots) : Matrix IdS (Fin 2) ℝ :=
  panel (g0 (s.pose.event (birth i).early)) s

/-- Source column variation (including movement; also allows rescaling). -/
def dotMat (i : BID) (s ds : Slots) (a : ℝ) (l : LF) : Matrix IdS (Fin 2) ℝ :=
  let t := (birth i).early
  dPanel t g0 s (l (s.pose.event t)).1 ds + a • boxMat i s

end

/-- Leading comparison on the early slice only. -/
structure Marked (i : ℋ BID) (l : ℋ LF) (F : ℋ FVec) (du : ℋ CLight)
    (s ds : ℋ Slots) (a : ℋ ℝ) (msg : ℋ CMsg) : Prop where
  frame : Ev (s.1 = uframe (birth i).early)
  ds_bd : K.Bd nine ds
  scalar : K.Bd nine a
  mem : K.Bd (-10*p) (motion s ds a - F)
  msg_bd {y : ℋ (X 3)} : Ev (y ∈ (birth i).parcel.box) → K.Bd nine (msg y)
  panel : K.Bd nine (boxMat i s)
  panel' : K.Bd (3*nine) (dotMat i s ds a l)
  beam {y : ℋ (X 3)} : Ev (y ∈ (birth i).parcel.box) →
    K.Bd (-50*nine)
      (coord i (baseBeam i) (pos i y) - (cx (boxMat i s)).mulVec (msg y))
  motion_beam {y : ℋ (X 3)} : Ev (y ∈ (birth i).parcel.box) →
    K.Bd (-50*nine)
      (deAdvect i s ds du (pos i y) - (cx (dotMat i s ds a l)).mulVec (msg y))

end Face

/-- Certificate for a proposed flash (slot acceleration) variation.
Variables already divided by slot weight. Beam in Eulerian variables, flash with
comoving argument but still Eulerian components. -/
def Printed (i : ℋ BID) (l : ℋ LF) (F : ℋ FVec) (f : ℋ CLight) : Prop :=
  ∃ du : ℋ CLight,
    OnBoard (birth i) du (5*p) ∧
    Known (birth i) (tiny • l) (baseBeam i + tiny • du) (spark i + tiny • f)
      (-b - 10*p) ∧
    ∃ s ds a msg, Face.Marked i l F du s ds a msg

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line
