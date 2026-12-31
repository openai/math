module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Annual markers and chart regularity

`Colors` and `Flags` are clean accessors on stations (as opposed to
`Ribbons`: actual cuts). The face at a clean socket might have just finite
regularity (`SharpFace`); the actual one should have been processed to be
smooth (`SoftFace`) while staying extremely close to that of any nearby
ticket in use (`NearFace`).

See Hb, Ci, Cr and Ve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Stab Hb Code Ultra Param
open scoped ContDiff

/-- Write coordinates at a mark. Here `V` is the red optical coordinate,
`T=U₁+V*B` the complementary coordinate, with signed phase jet `a*V*T`. -/
structure RedFuse where
  V : SmoothBranching.V 4 → ℝ
  Y : SmoothBranching.V 4 → SmoothBranching.V 2
  T : SmoothBranching.V 4 → ℝ
  B : SmoothBranching.V 4 → ℝ
  a : ℝ
  deriving Inhabited

/-- Clean mark data (echo-indexed where appropriate), in absolute chamber
coordinates. Frame is the gate tetrad, scale for the periodic metric. -/
class Colors [Bench] where
  face : Hy (Station → Socket → ℤ → Face)
  mark : Hy (Station → Gate → ℤ → V 4)
  red : Hy (Station → Gate → ℤ → RedFuse)
  frame : Hy (Station → Gate → Mat 4 4)
  scale : Hy (Station → Gate → ℝ)

class Flags [Bench] where
  screen : Hy (Station → Cord → Fin 2 → V 4)
  flag : Hy (Station → Cord → PolFlag)

open scoped FastInstances FastInstances.Normed

/-- Spacetime transform around a mark, with translation removed. -/
def Face.shift (f : Face) (z : V 4) := f.loc z - f.center

/-- Regular socket chart on the two patches, through chosen order. -/
structure Face.Chart (f : Hy Face) (r : Hy ℝ) (k : Hy ℕ) : Prop where
  center : ‖sp f.center‖ ≲[Budget.level YY] 1
  phase_center : f.phase f.center ≺[Budget.level YY] 1
  side_center : Ev (f.side (sp f.center) = 0)
  shift_zero : ‖f.shift 0‖ ≺[Budget.level YY] 1
  left (x : Hy (V 4)) : Ev (‖x - f.center‖ ≤ r) → Ev (f.loc (f.chart x) = x)
  right (z : Hy (V 4)) : Ev (‖z‖ ≤ r) → Ev (f.chart (f.loc z) = z)
  phase (x : Hy (V 4)) : Ev (‖x - f.center‖ ≤ r) → JetAt (Budget.level YY) k 1 f.phase x
  side (x : Hy (V 3)) :
    Ev (‖x - sp f.center‖ ≤ r) → JetAt (Budget.level YY) k 1 f.side x
  shift (z : Hy (V 4)) : Ev (‖z‖ ≤ r) → JetAt (Budget.level YY) k 1 f.shift z

def SharpFace (f : Hy Face) : Prop :=
  ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ Face.Chart f r J

structure Face.Soft [Scale] (f : Hy Face) (r : Hy ℝ) : Prop where
  phase (x : Hy (V 4)) : Ev (‖x - f.center‖ ≤ r) →
    Ev (ContDiffAt ℝ ∞ f.phase x) ∧ Typed (b0 / 10) 0 f.phase x
  side (x : Hy (V 3)) : Ev (‖x - sp f.center‖ ≤ r) →
    Ev (ContDiffAt ℝ ∞ f.side x) ∧ Typed (b0 / 10) 0 f.side x
  shift (z : Hy (V 4)) : Ev (‖z‖ ≤ r) →
    Ev (ContDiffAt ℝ ∞ f.shift z) ∧ Typed (b0 / 10) 0 f.shift z

structure SoftFace [Scale] (f : Hy Face) : Prop where
  sharp : SharpFace f
  soft : ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ Face.Soft f r

structure Face.Gap [Scale] (f g : Hy Face) (r a : Hy ℝ) : Prop where
  center : ‖f.center - g.center‖ ≲[sub] hh ^ a
  phase (x : Hy (V 4)) : Ev (‖x - f.center‖ ≤ r) →
    JetAt sub (giant 1600) (hh ^ a) (f.phase - g.phase) x
  side (x : Hy (V 3)) : Ev (‖x - sp f.center‖ ≤ r) →
    JetAt sub (giant 1600) (hh ^ a) (f.side - g.side) x
  loc (z : Hy (V 4)) : Ev (‖z‖ ≤ r) →
    JetAt sub (giant 1600) (hh ^ a) (f.loc - g.loc) z

def NearFace [Scale] (f g : Hy Face) (a : Hy ℝ) : Prop :=
  ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ Face.Gap f g r a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
