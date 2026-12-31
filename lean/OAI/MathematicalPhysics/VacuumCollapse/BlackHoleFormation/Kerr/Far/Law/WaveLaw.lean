module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarShapeJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.LawDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.ThreadJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Local
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv

/-!
# The far system on fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable (d : Drum) (P W A : Type)
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

variable {d P W A} (s : Law P W A)

def splitJ (d : Drum) : Jet d.zone (End A) :=
  d.jang.post s.split fun _ => s.cdSplit.contDiffAt

variable (w : Wave d P W A)

def v : Jet d.zone W := s.shape.q w.u

def deep : Jet d.zone A := (s.splitJ d).ap w.a

def basic : Jet d.zone A := w.a.map s.drop

def slot : Jet d.zone (Slot P A) :=
  d.jang.pair ((d.jx.pair w.p).pair (s.basic w))

def Kj (i : Option Axis) : Jet d.zone (End W) :=
  (s.slot w).post (s.K i) fun _ => (s.cdK i).contDiffAt

def Rj : Jet d.zone (W →L[ℝ] A) :=
  (s.slot w).post s.R fun _ => s.cdR.contDiffAt

def fj : Jet d.zone ((A × P) →L[ℝ] W) :=
  (s.slot w).post s.f fun _ => s.cdf.contDiffAt

def hj : Jet d.zone ((A × P) →L[ℝ] A) :=
  (d.jang.pair (d.jx.pair w.p)).post s.h fun _ => s.cdh.contDiffAt

/-- The equations hold around each far hyperpoint of the prefix. -/
def Follows (t : d.Time) : Prop :=
  ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ≤ t.val) → x z.val ≺ 1 →
    Jet.Around z (s.shape.Lj (s.Kj w) w.u)
      ((s.fj w).ap ((s.basic w).pair w.q)) ∧
    Jet.Around z (Jet.D d.thread w.a)
      ((s.hj w).ap (w.a.pair w.q) + (s.Rj w).ap w.u)

variable (w' : Wave d P W A)

@[simp] theorem v_sub : s.v (w - w') = s.v w - s.v w' :=
  Jet.ext fun z => map_sub (s.shape.Qj d z) (w.u z) (w'.u z)

@[simp] theorem deep_sub : s.deep (w - w') = s.deep w - s.deep w' :=
  Jet.ext fun z => map_sub (s.splitJ d z) (w.a z) (w'.a z)

@[simp] theorem basic_sub : s.basic (w - w') = s.basic w - s.basic w' :=
  Jet.ext fun z => map_sub s.drop (w.a z) (w'.a z)

@[simp] theorem v_zero : s.v (0 : Wave d P W A) = 0 :=
  Jet.ext fun z => map_zero (s.shape.Qj d z)

@[simp] theorem deep_zero : s.deep (0 : Wave d P W A) = 0 :=
  Jet.ext fun z => map_zero (s.splitJ d z)

@[simp] theorem basic_zero : s.basic (0 : Wave d P W A) = 0 :=
  Jet.ext fun _ => map_zero s.drop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law
