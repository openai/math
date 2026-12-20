module
public import OAI.NumberTheory.BSD.C11.G.Trial
public import OAI.NumberTheory.BSD.C11.G.Stall
public import OAI.NumberTheory.BSD.C11.Mural.Defs
public import OAI.NumberTheory.BSD.C11.GradeColumn.Grades

/-!
# Starting data for the finite-stage argument
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints ShaFiniteness Stage Obj Plane

variable {β : Set.Ioc (0 : ℝ) 1} {C : Stage} [C.Full]
variable {I : Type} [PartialOrder I] [Fintype I] {W V : C.Obj}

/-- Graded counterpart, no shift. -/
def Grades (D : PlaneDegree β W.Cut) (E : PlaneDegree β V.Cut) (m : Mural I W V) : Prop :=
  ∀ S, 0 ≤ S → (D.pp S).Grades (E.pp S) m 0

/-- Starting data for modification on a Platform. The master degree, marks and
crossings are graded by m. In particular before grading there are presentations
of H in the master W. -/
structure Start (flip : Bool) (p : Platform β V) (m : Mural I W V) where
  base : PlaneDegree β W.Cut
  mid : PlaneDegree β p.H.Cut
  old : PlaneDegree β (W ×ₒ p.H).Cut
  pair : Pairing base mid old
  mid_ei : mid.EI p.middle
  old_ei : old.EI p.both
  pre : mid.pp (A flip) = p.pre
  attains : Attains p.pre
  zero : mid.dm ⊤ = 0
  grade : Grades base p.D m
  fin : (p.D.pp (A flip)).Finite
  P : Present W p.H
  mark : ∀ i j, m.linear (P.mark i j) = p.mark i j
  cross : ∀ i j, m.Tracks m id (P.cross i j) (p.cross i j)
  reg : ∀ i j, old.reg (P.graph i j)
  good : ∀ i j, 0 ≤ old.dm (P.graph i j)

/-- Interface to the modification argument at a single stage. -/
class TrialStep : Prop where
  ready {β : Set.Ioc (0 : ℝ) 1} {C : Stage} [C.Full]
    {I : Type} [PartialOrder I] [Fintype I] {W V : C.Obj} {m : Mural I W V}
    {p : Platform β V} {flip : Bool}
    (s : Start flip p m) : p.Ready flip

end OAI.NumberTheory.BSD.C11.G
