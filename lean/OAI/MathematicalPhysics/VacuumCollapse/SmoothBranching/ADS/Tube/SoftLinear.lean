module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.WardReduction

/-!
# Linear evolution input to the soft solver

We use retarded linear evolution for smooth fields. Here is the
precise input used in soft inversion for tube continuation (ADS). Use the panel equations at z=0, about the reference
solution; see `Ward.Reduction`. As usual, estimates are on the slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

namespace Soft

open Panel

/-- The first pair of rows, for I and U. -/
def First := Tcr × Frm TAlg
cefe_inst First as Tcr × Frm TAlg

/-- The next pair, for b and the auxiliary. -/
def Next := Two LorAlg × Tri HP
cefe_inst Next as Two LorAlg × Tri HP

/-- Error data (last block is the Maxwell row). -/
def Error := First × Next × MaxA
cefe_inst Error as First × Next × MaxA

def getFirst (s : State) : First := (s.V.I, s.V.U)
def getNext (s : State) : Next := (s.V.b, s.aux)
def pot (s : State) : Pot := s.V.a

variable [Setup]

/-- Linear solution operator. -/
abbrev Response := Hy (Par → Fld Res →ₗ[ℝ] Fld State)

/-- Solution properties. -/
structure Responds (R : Response) : Prop where
  family :
    Ev (∀ g : Par → Fld Res,
      Family g → (∀ p, Quiet (g p)) → Family (fun p => R p (g p)))
  solves [Pick] :
    Ev (∀ g : Fld Res, Quiet g →
      Quiet (R param g) ∧
      Fixed 0 refSol g (R param g) ∧
      (past.EqOn g 0 → past.EqOn (R param g) 0))

variable [UIdx] [Load]

def raiseFirst (r : Fld Res) : Fld First :=
  fun x => (H₁.send (Res.E ∘ r) x, H₂.send (Res.F ∘ r) x)

/-- Panel LHS, evaluated on a state. The Maxwell slot needn't be
smooth outside the slab; we use this only in equations on the slab. -/
def lhs (s : Fld State) : Fld Error :=
  fun x => (getFirst (s x), getNext (s x), antiAt (frame x) (edge₁ (pot ∘ s) x))

/-- Panel RHS for source g. -/
def rhs (g : Fld Res) (s : Fld State) : Fld Error :=
  let r := drive 0 refSol g s
  fun x => (raiseFirst r x,
    (H₃.send (Res.G ∘ r) x, grout.send (driveAux 0 refSol g s) x),
    driveA 0 refSol g s x)

/-- Retarded state with error terms e, in zero gauge. Use this
homogeneous-with-errors problem to assess approximate solutions. -/
structure Fault (s : Fld State) (e : Fld Error) : Prop where
  quiet : Quiet s
  gauge : slab.EqOn (edge₀ (H₁.send (pot ∘ s))) 0
  eqn : slab.EqOn (lhs s) (rhs 0 s + e)

end Soft

open Panel Soft

/-- Smooth linear solution lemma. The tame estimate has room for a
fixed cost (here 8 times the derivative-rate exponent). -/
class LinearAPI : Prop where
  solve [Setup] [Ready] : ∃ R, Responds R
  tame [Setup] [Ready] [Pick] {s : HF State} {e : HF Error}
      (hs : Ev (Fault s e)) (he : Ev (Quiet e))
      {p v : ℝ} (hp : q ≤ p) (hb : Spot slab p v e) :
    Spot slab p (v - 8*p) s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
