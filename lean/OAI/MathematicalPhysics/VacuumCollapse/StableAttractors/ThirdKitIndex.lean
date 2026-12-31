module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat

/-!
# Indices of nominal knots and casts

Index types; later Lens and Cast give semantics in final placement
(and `Ok` conditions). The same indices are used while choosing it.
Paths on the board itself are indexed as in Fifth.Board.

Here "epoch" is copy index, with epoch shifts acting on time by multiples
of station period Δ (`mark`); not the parameter hierarchy's `Epoch`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Ep

variable [Epoch] [Cur]

/-- Gate event. -/
def gatePt (a : Addr) (j : ℤ) : X 4 :=
  X.cons (gateTime + mark j) (X.tail (seat a).x)

/-- Unit launch data for a port. -/
def gateZ (p : Port) : Ray.Phase 3 :=
  Ray.dir ((seat p.gate).center (optic.label p))

/-- Unit probe launch data for a detecting gate. -/
def probeZ (a : Addr) : Ray.Phase 3 :=
  Ray.dir ((seat a).center Kit.ghost)

end Ep

namespace Kit

/-- A single bend, indexed by track (output port with wire),
leg number (starting at zero) and sending epoch. -/
@[ext] structure Lens where
  track : Port
  index : ℕ
  epoch : ℤ
deriving DecidableEq, Inhabited

/-- A gate or bend event. -/
inductive Knot where
  | gate : Addr → ℤ → Knot
  | bend : Lens → Knot
deriving DecidableEq, Inhabited

def Lens.shift (l : Lens) (j : ℤ) : Lens :=
  { l with epoch := l.epoch + j }

def Knot.shift (a : Knot) (j : ℤ) : Knot :=
  match a with
  | .gate b i => .gate b (i + j)
  | .bend l => .bend (l.shift j)

/-- A free ray based at a knot:
* `stem`: through gate, on one of its ports;
* `probe`: through detector gate;
* `fan`: at bend; continuous sweep from incoming to outgoing (parameter in `[0,1]`);
* `rule`: ruling line through bend.
-/
inductive Cast where
  | stem : Port → ℤ → Cast
  | probe : Addr → ℤ → Cast
  | fan : Lens → ℝ → Cast
  | rule : Lens → Cast
deriving Inhabited

namespace Cast

def knot : Cast → Knot
  | .stem p i => .gate p.gate i
  | .probe a i => .gate a i
  | .fan l _ | .rule l => .bend l

def shift (c : Cast) (j : ℤ) : Cast :=
  match c with
  | .stem p i => .stem p (i + j)
  | .probe a i => .probe a (i + j)
  | .fan l θ => .fan (l.shift j) θ
  | .rule l => .rule (l.shift j)

def Stem (c : Cast) : Prop := ∃ p i, c = stem p i
def Rule (c : Cast) : Prop := ∃ l, c = rule l

end Cast
end Kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
