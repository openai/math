module

public import OAI.MathematicalPhysics.NewtonianGravity.One.LinkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Turn

/-!
# Processing stage

Arrival/departure guarantee by a programmed processor, including stops.
See also the portable discrete match specification (`DiscreteTheorem` in `Device.lean`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter

namespace Problem

namespace Query

variable {P : Problem} (q : P.Query)

/-- Point at the next processor's input. In case of a past stop request
there, this is translated from the arrival. -/
def input (x : Tile P.D) : Tile P.D :=
  let y := P.link.arrive q x
  if q.next.past then q.next.shiftPast y else y

def output (x : Tile P.D) := q.next.exec (q.input x)

/-- Future-stop threshold. Compared with departure score; on a guarded
core, the program can use the slightly drifted dither upon arrival.
(For a meeting on the past side in valid runs this threshold is just zero.) -/
def decision := q.x.q q.next.i.toNat

end Query

/-- A program giving the following behavior on arrivals from core links,
provided the digital stage succeeds and we have a ghost dither guard there.

* When requesting a future miss, land on a translated link.
* Otherwise land on a through link.
-/
def Programmed (P : Problem) : Prop :=
  ∃ prog : P.Outer → ℕ, ∀ᶠ q in P.queries, q.x.prog = prog q.o →
    ∀ x ∈ P.link.core q, q.input x ∈ q.next.success →
      q.next.listens (P.link.arrive q x).1.gr.zeta →
      (x.score < q.decision → q.next.unshift (q.output x) ∈ P.link.track q.next) ∧
      (q.decision ≤ x.score → q.output x ∈ P.link.track q.next)

end Problem

end OAI.MathematicalPhysics.NewtonianGravity.One
