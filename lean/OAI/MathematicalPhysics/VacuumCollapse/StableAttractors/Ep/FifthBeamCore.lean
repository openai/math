module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamPic

-- internal

/-!
# Cell solver and steps

Definitions on the installed layout and geometry.
Operate on **raw** profiles (not price-normalized).

* `Cell.raw`: high solution and low source for incoming traces over
  given LF background.
* `Cell.solve`: actual + comparison computation, with LF correction.
  Comparison channel is the raw solution for the comparison traces.
* `Cell.run`: use inputs to interaction, process also through a leg.
  Here the comparison traces are obtained by zeroing the weak inputs.
* `launch`, `step`: on an ordinary gate, outputs at launch and receipt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open Fifth

namespace Cell

/-- Read traces at the beginning of a cell. -/
def take [Epoch] [Cur] : Cell → Entry → Feed := /-impl-/
  fun c z a => (c.inCut (c.port a)).grab z

/-- Read traces at the end of a cell. -/
def give [Epoch] [Cur] : Cell → Entry → Feed := /-impl-/
  fun c z a => (c.outCut (c.port a)).grab z

/-- Raw solution over LF. `Feed` read only on `inputs`. -/
def raw [Epoch] [Cur] : Cell → LF → Feed → Entry := /-impl-/
  fun c f v => (c.last f v v).cmp

/-- Cell solution for given LF and two sets of incoming traces
(actual, comparison). Both `Feed`s read only on `inputs`. -/
def solve [Epoch] [Cur] : Cell → LF → Feed → Feed → Page := /-impl-/
  fun c f u v => c.page (c.last f u v)

variable [Epoch] [Cur]

theorem solve_cmp (c : Cell) (f : LF) (u v : Feed) :
    c.solve f u v .cmp = c.raw f v := /-impl-/
  c.last_cmp f u v

end Cell

@[expose] section

variable [Epoch] [Cur]

namespace Cell

/-- At the root interaction an input is strong if its socket is strong.
(Print interactions have only weak inputs.) -/
def strong (c : Cell) (a : Addr) : Bool :=
  match c.vertex with
  | .gate g => ((layout.get g).consumes a).strong
  | .print _ => false

def pumps (c : Cell) (u : Feed) : Feed :=
  fun a => if c.strong a then u a else 0

/-- Solution at the root interaction. -/
def start (c : Cell) (f : LF) (u : Feed) : Page :=
  c.root.solve f u (c.pumps u)

/-- Actual input traces for `run` here, given root inputs. -/
def useAct (c : Cell) (f : LF) (u : Feed) : Feed :=
  if c.leg = none then u else c.root.give (c.start f u .act)

/-- Comparison input traces for `run` here, given root inputs. -/
def useCmp (c : Cell) (f : LF) (u : Feed) : Feed :=
  if c.leg = none then c.pumps u else c.root.give (c.start f u .cmp)

/-- The cell computation from inputs at the root interaction. -/
def run (c : Cell) (f : LF) (u : Feed) : Page :=
  c.solve f (c.useAct f u) (c.useCmp f u)

/-- Output traces of `run`. -/
def out (c : Cell) (f : LF) (u : Feed) : Feed :=
  c.give (c.run f u .act)

end Cell

/-- All local computations given cut data. -/
def pages (f : LF) (u : CutData) (c : Cell) : Page :=
  c.run f (u c.vertex c.ep)

/-- Interaction traces after the gate, including newly launched slots. -/
def launch (f : LF) (g : Gate) (ep : ℤ) (u : Feed) : Feed :=
  (Cell.gate g ep).out f u

/-- Through the leg at an output slot; receipt trace. -/
def step (f : LF) (g : Gate) (ep : ℤ) (u : Feed) : Feed :=
  fun a => (Cell.flight (g.port a) ep).out f u a

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
