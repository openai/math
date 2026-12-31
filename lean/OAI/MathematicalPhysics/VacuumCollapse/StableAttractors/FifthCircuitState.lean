module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Data of a circuit run

`Run` is the state of all wires, with possible unmatched sockets
(i.e. two different values on the two sides of such a cut).
`Witness` is used to specify state on the oscillator cuts; the programs
chosen in later chapters produce such witnesses.

See `Circuit.Execution` for specs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth
open scoped Price

/-- All epochs at a socket. -/
abbrev Tape := ℤ → HTrace

/-- A run of the circuit. All traces in this record are **priced**, i.e.
magnified by K raised to `Socket.price`.
At the receiving cut for each socket distinguish `give` (what
arrives by the wire) and `take` (what the receiving gate uses). -/
structure Run where
  lf : LF
  take : Socket → Tape
  give : Socket → Tape

/-- Used to prescribe the cuts of master banks and DAC oscillators. -/
abbrev Witness := LF → Socket → Tape

/-- Input traces to one step (priced). -/
def Run.input (r : Run) (g : Gate) (i : ℤ) (a : Addr) : HTrace :=
  r.take (g.consumes a) i

/-- Output traces of one step, at receipt (priced). -/
def Run.output (r : Run) (g : Gate) (i : ℤ) (a : Addr) : HTrace :=
  r.give (g.sends a) (i + g.shift a)

section
open Ep (K)
variable [Cur] {V : Type*} [SMul ℝ V]

/-- Convert a priced signal to physical units. -/
def Socket.raw (s : Socket) (x : V) : V := K.val ^ (-s.price) • x

/-- Convert to priced units. -/
def Socket.priced (s : Socket) (x : V) : V := K.val ^ s.price • x

end

def Gate.unprice [Cur] (g : Gate) (x : Addr → HTrace) (a : Addr) : HTrace :=
  (g.consumes a).raw (x a)

def Run.unprice [Cur] (r : Run) (g : Gate) (i : ℤ) : Addr → HTrace :=
  g.unprice (r.input g i)

/-- Merge witnesses at a disjoint union; `l` the sublayout for the first. -/
def Witness.union (l : Layout) (w v : Witness) : Witness :=
  fun f s => if s ∈ l.gives then w f s else v f s

/-- Take this prescription on `l`, zero elsewhere. -/
def Witness.only (l : Layout) (w : Witness) : Witness :=
  Witness.union l w 0

/-- Merge a family of disjoint witnesses. -/
def Witness.assemble {ι : Type*} (t : Finset ι) (l : ι → Layout)
    (w : ι → Witness) : Witness :=
  ∑ i ∈ t, Witness.only (l i) (w i)

/-- `v` carries the prescription of `w` for oscillator sockets of `l`
(literal agreement). -/
def Stores (v : ℋ Witness) (l : ℋ Layout) (w : ℋ Witness) : Prop :=
  Ev (∀ f s, s ∈ l.gives → s.Osc → v f s = w f s)

variable [Epoch]

/-- Loss allowance on socket inputs to the open circuit. -/
@[price_unfold] def cutBudget := Epoch.big 20000000

/-- Loss allowance at internals of a run. -/
@[price_unfold] def runBudget := Epoch.big 21000000

/-- Larger allowance, e.g. for Lipschitz losses per-step. -/
@[price_unfold] def stepLoss := Epoch.big 22000000

end Fifth
end

/-! Tape versions of the trace predicates of `Fifth.Profile`. Sup-type
estimates (or pointwise plots) on the profiles at all frequencies and
epochs. -/

section
namespace Scale
open scoped Est
open Fifth

variable (K : Scale)

@[estimate f] def TPays (c : ℝ) (f : ℋ Tape) : Prop :=
  ∀ i : ℋ ℤ, K.TrPays c (f i)

def TSimilar (f g : ℋ Tape) : Prop :=
  ∀ i : ℋ ℤ, K.TrSimilar (f i) (g i)

@[estimate f] def TPlots (m : PlotKind) (f : ℋ (ℝ → Tape)) : Prop :=
  ∀ i : ℋ ℤ, K.TrPlots m (fun t => f t i)

/-- Agreement through the given epoch. -/
def TThrough (n : ℋ ℤ) (f g : ℋ Tape) : Prop :=
  ∀ i : ℋ ℤ, Ev (i ≤ n) → K.TrSimilar (f i) (g i)

/-- Cost bound through the given epoch. -/
def TPaysThrough (n : ℋ ℤ) (c : ℝ) (f : ℋ Tape) : Prop :=
  ∀ i : ℋ ℤ, Ev (i ≤ n) → K.TrPays c (f i)

end Scale
end

namespace Ep.RefTime

open Fifth

/-- Agreement of trace tapes, at shifted epoch. -/
def TSync [Epoch] (τ : RefTime) (f g : ℋ Tape) : Prop :=
  ∀ i : ℋ ℤ, τ.has (mark i) → K.TrSimilar (f i) (g (i + τ.epochs))

end Ep.RefTime

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
