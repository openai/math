module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterBare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Price bookkeeping

For a linked row k, bare transfer in priced coordinates is
`g.gain k • g.rawBare ...`. For a relay, `g.pricedRelay` also
incorporates all the corrections in pump powers. This is the
truncation at one occurrence of the signal.

See `PriceAPI` for estimates on `g.step` and `g.pricedRelay`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Price
open Ep (K)

namespace Gate

/-- Row keys for an output label. -/
def rowsFor (g : Gate) (a : Addr) : Finset Addr :=
  g.recipe.keys.filter (fun k => (g.recipe.row k).out = a)

variable [Epoch] [Cur]

/-- Sum of bare row outputs to a link, through receipt. -/
def bareSum (g : Gate) (f : LF) (i : ℤ) (u : Ep.Feed) (a : Addr) : HTrace :=
  fun n => ∑ k ∈ g.rowsFor a,
    g.gain k • g.rawBare f i k n ((g.recipe.row k).read n u)

/-- Priced transfer, linear in signal, through receipt. `a` is
the signal slot. `u` carries the other inputs (pumps). -/
def pricedRelay (g : Gate) (f : LF) (i : ℤ) (k a : Addr) (n : ℤ)
    (u : Ep.Feed) (v : Profile) : Profile :=
  let r := g.recipe.row k
  K.val ^ ((g.sends r.out).price - (g.consumes a).price) •
    Ep.relayStep f g i r a n (g.unprice u) v

end Gate

variable [Epoch]

/-- Allowance for losses in a gain token operation. -/
@[price_unfold] def gainBudget : ℝ := Epoch.big 21100000

/-- Largest input loss allowed in the priced step API.
Allow `stepLoss` for per-step Lipschitz or error estimates. -/
@[price_unfold] def stepBudget : ℝ := Epoch.big 21900000

/-- Good step inputs at ordinary cap x, cost c. We need not assume
a lower bound on x here (the Beam step estimates use at worst capping
at .051). For relays we allow requiring this of the pump feed on
**all** inputs: the unused signal slot can simply be set to 0. -/
structure StepData (x c : ℝ) (g : ℋ Gate) (f : ℋ LF) (u : ℋ Ep.Feed) : Prop where
  gate : OnBoard g
  cap : x ≤ 0.051
  size : -stepBudget ≤ c
  lf : Ep.LFGood x 1.004 f
  input {a : ℋ Addr} : Ev (a ∈ g.ins) → Ep.Safe (x - Ep.a) c (u a)

/-- Relay of row k with signal slot a,
not bank, with the row's output going to a link. -/
structure RelayLink (g : ℋ Gate) (k a : ℋ Addr) : Prop where
  key : Ev (k ∈ g.recipe.keys)
  relay : Ev (g.IsRelay (g.recipe.row k) a)
  zone : Ev (g.zone ≠ .bank)
  link : Ev ((g.recipe.row k).out ∈ g.links)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
