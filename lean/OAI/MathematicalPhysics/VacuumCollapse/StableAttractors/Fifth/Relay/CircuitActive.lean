module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriced
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Fit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Contract

-- internal

/-!
# Active relays

After tuning, stock a relay line with pumps. Run a trace from its
input to output (`send`). Or compute linear transfer of a profile:
`transfer`, again between **priced** signals (thus incorporating
any requested reserve `extra`).

The epoch argument is at line **input**, except higher interfaces
like gain tokens may re-index by output epoch.

We also define the mask of the corresponding central operator.
Linearity etc. here are at the level of powers.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

namespace Hop

/-- Plug prescription for one pump. -/
def source [Epoch] [Cur] (h : Hop) (i : Bool) : Witness := /-impl-/
  (Master.supply (h.bankRegion i) (h.pump i) (h.cfg.target i)).witness

/-- Priced output of a master pump. -/
def fuel [Epoch] [Cur] (h : Hop) (i : Bool) : LF → Tape := /-impl-/
  (Master.supply (h.bankRegion i) (h.pump i) (h.cfg.target i)).output

/-- Its leading central profile (positive TT); not to be confused with
`h.cfg.target i`, the ideal target set before tuning. -/
def goal [Epoch] [Cur] (h : Hop) (i : Bool) : X 3 → ℂ := /-impl-/
  (Master.supply (h.bankRegion i) (h.pump i) (h.cfg.target i)).goal

end Hop

@[expose] section

/-- Matrix mapping output label to that at an input slot,
via the transmission and screen. -/
def Config.pullSlot (c : Config) (j : Fin 3) : Mat 3 :=
  (c.P.leaf j).proj.mm ((c.P.out.screen c.τ).mm c.tx.A.inv)

/-- Output to signal slot. -/
def Config.pull (c : Config) : Mat 3 := c.pullSlot 0

/-- Central polarization matrix in output label coordinates
(without reserve). `p` supplies the two central pump profiles.
Row index = output helicity. -/
def Config.weight (c : Config) (p : Bool → X 3 → ℂ)
    (y : X 3) (o i : Hel) : ℂ :=
  c.tx.coeff o * c.P.out.screenCoeff c.τ *
    c.P.coeff (fun j => if j = 0 then i else .pos) o *
    p false ((c.pullSlot 1).mv y) * star (p true ((c.pullSlot 2).mv y))

namespace Hop

variable [Epoch] [Cur]
variable (h : Hop)

/-- Witness for this relay. A line takes the union. -/
def program : Witness :=
  Witness.union (h.bank false) (h.source false) (h.source true)

/-- Feed including the pump signals and one weak signal. -/
def feed (f : LF) (k : ℤ) (u : HTrace) : Ep.Feed :=
  bundle u (fun i => h.fuel i f k)

/-- Through the nonlinear step. -/
def send (f : LF) (k : ℤ) (u : HTrace) : HTrace :=
  h.gate.step f k (h.feed f k u) row.out

/-- Linear transfer at the fundamental. -/
def transfer (f : LF) (k : ℤ) (v : Profile) : Profile :=
  h.gate.pricedRelay f k [] (leaf 0) 1 (h.feed f k 0) v

def weight : X 3 → Hel → Hel → ℂ :=
  h.cfg.weight h.goal

end Hop

namespace Line

variable [Epoch] [Cur]
variable (L : Line)

/-- Stock all the pumps. -/
def program : Witness :=
  Witness.assemble (Finset.range L.count) (fun j => (L.hop j).layout)
    (fun j => (L.hop j).program)

/-- Priced trace at each station from nonlinear steps. -/
def flow (f : LF) (k : ℤ) (u : HTrace) : ℕ → HTrace
  | 0 => u
  | j+1 => (L.hop j).send f (k + L.elapsed j) (flow f k u j)

/-- Full nonlinear transmission between priced signals. -/
def send (f : LF) (k : ℤ) (u : HTrace) : HTrace :=
  L.flow f k u L.count

/-- Linear transmission at each station. -/
def via (f : LF) (k : ℤ) (v : Profile) : ℕ → Profile
  | 0 => v
  | j+1 => (L.hop j).transfer f (k + L.elapsed j) (via f k v j)

/-- Linear transmission at the fundamental (between priced signals). -/
def transfer (f : LF) (k : ℤ) (v : Profile) : Profile :=
  L.via f k v L.count

/-- Label at a station → label at input, in the central calculation. -/
def pulls : ℕ → Mat 3
  | 0 => Mat.one 3
  | j+1 => (pulls j).mm (L.cfg j).pull

def pull : Mat 3 := L.pulls L.count

/-- Central transfer matrices from input to successive stations. -/
def weights : ℕ → X 3 → Hel → Hel → ℂ
  | 0, _, o, i => if o = i then 1 else 0
  | j+1, y, o, i =>
    ∑ k, (L.hop j).weight y o k * weights j ((L.cfg j).pull.mv y) k i

def weight : X 3 → Hel → Hel → ℂ :=
  L.weights L.count

/-- Central TT transfer (without reserve). -/
def pointwise (v : X 3 → Amp) (y : X 3) (o : Hel) : ℂ :=
  ∑ i, L.weight y o i * v (L.pull.mv y) i

end Line

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
