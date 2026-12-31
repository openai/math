module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Recognition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLedger

/-!
# Seating the junction catalog

ADS janchor, jfabric. For training, at a particular step, we issue
a catalog meeting detailed fabrication requirements. This will be a
changing pilot: we can keep the seats after some pilot motion. We
can also advance, preserving occupied seats, and bringing in the
next team.

* Basic data (`Seats`) and validity predicate (abstract).
* Some static frequency choices and estimates for these seats:
  the carrier recenters solos, the microscopic shift allows tuning
  calibration at the probes.
* `BrokerTheory`: issuing and basic estimates.

For economic estimates using the actual prescribed-amplitude solver,
see later contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft
open Anchor (Step)

variable [Zoom]

/-- A catalog with its scale and Solo compensation matrix:
for a non-Solo source `i`, `fill i j` gives the amount to deduct
at Solo `j` per unit power at `i`. -/
structure Seats extends Album where
  ratio : ℝ
  fill : toAlbum.Wave → toAlbum.Wave → K

variable [Request] [Design] [Forecast]

class Casting where
  ready [Zoom] (S : Seats) (s : Stage) (G : Rest) (t : Step) : Prop
  chair [Zoom] (S : Seats) (s : Stage) (k : S.Net) : Prop

namespace Seats

abbrev Ready [Casting] := Casting.ready
abbrev Chair [Casting] := Casting.chair

end Seats

/-! ## Frequency choices -/

def Team.single : Team → Bool
  | .soloR | .soloT => true
  | .reserve | .tanner => false

namespace Book

variable (b : Book) (s : Stage) (G : Rest)

/-- Carrier: for solo waves move to the current pilot's root. -/
def carrier (i : b.Wave) : K :=
  if (b.team i).single then -(s.keys G).bias (b.note s i) else 0

/-- Microscopic frequency adjustment, used in the solves to remove
the slow discrepancy in a probe calibration. It is only important
for asserting the calibration exact *before* doing price estimates.
Locks will be calibrated separately with this adjustment switched off. -/
def micro (i : b.Wave) : K :=
  ∫ᶻ p, (b.probe p).vec i * (-s.sound (0,(b.tone p).2) / (b.probe p).len)
    ∂tabZ b.Probe

/-- Wave note used in the solve. -/
def heard (i : b.Wave) : Note :=
  s.frame.slide ((b.carrier s G + b.micro s) i) (b.note s i)

def bias (i : b.Wave) : K := (s.keys G).bias (b.heard s G i)

abbrev swapRate (i : b.Wave) : K := b.swap s G (b.heard s G) i

end Book

/-! ## Broker laws -/

/-- The non-Solo team admitted at this step (arbitrary on `solo`). -/
def Anchor.Step.arrival : Step → Team
  | .tanner => .tanner
  | _ => .reserve

namespace Seats

variable (S : Seats) (s : Stage) (G : Rest) (t : Step)

/-- The frequency response. -/
abbrev response (v : Ribbon) (i : S.Wave) : KC :=
  (s.keys G).P (test s G 0 v) (S.reed s i)

structure Stock : Prop where
  valid : S.toAlbum.Valid s
  reserve (i) : S.team i = .reserve → t ≠ .solo
  tanner (i) : S.team i = .tanner → t = .tanner
  reserveWF : S.ReserveWF s
  tannerWF : S.TannerWF s
  pairs : S.Pairs s S.ratio

  lifts_carrier : Lifts (S.carrier s G)
  lifts_micro : Lifts (S.micro s)
  ann : Pod.Annihilates S.toBook (S.carrier s G)
  price_carrier : Price (s.fy (s.v 110)) (S.carrier s G)
  price_micro : Price (s.fy (s.v 234.7)) (S.micro s)
  micro_zero (i) : S.team i ≠ .tanner → S.micro s i = 0

  mass : S.Mass s (S.swapRate s G)

  fresh (i) : Det.Fresh s (S.heard s G i)
  lifts_bias : Lifts (S.bias s G)
  solo (i) : (S.team i).single →
    S.bias s G i = 0 ∧ (s.keys G).d (S.heard s G i) = 0
  tune (i) : ¬(S.team i).single →
    Price (s.reward (S.side i) - s.ny (s.v 230.47))
      (S.bias s G i + S.swapRate s G i * S.power (S.bond i))
  price_bias (i) :
    Price (s.reward (S.side i) - s.pole .tanPort - s.ny (s.v 230.47))
      (S.bias s G i)

  lifts_fill : Lifts (Function.uncurry S.fill)
  support (i j) : S.fill i j ≠ 0 →
    ¬(S.team i).single ∧ (S.team j).single ∧ S.side j = S.side i
  price_fill : Price (-s.ny (s.v 230.29)) S.fill

  lifts_response (v) : Det.Eligible s 0 v → Lifts (S.response s G v)
  cancel (v i) : Det.Eligible s 0 v → Price 0 v → ¬(S.team i).single →
    Price (s.fy (s.v 230.07)) (S.response s G v i -
      ∫ᶻ j, S.fill i j • S.response s G v j ∂tabZ S.Wave)

  wheel (team : Team) : Ray.Wheel s S.toBook team
  quarters : t = .tanner → S.Quarters

abbrev Update (a : Album) :=
  (S.Wave.Ty ⊕ a.Wave.Ty) → (S.Wave.Ty ⊕ a.Wave.Ty) → K

/-- Extend the seats. -/
def extend (a : Album) (u : S.Update a) : Seats :=
  ⟨S.toAlbum.append a, S.ratio, u⟩

/-- The matrix is extended too. -/
def Agrees (a : Album) (u : S.Update a) : Prop :=
  ∀ i j, u (.inl i) (.inl j) = S.fill i j

end Seats

class BrokerTheory [Casting] : Prop where
  seed [Zoom] {s : Stage} {G} : s.Valid → Calm s G → ∃ S : Seats, S.Ready s G .solo

  advance [Zoom] {s : Stage} {G t} {S : Seats} :
    S.Ready s G t → s.Valid → Calm s G → ∀ {t'}, t.Next t' →
    ∃ (a : Album) (u : S.Update a),
      a.Valid s ∧ a.Only t'.arrival ∧ S.Agrees a u ∧ (S.extend a u).Ready s G t'

  move [Zoom] {s : Stage} {G t} {S : Seats} :
    S.Ready s G t → s.Valid → Calm s G → ∀ {G' δ}, Calm s G' →
    t.floor s.toParams - s.fy 1 ≤ δ → G.Close G' δ →
    S.Ready s G' t ∧ Price (δ - s.fy 10) (S.carrier s G' - S.carrier s G)

  stock [Zoom] {s : Stage} {G t} {S : Seats} :
    S.Ready s G t → s.Valid → Calm s G → S.Stock s G t

  net [Zoom] {s : Stage} {G} {S : Seats} :
    S.Ready s G .tanner → s.Valid → Calm s G → ∃ k : S.Net, S.Chair s k ∧ k.Valid s

namespace Seats.Ready
export BrokerTheory (advance move stock net)
end Seats.Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
