module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Admissibility
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ThermalConstruction
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Basic

/-!
The display desks, before specializing a protocol to actual grids.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Grid Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds

variable [M : World] [Arith M] (S : Scale)

abbrev Scale.ρ := sLog S.k

@[implicit_reducible]
def GridParameters := ★(ThermalData ⬡(S.k))

abbrev GridParameters.engine {S} (s : GridParameters S) : ★ Engine :=
  ☆(s.engine)

abbrev GridParameters.arena {S} (s : GridParameters S) : ★ Arena :=
  ☆((⬡(s.engine)).arena)

variable [ExactWireKit M]

structure Protocol where
  t : Temp
  good : t.Good
  bench (s : GridParameters S) : RegisterModel S.ρ s.arena t
  bad : GridParameters S → Set ℝ
  countable (s) : (bad s).Countable

namespace Protocol

variable {S} (P : Protocol S)

structure GridChoice where
  pick : ∀ i, S.PacketPick i
  thermalData : S.Packet → GridParameters S
  β : ★ ℝ
  window : β ∈ Set.Icc S.b₀ S.b₁
  generic : ∀ i, st β ∉ P.bad (thermalData i)

/-- Reading point (laurentComplex and packet). -/
abbrev GridSite := P.GridChoice × S.Packet

variable {P}

abbrev GridSite.d (q : P.GridSite) := q.1
abbrev GridSite.i (q : P.GridSite) := q.2

abbrev GridSite.pick (q : P.GridSite) := q.d.pick q.i

abbrev GridSite.p (q : P.GridSite) : S.Pick := ⟨q.i, q.pick⟩

abbrev GridSite.thermalData (q : P.GridSite) := q.d.thermalData q.i

abbrev GridSite.bench (q : P.GridSite) := P.bench q.thermalData

abbrev GridSite.board (q : P.GridSite) := q.bench.toValuedLattice
abbrev GridSite.β (q : P.GridSite) := q.d.β

variable (P)

structure Tick where
  seat : P.GridSite
  phase : S.Phase seat.β

variable {P}

abbrev Tick.board (q : P.Tick) := q.seat.board

abbrev Tick.visitor (q : P.Tick) : S.Visitor :=
  ⟨q.seat.p, q.seat.β, q.seat.d.window, q.phase⟩

variable (P)

/-- Sample and center families. -/
abbrev Sample (A : Wire) := ∀ q : P.Tick, q.board.Obj A
abbrev Center (A : Wire) := ∀ q : P.GridSite, q.board.Obj A

end Protocol
end OAI.AlgebraicGeometry.ZilberPink.Transport
