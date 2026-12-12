module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridLine
public import OAI.AlgebraicGeometry.ZilberPink.Transport.SingleTransport

/-! Transport Seed condition: live samples, length within
the high half's mass. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard OAI.NumberTheory.Transcendence Groups PeriodBounds

variable [M : World] [Arith M]

abbrev high (R : ★ Region) := ☆(R.high 0)

abbrev budget (ρ : ★ ℝ) (n : Ix) (R : ★ Region) :=
  (stereo n (high R)).mass ρ

abbrev chimeAt {t : Temp} {a : ★ Arena} (W : Line t a) (R : ★ Region)
    {n : Ix} (x : Scale.Sm n) : (stereo n R).Register a :=
  ☆(x.rawSong W R)

variable [ExactWireKit M] {S : Scale} {P : Protocol S} (W : P.Lineup)

abbrev chime (R : ★ Region) {n : Ix} (x : S.PhaseSection n) (q : P.Tick) :=
  chimeAt (W q.seat.thermalData) R (x q.visitor)

variable [Tangent.Current]

structure Seed (R : ★ Region) {n : Ix} (x : S.PhaseSection n)
    (y : P.Sample (stereo n R)) : Prop where
  fin : Finite n.E
  power : S.Powered x
  rep (q : P.Tick) : q.seat.bench.Rep (chime W R x q) (y q)
  cheap (q : P.Tick) : size (y q) ≤ budget S.ρ n R

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
