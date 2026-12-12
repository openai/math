module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Specialization
public import OAI.AlgebraicGeometry.ZilberPink.Availability.SynchronizedClass

/-! Protocol synchronization data. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard Availability Filter

variable [M : World] [Arith M] [SmallKit M] {S : Scale} (P : Protocol S)

abbrev samples : P.Tick → ValuedLattice S.ρ := Tick.board

abbrev centers : P.GridSite → ValuedLattice S.ρ := GridSite.board

structure Link where
  sample : SynchronizedClass P.samples
  center : SynchronizedClass P.centers
  specialize {A} {x : P.Sample A} {y : P.Center A} :
    sample.Sync x → Refocus x y → center.Sync y
  wind : Filter P.GridChoice
  [proper : wind.NeBot]
  broadcast {A} {y : P.Center A} (h : center.Sync y) :
    ∀ᶠ d in wind, ∀ i j, size (y (d,i)) = size (y (d,j))

attribute [instance] Link.proper

@[implicit_reducible] def Link.send {P : Protocol S} (L : P.Link) : SynchronizedLattices S.ρ S.Packet where
  Desk := P.GridChoice
  board := P.centers
  traffic := L.center
  wind := L.wind
  broadcast := L.broadcast

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
