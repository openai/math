module
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Via
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Lift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Ton
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeSplit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ReleaseUncorks
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk.PrawnLaw

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk

open LatticeModifications PIT Cache Galley

public theorem bake : Law := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    apply engine h
    constructor
    · exact Tape.release_uncorks h.solo
    · intro _ _ _ _ _ _ d e p q
      filter_upwards [h.solo, p, q] with i so pi qi
      exact Freight.cube_fire_iso d so e pi qi
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a c v
    constructor
    · intro _ _ q _ _ p t s
      rw [a.slipS, c.slipS]
      exact ((((v.billS q p t).docks false q.baseS).wl v.Y.stamp).wr (v.Y.reel s)).seq
        (v.rudderSFly q p t s).hom
    · intro _ _ q _ _ p t s
      rw [a.slipT, c.slipT]
      exact ((((v.billT q s).docks true (q.baseT p)).wl v.X.stamp).wr (v.X.reel t)).seq
        (v.rudderTFly q p t s).hom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk
