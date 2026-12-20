module

public import OAI.NumberTheory.RankCircuits.Arithmetic

import OAI.NumberTheory.EllipticRank.Production
import OAI.NumberTheory.EllipticRank.Desk.Premium
import OAI.NumberTheory.EllipticRank.Down.Finish
import OAI.NumberTheory.EllipticRank.Oscillator.Completion
import OAI.NumberTheory.RankCircuits.Tunnel.Stand
import OAI.NumberTheory.RankCircuits.Place.Complete

namespace OAI.NumberTheory.EllipticRank
open OAI.NumberTheory.RankCircuits

public theorem arithmetic : Arithmetic := by
  have := placeAPI
  obtain ⟨hp,setup⟩ := production Desk.luxury
  apply Down.finish hp setup

  -- Activation
  intro _ _
  have := Tunnel.stood
  exact Down.activate

end OAI.NumberTheory.EllipticRank
