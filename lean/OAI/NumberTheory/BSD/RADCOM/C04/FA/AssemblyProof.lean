module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Assembly
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Theory

/-!
# Final assembly wiring
-/

namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

public theorem assembly [Pacer] [Ripen] [Stitch] [RestrictionTheory] [Harvest] :
    Assembly where
  assemble _ {ι} E T valid P hp D₀ h := by
    obtain ⟨U, free, pace⟩ := Pacer.pace P
    choose W inst ready step using fun b : Plan => h b.t
    obtain ⟨V, coords, hv, stitch⟩ := Stitch.stitch U D₀ W ready
    have := hv.formComplete
    have := hv.torComplete
    have := hv.scaled
    refine ⟨V, coords, hv, inferInstance, fun i => ?_⟩
    choose B incoming receives using fun b : Plan => step b i
    choose D ripe using fun b => Ripen.ripe (B b) (incoming b)
    obtain ⟨r⟩ := stitch B receives
    exact Harvest.harvest (⟨T i, valid i, hp i _, U, pace, B, D, ripe, r⟩ :
      Orchard V P (E i))

end OAI.NumberTheory.BSD.RADCOM.C04.FA
