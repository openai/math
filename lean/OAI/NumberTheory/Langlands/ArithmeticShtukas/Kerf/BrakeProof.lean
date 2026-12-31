module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Brake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Lamps
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Sea
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Narrow

/-!
# The brake release
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications PIT Cache Emission

open scoped Water

theorem brakeLaw [WaterLaw] [AltitudeKit] [MintLaw] [LuminaLaw] [Forge.DialLaw]
    [GammaWidthLaw] (pool : Pooling) : BrakeLaw := by
  intro _ _ _ _ _ _ _ d l p a wash _ z valid
  refine Spindle.brake p z valid ?_ a wash
  intro h w e
  obtain ⟨_,rig⟩ := d.rig p e
  exact Spindle.run p rig (d.lights pool p e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
