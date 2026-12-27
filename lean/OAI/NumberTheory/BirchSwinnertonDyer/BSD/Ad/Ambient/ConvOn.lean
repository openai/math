module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BAmbient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Convolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.AmbientConv

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-! Thin interface: installing the convolution instance for native worlds. -/

theorem Ambient.hasConv (a : Ambient) : HasConv a.env := by
  exact ambientConv a

attribute [instance] Ambient.hasConv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
