module

public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.HeightModel

import OAI.NumberTheory.Langlands.AG.VHeight.ModelPolar
import OAI.NumberTheory.Langlands.AG.VHeight.ModelExist
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure

/-! Closure of height models and ideals. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

theorem hasHeightModelAPI : HeightModelAPI k := by
  exact {
    lift hf hx _ _ _ hz hn hd a hr := hf.modelLift hx hz hn hd a hr
    verdant := VHeight.Polarized.isVerdant
    model hv hx hn _ := hv.modelExists hx hn
  }

attribute [scoped instance] hasHeightModelAPI

theorem hasHeightIdealAPI : HeightIdealAPI k := by
  exact ⟨VHeight.ideal_verdant, VHeight.ideal_represented⟩

attribute [scoped instance] hasHeightIdealAPI

end OAI.NumberTheory.Langlands.AG.Concrete
