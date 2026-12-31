module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Back
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Balance
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Adapt
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Bookcase
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Step
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Drip
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Lux
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Projector
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Units
import OAI.NumberTheory.Langlands.AR.Maps

/-!
Closure targets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

theorem sceneAPI : SceneAPI := by
  let := Studio.balance
  let := Studio.inkAPI
  let := Studio.bookAPI
  let := Studio.regularAPI
  exact {
    rate_lit_up := fun hu _ _ h _ hp _ hd => Studio.lift_rate hu h hp hd
    rate_test_up := fun hu _ _ h _ hp _ hd _ hq _ _ ht => Studio.lift_test hu h hp hd hq ht
    lit_shift_pin := fun hu _ _ _ hp hq => Studio.shift_pin hu hp hq
    continuous_pile_site := Studio.cont_pile_site
  }

theorem screenAPI : ScreenAPI := by
  let := sceneAPI
  let := Studio.pUnits
  exact Studio.project fun M _ _ f => (M.flat 0).d_ker f

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
