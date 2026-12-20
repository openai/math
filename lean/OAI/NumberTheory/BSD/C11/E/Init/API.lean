module

public import OAI.NumberTheory.BSD.C11.E.Init.Garden
public import OAI.NumberTheory.BSD.C11.E.Harvest.PreAmp

public section

namespace OAI.NumberTheory.BSD.C11.E.PreAmp
open ShaFiniteness ShaFiniteness.Stage

class GardenAPI : Prop where
  exists_garden {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
      [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
      {R : RawW C} {A : PreAmp R} {σ : ∀ n, (C n).KLin Kalg}
      (h : A.Good σ) (hv : ∀ n, (R.P n).X.vol = 1) :
    ∃ g : R.pad.Garden, g.Good σ

end OAI.NumberTheory.BSD.C11.E.PreAmp
