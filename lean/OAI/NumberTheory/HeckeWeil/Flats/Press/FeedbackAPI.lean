module
public import OAI.NumberTheory.HeckeWeil.Flats.FeedbackSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Frame

/-! Feedback instance sought from compressor + task deployment. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

class FeedbackAPI : Prop where
  feedback (k : ℕ) (hk : 1 ≤ k) (fail : ¬ Euc.Flat (k + 1)) : Scale.Large k Scale.Feedback

end OAI.NumberTheory.HeckeWeil.Flats.Press
