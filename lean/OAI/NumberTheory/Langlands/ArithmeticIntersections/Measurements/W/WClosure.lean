module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ActivateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Landmarks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RectangleSave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.ObserveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.NormCp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.Scalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Finish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Observe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.HelpersProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Save
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Cycles
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PricingProof

/-!
# Chapter W: proofs

Proofs here are unconditional or work relative to any vertical system
satisfying the indicated laws (Y–X). See `WP.Results` for a combined
chain through P.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.W

open ArithmeticGeometry.Langlands

attribute [local instance] digitLaws boxBranchAPI

theorem profile : ProfileAPI := by
  have := Reading.branchBase
  have := Reading.branchLaws (@Cp.exists_depth_rat)
  exact profileAPI

attribute [local instance] profile Reel.cycles

theorem packetMeas : DigitPacket.MeasLaw := by
  exact { ae_joint h k H := Reel.Special.meas_joint ⟨_,h⟩ ⟨_,k⟩ H }

variable [VerticalSystem]

theorem copying : CopyingTheorem := by
  exact copying_of_profile

variable [VerticalSystem.Law]

theorem tests : TestAPI := by
  exact testAPI

theorem observe : VerticalSystem.ObserveAPI := by
  have := Literal.helpers
  exact Page.observeAPI

theorem save : SaveAPI := by
  have : TestAPI := tests
  exact Copy.saveAPI

attribute [local instance] save packetMeas

theorem packet : PacketAPI := by
  exact { price_packet c _ a _ _ h k H := Reel.Special.price ⟨_,h⟩ ⟨_,k⟩ H c a }

theorem digitPrice : DigitPriceTheorem := by
  exact Reel.digitPrice

theorem rectangle : RectangleSave := by
  exact Copy.rectangleSave

theorem pricing : Activation ∧ Pricing ∧ RunPricing := by
  have : RectangleSave := rectangle
  exact prices

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.W
