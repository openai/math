module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BaseFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseScalar

/-!
# Ordinary frame with finite coefficients

Simply change coefficients on the integral frame. Compatible with
further reductions, at the level of the entire scalar system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2
open Log

section
variable {A P S R R' : Type*}
variable [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable {r : P} {G : Layout A P S r}
variable [Ring R] [Ring R'] {L : Plot R} {L' : Plot R'} {M : Support A R} {M' : Support A R'}

theorem Scalar.baseChange_congr (W : Scalar G L M)
    {F F' : PlotHom L L'} {h : F.Supported M M'} {h' : F'.Supported M M'}
    (e : F = F') :
    W.baseChange F h = W.baseChange F' h' := by
  cases e
  rfl
end

namespace Realization
variable (R : Realization) [R.World] {m n : ℕ} [NeZero m] [NeZero n]

/-- Finite coefficients frame on ordinary twists. -/
def framem (m : ℕ) [NeZero m] :
    Scalar (WideLayout ℝ Seam R.ref_nn) (R.plotMod m) (R.paletteMod m) :=
  R.frame.baseChange (R.reduceHom m) (R.reduceHom_supported m)

instance instGoodFrameFramem (m : ℕ) [NeZero m] : (R.framem m).GoodFrame :=
  R.frame.goodFrame_baseChange (R.reduceHom m) (R.reduceHom_supported m)

theorem frame_baseChange (m : ℕ) [NeZero m] :
    R.frame.baseChange (R.reduceHom m) (R.reduceHom_supported m) = R.framem m := rfl

theorem framem_baseChange (h : m ∣ n) :
    (R.framem n).baseChange (R.redHom h) (R.redHom_supported h) = R.framem m := by
  unfold framem
  rw [Scalar.baseChange_trans]
  exact R.frame.baseChange_congr (R.reduceHom_trans h)

theorem frame_sent (m : ℕ) [NeZero m] :
    ScalarOps.Sent (R.reduce m) R.frame.toScalarOps (R.framem m).toScalarOps :=
  R.frame.sent_baseChange (R.reduceHom m) (R.reduceHom_supported m)

theorem framem_sent (h : m ∣ n) :
    ScalarOps.Sent (R.red h) (R.framem n).toScalarOps (R.framem m).toScalarOps := by
  rw [← R.framem_baseChange h]
  exact (R.framem n).sent_baseChange (R.redHom h) (R.redHom_supported h)

end Realization
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
