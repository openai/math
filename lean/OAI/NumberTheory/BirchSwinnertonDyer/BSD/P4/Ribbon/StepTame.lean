module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FeeTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.BandCosts

/-! Strict tameness for restriction and reset. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable {I : Type} {C : Context} {u : I → ℝ} {X Y : I → Ribbon} {v : I → Place ℚ}

theorem restrict_tame (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (h : ∀ i, Restrict (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) :=
  hx.restrict_given hy hx.frame_tame hy.frame_tame h

theorem reset_tame (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (h : ∀ i, Reset (X i) (Y i) (v i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) :=
  hx.reset_given hy hx.frame_tame hy.frame_tame h

theorem reset_fee_tame (hx : Ctrl C u X) (hy : Ctrl C u Y)
    (h : ∀ i, Reset (X i) (Y i) (v i)) :
    Wide.Fee.Tame Place.sizeR u (fun i => (X i).resetShift (Y i) (v i)) :=
  .shift (hx.resetCost hy h).2.smallPole

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
