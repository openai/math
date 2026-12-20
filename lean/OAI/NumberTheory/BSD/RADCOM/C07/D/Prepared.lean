module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Primed
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.Defs

/-!
# Marker and mask conditions for transport
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P]

/-- Conditions on raw masks sufficient for common transport
and rotation adjustment. -/
structure Prepared (v : PhaseV T W P ⊤) (y : Finset ℕ) (K : ℝ)
    (Y : Tests T W.N) : Prop
    extends v.toVMark.Strong y 1 K, v.Masks y, v.Calibration Y y 1 where
  commutes : ∀ ⦃A : HMat ℕ⦄, A.DP y → (v.phase A).Commutes

end OAI.NumberTheory.BSD.RADCOM.PhaseV
