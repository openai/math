module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

/-- Objects at every nonnegative real rank. -/
def Scales (C : Sheet) [C.Length] : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ X : C.Ob, X.rk = r

/-- A chosen scale object (for use assuming `Scales C`). -/
def scaleObj (C : Sheet) [C.Length] (r : ℝ) : C.Ob :=
  Classical.epsilon fun X => X.rk = r

theorem Scales.rk_scaleObj {C : Sheet} [C.Length] (h : Scales C) {r} (hr : 0 ≤ r) :
    (scaleObj C r).rk = r :=
  Classical.epsilon_spec (h r hr)

end OAI.NumberTheory.BSD.RADCOM.C05
