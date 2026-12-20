module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs

/-!
# Capacity in scaled units
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

variable (W : Coh)

/-- Capacity for `deg / q`, when `q` positive. -/
def capAt (q : ℝ) (A : W.C.Ob) (X : W.G.Cut) (w : ℝ) : ℝ :=
  W.cap A X (q*w) / q

@[simp] theorem capAt_one (A X w) :
    W.capAt 1 A X w = W.cap A X w := by simp [capAt]

theorem mul_capAt {q : ℝ} (hq : q ≠ 0) (A X w) :
    q * W.capAt q A X w = W.cap A X (q*w) :=
  mul_div_cancel₀ _ hq

end OAI.NumberTheory.BSD.RADCOM.Coh
