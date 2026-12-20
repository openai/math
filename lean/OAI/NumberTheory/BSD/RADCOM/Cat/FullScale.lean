module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-! A supply of objects for normalization at arbitrary real ranks. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

class FullScale (C : Sheet) [C.Length] : Prop where
  has_scale (r : ℝ) : 0 ≤ r → ∃ X : C.Ob, X.rk = r

variable (C : Sheet) [C.Length]

/-- Arbitrary object of prescribed rank (if available). -/
def scaler (r : ℝ) : C.Ob := Classical.epsilon fun X => X.rk = r

variable [C.FullScale]

lemma exists_rk_eq {r : ℝ} (h : 0 ≤ r) : ∃ X : C.Ob, X.rk = r :=
  FullScale.has_scale _ h

lemma rk_scaler {r : ℝ} (h : 0 ≤ r) : (C.scaler r).rk = r :=
  Classical.epsilon_spec (C.exists_rk_eq h)

/-- Transfer full scale (e.g., along a length preserving functor). -/
lemma fullScale_of_rk {D : Sheet} [D.Length]
    (h : ∀ X : C.Ob, ∃ Y : D.Ob, Y.rk = X.rk) : D.FullScale where
  has_scale _ hr := by
    obtain ⟨X,e⟩ := C.exists_rk_eq hr
    exact e ▸ h X

end OAI.NumberTheory.BSD.RADCOM.Sheet
