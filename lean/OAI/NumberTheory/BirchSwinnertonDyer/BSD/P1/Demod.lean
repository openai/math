module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr
public import Mathlib.Analysis.Complex.Exponential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier

/-!
# Demodulating weight

Shared between character tests (P1) and echo length decoding (P2).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common
open scoped ComplexConjugate

variable {G : Type} [Group G]

/-- Weight for demodulating coordinate `(r,v)`. -/
def demod (r : Irr G) (v t : ℝ) (g : G) : ℂ :=
  Complex.exp (-Complex.I*v*t) * r.char g

variable [Finite G] (r : Irr G) (v t : ℝ) (g : G)

lemma norm_demod : ‖demod r v t g‖ ≤ r.d := by
  simpa [demod, Complex.norm_exp] using r.norm_char_le g

lemma demod_one : demod 1 0 t g = 1 := by simp [demod]

lemma demod_star : demod (star r) (-v) t g = conj (demod r v t g) := by
  simp [demod, ← Complex.exp_conj]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
