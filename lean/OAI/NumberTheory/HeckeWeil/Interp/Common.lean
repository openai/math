module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.HeckeWeil.Band
public import OAI.NumberTheory.HeckeWeil.E1.PrimeOne

/-!
# Linear packet units

Here and throughout interpolation, use degree-one *unramified* places (`PrimeOne`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil

variable (K : Type*) [Field K] [NumberField K]

/-- Absolute degree of `K` as a real number. -/
def absDeg : ℝ := Module.finrank ℚ K

/-- Weight of a degree-one place -/
def ponWt (_ : PrimeOne K) : ℝ := 1 / absDeg K

theorem one_le_absDeg : 1 ≤ absDeg K := by
  unfold absDeg; exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

theorem absDeg_pos : 0 < absDeg K := zero_lt_one.trans_le (one_le_absDeg K)
theorem ponWt_pos (v) : 0 < ponWt K v := one_div_pos.mpr (absDeg_pos K)

namespace Interp

/-- Distinguished split prime -/
structure System where
  ref : PrimeOne K
  ref_ge : 5 ≤ ref.p
  split (v : OAI.NumberTheory.Transcendence.Arith.FinPlace K) :
    v.resPrime = ref.1.resPrime → v.deg = 1

/-- Target total rank for entropy geometry on tile of width `D`. -/
def ambient (D : ℝ) := absDeg K * D

variable {K} (S : System K)

/-- Period length -/
def System.L := Real.log S.ref.p

theorem System.one_lt_L : 1 < S.L :=
  Real.lt_log_iff_exp_lt S.ref.p_pos |>.mpr <|
    Real.exp_one_lt_d9.trans_le (by linarith [S.ref_ge])

theorem System.L_pos : 0 < S.L := zero_lt_one.trans S.one_lt_L

end Interp

end OAI.NumberTheory.HeckeWeil
