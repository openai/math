module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Defs

/-!
# Normalizations for ordinary tapes

See Paper 1, § Ordinary labels (`realization:ordinary`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Topology

/-- Ordinary ultraproduct data: free ultrafilter + subexponential multiplicity. The
manuscript's `n` is `n.factorial` here. -/
structure OrdFrame where
  U : UFrame ℕ
  free : U.f ≤ atTop
  M : ℕ → ℕ+
  small : Tendsto (fun n => Real.log (M n) / n.factorial) U.f (𝓝 0)

namespace OrdFrame

variable (o : OrdFrame)

instance : o.U.CI := ⟨id, tendsto_id'.mpr o.free⟩

/-- Denominator for rates. -/
def R (n : ℕ) : ℝ := n.factorial * o.M n

lemma R_pos (n) : 0 < o.R n :=
  mul_pos (by exact_mod_cast n.factorial_pos) (by exact_mod_cast (o.M n).pos)

lemma factorial_le (n) : (n.factorial : ℝ) ≤ o.R n :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast (o.M n).pos)

lemma tends : Tendsto (fun n : ℕ => (n.factorial : ℝ)) o.U.f atTop :=
  tendsto_natCast_atTop_atTop.comp <|
    tendsto_atTop_mono Nat.self_le_factorial (tendsto_id'.mpr o.free)

lemma tends_R : Tendsto o.R o.U.f atTop :=
  tendsto_atTop_mono o.factorial_le o.tends

/-- Multiplicity one. -/
def single (U : UFrame ℕ) (h : U.f ≤ atTop) : OrdFrame where
  U := U
  free := h
  M _ := 1
  small := by
    simp

instance : Nonempty OrdFrame := ⟨single _ UFrame.omega_le_atTop⟩

end OrdFrame
end OAI.NumberTheory.Langlands.ArithmeticIntersections
