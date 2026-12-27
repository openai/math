module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Scales and parameters

These definitions fix some fairly arbitrary growth rates in the Dimension argument.
For example, Q grows faster than any polynomial in h. Assigning the
rail pins in Q-bit bundles costs (TP/Q) poly(h), so the fraction of
the rail budget TP spent describing the assignment tends to zero.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Flat.Dim

public section

/-- Going to infinity, sufficiently divisible (in fact along factorials). -/
def large : Filter ℕ := map Nat.factorial atTop

instance : large.NeBot := by unfold large; infer_instance

lemma large_le_atTop : large ≤ atTop :=
  show Tendsto Nat.factorial atTop atTop from tendsto_atTop_atTop.2 fun k ↦
    ⟨k, fun n h ↦ le_trans h (Nat.self_le_factorial n)⟩

lemma large_dvd {d : ℕ} (hd : 0 < d) : ∀ᶠ n in large, d ∣ n :=
  eventually_map.mpr <| (eventually_ge_atTop d).mono fun _ h ↦ Nat.dvd_factorial hd h

-- Seal since we don't want kernel definitional reduction of floor inside sizes.
private noncomputable opaque sealedLog :
    {f : ℕ → ℤ → ℚ → ℚ → ℚ → ℕ //
     ∀ n a b c d, f n a b c d = ⌊(a:ℚ) * (2:ℚ)^n + b*n^4 + c*n^2 + d*n⌋₊} :=
  ⟨fun n a b c d ↦ ⌊(a:ℚ) * (2:ℚ)^n + b*n^4 + c*n^2 + d*n⌋₊, fun _ _ _ _ _ ↦ rfl⟩

/-- Base-2 log scale: `⌊a*2^n+b*n^4+c*n^2+d*n⌋₊`. For fixed coefficients and n
large along `large`, input to floor is integral, with sign by lex order. -/
noncomputable def logS (n : ℕ) (a : ℤ) (b c d : ℚ) :=
  sealedLog.val n a b c d

lemma logS_def (n : ℕ) (a : ℤ) (b c d : ℚ) :
    logS n a b c d = ⌊(a:ℚ) * (2:ℚ)^n + b*n^4 + c*n^2 + d*n⌋₊ := sealedLog.property ..

end

@[expose] public section

noncomputable section

/-- Scale `2^logS`. -/
def powS (n : ℕ) (a : ℤ) (b c d : ℚ) : ℕ := 2 ^ logS n a b c d

/-- Like (2^n)^d (for d nonnegative). -/
def hpow (n : ℕ) (d : ℚ) := powS n 0 0 0 d

/-- Dimension k, smallness a, blanket/socket size fraction 2^(-s),
precision rate c, scale parameter n tending to infinity (filter `large`).
Order of declaration indicates intended order of fixing the parameters. -/
structure Params where
  k : ℕ
  a : ℚ
  s : ℕ
  c : ℕ
  n : ℕ

namespace Params

variable (p : Params)

/-- Basic address scale (bit length). -/
def h : ℕ := 2^p.n
/-- Slot capacity; can address N slots with h bits. -/
def N : ℕ := 2^p.h

/-- Worker count. -/
def T : ℕ := 2^(p.n^4)
/-- Rail capacity per worker per axis. -/
def P := powS p.n 1 0 0 (1 - p.a)
/-- Full rail count. (May expose slightly fewer than this.) -/
def E := p.k * (p.T * p.P)

/-- SIMD size scale. -/
def S := p.T * p.P * hpow p.n (10*p.a)

def rW := logS p.n 0 0 0 (1/4)
def rLo := logS p.n 0 0 1 (-1/4)
def rHi := logS p.n 0 0 0 (4/100)
/-- Bits per word. -/
def w : ℕ := 2^p.rW
/-- Low lane count. -/
def q : ℕ := 2^p.rLo
/-- Interval size. q words. -/
def Q := p.q * p.w
/-- SIMD replication (lane count). -/
def H := 2^p.rHi * p.Q

/-- Tape scale D. -/
def D := powS p.n 1 1 (-1/8) (1 - p.a)
/-- Planner scale. -/
def M := powS p.n 1 1 (-1/4) (1 - p.a)
/-- Instruction scale. -/
def B := powS p.n 1 1 (-1/2) (1 - p.a)
/-- Tiny vs N, but larger than polynomial in worker count. -/
def tiny : ℕ := 2^(p.n^6)

end Params
end
end
end BSD.Flat.Dim

end OAI.NumberTheory.BirchSwinnertonDyer
