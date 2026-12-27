module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Covariant
public import Mathlib.Analysis.RCLike.Extend

/-!
# Swan: modular map, via analytic charts

Jointly provides the criterion for underlying algebraic geometry
and a primitive for a test differential, suited to computing
radial tables.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Esis Esis.Garden
open Filter Topology _root_.Matrix Matrix
open Nat (Primes)
open scoped Analytic ContDiff

variable {p : Primes} {s : Stair p} {E : EC ℚ}

structure SwanD (D : ℕ) [NeZero D] (E : EC ℚ) where
  run : Label D → ℂ → E.LieOver ℂ
  smooth : ∀ M z, 0 < z.im → ContDiffAt ℝ ∞ (run M) z
  cov : Covariant E.space here (fun M z => E.expB here (run M z))
  cusp : ∀ M, Tendsto (fun z => E.expB here (run M z))
               (comap Complex.im atTop) (𝓝 0)

def SwanD.K0 {D : ℕ} [NeZero D] (a : SwanD D E) (y : E.cofShape → ℤ) (M : Label D)
    (z : ℂ) : ℂ :=
  (E.sheer y).extendRCLike (a.run M z)

structure Swan (s : Stair p) (E : EC ℚ) extends SwanD (s.D 0) E

def Swan.K (a : Swan s E) (y : E.cofShape → ℤ) (j : ℕ) (M : Label (s.D j)) (z : ℂ) : ℂ :=
  a.K0 y (redLabel (s.base j) M) z

lemma Swan.K_zero (a : Swan s E) (y : E.cofShape → ℤ) : a.K y 0 = a.K0 y := by
  funext M z
  rw [K, redLabel_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
