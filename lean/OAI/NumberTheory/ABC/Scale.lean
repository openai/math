module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scale of the finite obstruction

We fix the parameters of Theorem 'Finite obstruction' explicitly using a
single scale `S`. The number of channels `n` can be chosen later and can be
arbitrarily large for fixed `S`. In the classical abc proof, `S` need be only
exponential in the inverse of the radical deficit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Master scale `S` and number of channels `n`. -/
structure Scale where
  /-- Upper bound on initial parameters such as Witt length. -/
  S : ℝ
  hS : 10 ^ 10 ≤ S
  /-- Number of channels. -/
  n : ℕ
  hn : 1 ≤ n

namespace Scale

variable (σ : Scale)

/-- Certificate degree factor. -/
def Cstar : ℝ := σ.S ^ 2

/-- Jet radius factor. -/
def rho : ℝ := 1 / σ.S ^ 3

/-- Local saving factor. -/
def zeta : ℝ := 1 / σ.S

/-- Input mask budget. -/
def B : ℝ := σ.S ^ 200

/-- Number of tests in activation up to this size. -/
def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊

/-- Required separation of heights. -/
def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta

/-- List length. -/
def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊

/-- Degree per-channel conversion (polarization). -/
def gamma : ℝ := 1 / σ.S ^ 3

/-- Packet aperture. -/
def a : ℝ := 1 / σ.S ^ 7

/-- Tolerated fraction of unrestricted channels. -/
def beta : ℝ := 1 / σ.S ^ 10

/-- Initial leakage exponent. -/
def lam : ℝ := 1 / σ.S ^ 5

/-- Follow-on leakage exponent. -/
def kappa : ℝ := σ.S ^ 11

/-- Output mask budget multiplier. -/
def cmask : ℝ := σ.S ^ 20

end Scale
end OAI.NumberTheory.ABC
