module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.SplitBundles
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-!
# Regular logarithmic rack (non-collision, ordinary infinity)
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

variable {A ι n : Type} [CommRing A] [DecidableEq n] [Fintype n]

structure Spect (g h : A[X]) (M : Matrix n n A[X]) : Prop where
  clean (p : A[X] →+* ℂ) (pg : p g = 0) (ph : p h = 0) :
    ∀ z ∈ spectrum ℂ (M.map p), z.im = 0 ∧ 0 < z.re ∧ z.re < 1
  other (p : A[X] →+* ℂ) (pg : p g = 0) (ph : p h ≠ 0) :
    IsNilpotent (M.map p)

namespace SplitBundle

structure Regular (K : SplitBundle A ι n) (g h : A[X]) (dg : Option ι → A[X])
    (κ : n → ℤ) : Prop where
  adapted : K.Adapted κ
  num_deg : K.NumDeg g g.natDegree 0
  q_deg : K.QDeg h.natDegree
  log : ∃ M, K.Log g dg M ∧ Spect g h M
