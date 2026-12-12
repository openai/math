module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# Algebraic scalar costs

For finite tuples of standard length we usually use this cost bound on each entry
separately. To control also joint coefficient field degrees on polynomials (possibly
nonstandard size), we'll use `OAI.NumberTheory.Transcendence.Arith.MvSize` on qbar polynomials,
and `OAI.NumberTheory.Transcendence.Arith.IntMvSize` on integer polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence

/-- Algebraic, of bounded degree and (absolute logarithmic) height. -/
structure Cost (d h : ℝ) (z : ℂ) : Prop where
  alg : z ∈ qbar
  deg : (minpoly ℚ z).natDegree ≤ d
  height : Arith.height z ≤ h

theorem Cost.mono {d h d' h' : ℝ} {z : ℂ} (hc : Cost d h z)
    (hd : d ≤ d') (hh : h ≤ h') : Cost d' h' z :=
  ⟨hc.alg, hc.deg.trans hd, hc.height.trans hh⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
