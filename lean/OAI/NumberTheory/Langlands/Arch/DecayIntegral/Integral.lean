module

public import OAI.NumberTheory.Langlands.Arch.Decay
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.LocalFieldReal
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Absolute convergence of Rankin–Selberg integrals from decay (interface)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arch

open _root_.MeasureTheory MGL RS
open scoped SchwartzMap

attribute [local instance low] archAlgebra

/-- Absolute convergence for equal or adjacent ranks, to the right of the
sum of the decay exponents. Only assumes measurability of the integrand
and decay, not invariance (or actual Whittaker property). -/
class DecayIntegral : Prop where
  integrable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K] {m : ℕ} (r : Balanced)
      {W : MGL (r.rank m) K → ℂ} {W' : MGL m K → ℂ} {b b' : ℝ}
      (hb : 0 ≤ b) (hb' : 0 ≤ b') (hW : Decay b W) (hW' : Decay b' W')
      (φ : 𝓢(Fin m → K, ℂ)) {s : ℂ} (hs : b + b' < s.re)
      (hm : Measurable (bFn r W W' φ s)) :
    Integrable (bFn r W W' φ s) (unipLocalQ m K)

end OAI.NumberTheory.Langlands.Arch
