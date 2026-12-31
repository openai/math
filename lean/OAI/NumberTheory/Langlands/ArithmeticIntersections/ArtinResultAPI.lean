module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MatchesFrob
public import OAI.NumberTheory.Langlands.ExplicitArtinDefs
public import OAI.NumberTheory.Langlands.EulerData.Trace
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Wave result at finite Galois level

P1 `uni:artin`, `uni:regular` and intro comparison (for a wave with
Frobenius shift law as in `MatchesFrob`).
-/

@[expose] public section

noncomputable section

open NumberField InfinitePlace MeasureTheory
open scoped ContDiff ComplexConjugate Classical

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

def dedekindData (K : Type) [Field K] [NumberField K] : EulerData K where
  roots _ := {1}
  arch v := if v.IsReal then {0} else 0 ::ₘ {1}
  conductor := |(discr K : ℝ)|
  conductor_pos := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))

def bothArch (μ : ℂ) (f : ℝ → ℂ) : ℂ :=
  archDist μ f + conj (archDist μ (fun x ↦ conj (f (-x))))

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

structure ArtinResult (W : LieWave Gal(K/ℚ)) : Prop where
  explicit (X : FRep ℂ Gal(K/ℚ)) : IsArtinExplicit X.char (artinExplicit X.char)
  character (X : FRep ℂ Gal(K/ℚ)) {f} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    W.L (fun z ↦ f z.1.toAdd * X.char z.2) = (artinExplicit X.char).trace f
  regular {f} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    W.L (fun z ↦ if z.2 = 1 then f z.1.toAdd else 0) =
      (Module.finrank ℚ K : ℂ)⁻¹ * (dedekindData K).trace f
  short {f} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
      (hs : ∀ x, Real.log 2 ≤ |x| → f x = 0) :
    let d : ℂ := Module.finrank ℚ K
    let r : ℂ := nrRealPlaces K / d
    W.L (fun z ↦ if z.2 = 1 then f z.1.toAdd else 0) =
      -(Real.log |(discr K : ℝ)| : ℂ) / d * f 0 +
        (1 + r)/2 * bothArch 0 f + (1 - r)/2 * bothArch 1 f

end OAI.NumberTheory.Langlands.ArithmeticIntersections
