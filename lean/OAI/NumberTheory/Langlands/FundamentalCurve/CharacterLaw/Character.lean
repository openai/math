module

public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.EulerData.Trace

/-!
# P2 character formula fc:flow:characterthm
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped ContDiff

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [MeasurableSpace K] [Wave K]

/-- Character formula. `E` corresponds to X∨. -/
class CharacterLaw : Prop where
  formula {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : URep.Class (ZF K ι)) (h : ℝ → ℂ) : ContDiff ℝ ∞ h → HasCompactSupport h →
    Wave.Lsub (KF K ι) (fun z ↦ h z.1.toAdd * E.dual.char z) = E.euler.trace h

end OAI.NumberTheory.Langlands.FundamentalCurve
