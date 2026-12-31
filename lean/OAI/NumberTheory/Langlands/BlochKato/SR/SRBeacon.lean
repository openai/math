module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Bearing

/-! # Central spectral beacon -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Ink Skew Multiplicative _root_.MeasureTheory _root_.Matrix
open scoped RealInnerProductSpace Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

/-- Direction of distinguished linear response, as function of label. -/
def Spectrum.north (R : Spectrum ι) (l : R.G) : Mat ι :=
  (normFactor ι)⁻¹ • (R.U l)ᴴ

/-- Central spectral direction per §56. It takes frequency-zero
component (projection onto the pitch-invariant subspace)
of spectral tests with distinguished pitch-integrals. -/
structure SkyBeacon (b : ℝ) (C : Response R) : Prop where
  central (Z) : ∃ f : Age R.G,
    (∀ g : R.G, (∫ t : ℝ, f.sig (ofAdd t, g)) = ⟪Z, R.north g⟫) ∧
    C Z = R.M.fixed.starProjection (R.M.vec f)
  mass : C.hsSq = 2*b
  pairing (S : Study R) {s r D} : s < 0 → r < 0 → FirstOrder S.l S.z s r D →
    D.pair C = -(S.i * √(profile s r))

end OAI.NumberTheory.Langlands.BlochKato.SR
