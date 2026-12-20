module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SVal
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Power
public import OAI.NumberTheory.BSD.RADCOM.C11.Admissibility
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.WordLine
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Probe
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs

/-!
# Spectrum signature: theta words

The spectral label must jointly read the grade (`Tagged`), be admissible,
satisfy the mass axioms almost surely, and carry scores for theta words.
We use the same joint label for shear bundles in the moment argument.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] {W : C.Ob}
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The spectral label (mass and grade) projects to the grade label. -/
abbrev Tagged (L : Label W.End GVal) (J : Label (W.word I).End (SVal I)) : Prop :=
  J.snd = L.power I

variable [C.Ab] [C.Linear KB] {β : Beta}

/-- Spectral label properties on theta words. -/
structure Correct (P : WordOps W) (cen : Plane β W)
    (J : Label (W.word I).End (SVal I)) : Prop where
  adm : P.Adm cen.words J
  mass : ∀ᵐ r ∂J.law, IsMass r.1
  theta (x : QCol I) (z : Fin 2 → ℤ) (hz : IsCoprime (z 0) (z 1)) (T : ThetaWord I) :
    J.Scored (P.evalD cen.words (colProbe x z) (wordLine T))
      (fun r => r.1.score x z T)

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
