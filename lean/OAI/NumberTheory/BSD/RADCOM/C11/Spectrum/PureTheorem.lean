module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Pure
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Main

/-!
# Spectrum theorem for pure words

Pure words may be taken along any basis, and are scored at the
probe along the first basis vector. Output includes admissibility,
tagging and mass laws as in the spectrum theorem.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum

section
variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] [C.Ab] [C.Linear KB]
variable {W : C.Ob} {β : Beta} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

structure PureCorrect (P : WordOps W) (cen : Plane β W)
    (J : Label (W.word I).End (SVal I)) : Prop where
  adm : P.Adm cen.words J
  mass : ∀ᵐ r ∂J.law, IsMass r.1
  pure_score (x : QCol I) (B : BiDir) (U V : MonoWord I) :
    J.Scored (P.evalD cen.words (colProbe x B.z) (B.pureLine U V))
      (fun r => monoScore r.1 x U)

end

class PureTheorem : Prop where
  exists_label {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      {W : C.Ob} {P : WordOps W} {β : Beta} {cen unc : Plane β W}
      {S : Finset TBin} {L : Label W.End GVal} :
    cen.Valid → unc.Law → CoupledPlane S cen unc L → P.Rich cen.words →
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I],
    ∃ J : Label (W.word I).End (SVal I), Tagged L J ∧ PureCorrect P cen J

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
