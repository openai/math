module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalCup

/-!
# Some local and global duality consequences

API. No finiteness assumption.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
open Function

variable {K : Type} [Field K] [NumberField K] [Places K]

section
variable {v : Place K} {A B C D : AV v.Completion}
    {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS}
    {f : A.Hom C} {g : D.Hom B}

/-- Surjectivity of the adjoint on local points implies injectivity on H¹. -/
theorem IsAdjoint.h1_injective (h : P.IsAdjoint Q f g)
    (hp : P.IsDuality) (hg : Surjective (g.onPts v.Completion)) :
    Injective (f.onGalPts.H1) := by
  exact h.injective_impl hp hg

/-- If the image of the adjoint on local points consists
of n-multiples, f kills n-torsion in H¹. -/
theorem IsAdjoint.h1_zero (h : P.IsAdjoint Q f g)
    (hq : Q.IsDuality) (n : ℕ) [NeZero n]
    (hg : ∀ y, ∃ x, n • x = g.onPts v.Completion y)
    (z : A.galPts.H1) (hz : n • z = 0) :
    f.onGalPts.H1 z = 0 := by
  exact h.zero_impl hq n hg z hz
end

variable {A B : AV K} {P : Biext A.toGS B.toGS}

/-- A one-place test by reciprocity. -/
theorem IsDuality.one_place (h : P.IsDuality) (n : ℕ) [NeZero n] (w : Place K)
    (x : (A.torsGal n).H1) (y : (B.torsGal n).H1) :
    let ξ (v : Place K) := (A.torsGal n).restH1 (GalAbs.restrict v.prolong) x
    let η (v : Place K) := (B.torsGal n).restH1 (GalAbs.restrict v.prolong) y
    (∀ v, ξ v ∈ (A.kummerModLoc n v.prolong).range) →
    (∀ v, v ≠ w → ξ v = 0 ∨ η v ∈ (B.kummerModLoc n v.prolong).range) →
    (∀ z ∈ (A.kummerModLoc n w.prolong).range, ∃ i : ℤ, i • ξ w = z) →
    η w ∈ (B.kummerModLoc n w.prolong).range := by
  exact h.one_place_impl n w x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
