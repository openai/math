module

public import OAI.NumberTheory.BSD.AG.Grade.Defs
public import OAI.NumberTheory.BSD.AG.Coh.Clean
public import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Cohomology of positive definite widths on ordinary stages
-/

public section

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)
open scoped ComplexOrder

/-- Positive definite width lines have vanishing higher cohomology
and finite projective sections, with base change. Rank of sections
is the determinant. -/
class WidthRR : Prop where
  line_clean (E : Geo) {A : Type} [CommRing A] [Smooth E A] (u : A)
      {J : Scope} {W : Width} (hw : RawWidth false W) (hp : W.PD J)
      (hu : u^2 = -1 ∨ RealMatrix W) :
    (line E u false J W).Clean A
  rank_line (E : Geo) {A : Type} [CommRing A] [Smooth E A] (u : A)
      {J : Scope} {W : Width} (hw : RawWidth false W) (hp : W.PD J)
      (hu : u^2 = -1 ∨ RealMatrix W) (p : PrimeSpectrum A) :
    (Module.rankAtStalk (line E u false J W).Γ p : ℂ) = W.det J

export WidthRR (line_clean rank_line)

variable [WidthRR] (E : Geo)

section
variable {A : Type} [CommRing A] [Smooth E A] (u : A)
    {J : Scope} {W : Width} (hw : RawWidth false W) (hp : W.PD J)
    (hu : u^2 = -1 ∨ RealMatrix W)
include hw hp hu

theorem line_acyclic : (line E u false J W).Acyclic :=
  (line_clean E u hw hp hu).acyclic

theorem line_finite : Module.Finite A (line E u false J W).Γ :=
  (line_clean E u hw hp hu).finite

theorem line_projective : Module.Projective A (line E u false J W).Γ :=
  (line_clean E u hw hp hu).proj

end

theorem finrank_line {K : Type} [Field K] [Smooth E K] (u : K)
    {J : Scope} {W : Width} (hw : RawWidth false W) (hp : W.PD J)
    (hu : u^2 = -1 ∨ RealMatrix W) :
    (Module.finrank K (line E u false J W).Γ : ℂ) = W.det J := by
  have h := rank_line E u hw hp hu (default : PrimeSpectrum K)
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  exact h

end OAI.NumberTheory.BSD.AG.stage
