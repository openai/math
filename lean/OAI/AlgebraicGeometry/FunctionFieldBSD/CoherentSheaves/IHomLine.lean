module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Twist
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Dual
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHomTwist

/-! # Internal Hom to a line bundle -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod}

/-- Internal Hom to a line as a twist of the dual. -/
def FP.ihomLineTwist (h : M.FP) (L : X.Line) :
    (h.ihom L.toMod).Equiv (h.fdual.twist L) :=
  (h.ihomCongr h (Equiv.refl M) (twistSelf L).symm).trans (h.ihomTwist _ L)

lemma FP.ihomLineTwist_apply (h : M.FP) (L : X.Line) (x : X)
    (f : M x →ₗ[X.𝒪 x] X.𝒪 x) : h.ihomLineTwist L x f = f := by
  rfl

/-- A section of the L-twisted dual as a homomorphism into the line. -/
def FP.fdualTwistSections (h : M.FP) (L : X.Line) :
    (h.fdual.twist L).Sections ≃+ M.Hom L.toMod :=
  ((h.ihomLineTwist L).symm.over _).toAddEquiv.trans (h.ihomSections _)

lemma FP.fdualTwistSections_stalk (h : M.FP) (L : X.Line)
    (s : (h.fdual.twist L).Sections) (x : X) :
    h.fdualTwistSections L s x = s x () := rfl

lemma FP.fdualTwistSections_symm_apply (h : M.FP) (L : X.Line)
    (f : M.Hom L.toMod) (x : X) :
    (h.fdualTwistSections L).symm f x () = f x := rfl

end OAI.NumberTheory.Transcendence.ModSh
