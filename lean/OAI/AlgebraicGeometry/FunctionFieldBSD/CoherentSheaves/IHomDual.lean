module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Dual
public import Mathlib.LinearAlgebra.Contraction

/-!
The internal Hom sheaf as tensor with dual.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod}


/-- Natural pairing by rank-one maps; compare `VB.generates_ihom`. -/
def FP.rankOne (h : M.FP) (N : X.Mod) :
    h.fdual.Pairing N (h.ihom N) where
  stalk _ := LinearMap.smulRightₗ
  good := Sheets.map₂_of_regAt fun _ _ _ ha hb =>
    h.regAt_ihom_iff.mpr fun _ hs => Sheets.RegAt.smul (a := X.𝒪.sheets)
      (h.regAt_ihom_iff.mp ha _ hs) hb

def VB.fdualTensorEquiv (h : M.VB) (N : X.Mod) :
    (h.fp.fdual.tensor N).Equiv (h.fp.ihom N) where
  stalk x :=
    letI := (h x).free
    letI := (h x).finite
    dualTensorHomEquiv (X.𝒪 x) (M x) (N x)
  good := (h.fp.rankOne N).lift.good

lemma VB.fdualTensorEquiv_stalk (h : M.VB) (N : X.Mod) (x : X) :
    letI := (h x).free
    letI := (h x).finite
    h.fdualTensorEquiv N x = dualTensorHomEquiv (X.𝒪 x) (M x) (N x) := rfl

def VB.dualTensorEquiv (h : M.VB) (N : X.Mod) :
    (M.dual.tensor N).Equiv (h.fp.ihom N) :=
  (dual_eq h.fp) ▸ (h.fdualTensorEquiv N)

end OAI.NumberTheory.Transcendence.ModSh
