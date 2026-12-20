module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Transcendence.Geo.ModSh.TopAlgebra

/-!
# Twist isomorphisms

See also `ModSh.tensorTwist`, `twist_twist`, `twist_one`, `LineBundle.toMod_mul`.
Here we give isomorphisms identity on stalks.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} (M N : X.Mod) (K L : X.Line)

def twistOne : (M.twist 1).Equiv M where
  stalk _ := LinearEquiv.refl _ _
  good := Sheets.map_of_regAt (fun _ _ => twist_one_regAt.mp)

def twistTwist : ((M.twist K).twist L).Equiv (M.twist (L * K)) where
  stalk _ := LinearEquiv.refl _ _
  good := Sheets.map_of_regAt (fun _ _ => twist_twist_regAt.mp)

def twistCongr {K L : X.Line} (e : K = L) : (M.twist K).Equiv (M.twist L) where
  stalk _ := LinearEquiv.refl _ _
  good := by subst e; exact (Equiv.refl _).good

def lineCongr {K L : X.Line} (e : K = L) : K.toMod.Equiv L.toMod where
  stalk _ := LinearEquiv.refl _ _
  good := by subst e; exact (Equiv.refl _).good

def twistSelf : (X.𝒪.self.twist L).Equiv L.toMod :=
  lineCongr (mul_one L)

def twistTensorLeft : ((M.twist L).tensor N).Equiv ((M.tensor N).twist L) where
  stalk _ := LinearEquiv.refl _ _
  good := by
    refine (tensor_map_iff (M := M.twist L) (N := N) (P := (M.tensor N).twist L)
      (fun _ => LinearMap.id)).mpr ?_
    refine Sheets.map₂_of_regAt (fun x s t hs ht => ?_)
    obtain ⟨u,hu⟩ := L.exists_frame x
    apply (hu.twist_iff (N := M.tensor N)).mpr
    exact (M.tmul N).regAt ((hu.twist_iff (N := M)).mp hs) ht

def twistTensorRight : (M.tensor (N.twist L)).Equiv ((M.tensor N).twist L) where
  stalk _ := LinearEquiv.refl _ _
  good := by
    refine (tensor_map_iff (M := M) (N := N.twist L) (P := (M.tensor N).twist L)
      (fun _ => LinearMap.id)).mpr ?_
    refine Sheets.map₂_of_regAt (fun x s t hs ht => ?_)
    obtain ⟨u,hu⟩ := L.exists_frame x
    apply (hu.twist_iff (N := M.tensor N)).mpr
    have h := (M.tmul N).regAt hs ((hu.twist_iff (N := N)).mp ht)
    convert! h using 1
    funext y
    exact (TensorProduct.tmul_smul _ _ _).symm

def twistTensor :
    ((M.twist K).tensor (N.twist L)).Equiv ((M.tensor N).twist (K * L)) :=
  (M.twistTensorLeft ..).trans <|
    ((M.twistTensorRight N L).twist K).trans ((M.tensor N).twistTwist L K)

lemma twistOne_apply (x : X) (m : M x) : M.twistOne x m = m := rfl

lemma twistTwist_apply (x : X) (m : M x) : M.twistTwist K L x m = m := rfl

lemma twistCongr_apply {K L : X.Line} (e : K = L) (x : X) (m : M x) :
    M.twistCongr e x m = m := rfl

lemma twistSelf_apply (x : X) (r : X.𝒪 x) : twistSelf L x r = r := rfl

lemma twistTensorLeft_apply (x : X) (v : M.tensor N x) :
    M.twistTensorLeft N L x v = v := rfl

lemma twistTensorRight_apply (x : X) (v : M.tensor N x) :
    M.twistTensorRight N L x v = v := rfl

lemma twistTensor_apply (x : X) (v : M.tensor N x) :
    M.twistTensor N K L x v = v := rfl

/-- This one needn't be identity on stalks. -/
def twistIso {K L : X.Line} (h : K.Isomorphic L) : (M.twist K).Equiv (M.twist L) :=
  (M.tensorTwist K).symm.trans <|
    (((LineBundle.isomorphic_iff_equiv.mp h).some).tensor (Equiv.refl M)).trans
      (M.tensorTwist L)

end OAI.NumberTheory.Transcendence.ModSh
