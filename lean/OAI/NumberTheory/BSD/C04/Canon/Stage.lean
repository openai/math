module
public import OAI.NumberTheory.BSD.C04.Canon.Map
public import OAI.NumberTheory.BSD.AR
public import OAI.NumberTheory.HeckeWeil.G.Stage

/-!
# Canonical arithmetic of a stage register
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Stage

open HeckeWeil.AR ShaFiniteness BSD.C02 BSD.C04

variable {K : NF} (S : Stage K.wt) (A : S.F)

/-- Register arithmetic; defeq `Stage.arch` of HeckeWeil.G.Refraction. -/
abbrev nativeArith : Arith K.wt where
  X := S.X A
  Y v := S.Y v A
  R := S.R
  h := S.h
  arith := S.arith

/-- Canonical arithmetic ambient of a stage register. -/
abbrev ca : CA K := (S.nativeArith A).canon (RIso.refl _)

lemma ca_ht (U : Obj (S.X A)) : (S.ca A).ht U = S.h (ind U) :=
  (S.nativeArith A).canon_ht (RIso.refl _) U

lemma ca_spec (v) (U : Obj (S.X A)) (d) :
    (S.ca A).spec v U d = specialize (S.R v) U d :=
  (S.nativeArith A).canon_spec (RIso.refl _) v U d

end OAI.NumberTheory.HeckeWeil.G.Stage
