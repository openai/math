module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ModuleEvaluation.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineVB
public import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-!
# Evaluating QC modules on affine opens

`secPt` exhibits base change; `ptMap` also. Finite and projective results.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
  {M : X.Mod} {U : X.Opens} {x : X.pt R} {x' : X.pt R'}



lemma isBC_ptSec (M : X.Mod) (x : X.pt R) :
    IsBC (Sp.sec (R := R)).toRingHom (@pt.sec _ _ _ M x) :=
  IsBC.of_bijective
    ({ toFun := pt.sec
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
      M.pt x →ₛₗ[(Sp.sec (R := R)).toRingHom] (M.pb x.hom).Sec ⊤)
    Sp.sec.surjective bijective_id

def ofPtSec (M : X.Mod) (x : X.pt R) (m : (M.pb x.hom).Sec ⊤) : M.pt x := m

lemma isBC_secPt_top (M : X.Mod) (x : X.pt R) :
    IsBC (Sp.sec (R := R)).symm.toRingHom (M.ofPtSec x) := by
  let i : (M.pb x.hom).Sec ⊤ →ₛₗ[(Sp.sec (R := R)).symm.toRingHom] M.pt x :=
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a m
        change a • m = Sp.sec (Sp.sec.symm a) • m
        rw [RingEquiv.apply_symm_apply] }
  exact IsBC.of_bijective i Sp.sec.symm.surjective bijective_id

lemma QC.isBC_secPt (h : M.QC) (hu : IsAffineOpen U) (x : X.pt R) (hx : x.Lands U) :
    IsBC (x.evalSec hx) (M.secPt x hx) :=
  (M.isBC_secPt_top x).comp (h.isBC_appLE hu (isAffineOpen_top _)
    (M.unit x.hom) hx (fun y _ => M.isBC_unit x.hom y))


lemma QC.isBC_ptMap (h : M.QC) (φ : R →+* R') (e : x.map φ = x') :
    IsBC φ (M.ptMap φ e) := by
  have he : ((Sp.sec (R := R')).symm.toRingHom.comp
      (((Sp.map φ).map𝒪.appLE (U := ⊤) (V := ⊤) (fun _ _ => trivial)).comp
        Sp.sec.toRingHom)) = φ := by
    ext a
    change Sp.sec.symm _ = _
    exact (RingEquiv.symm_apply_eq _).mpr (Sp.app_sec φ a)
  conv_lhs => rw [← he]
  exact (M.isBC_secPt_top x').comp ((((M.isBC_unit x.hom).qc h).isBC_appLE
    (isAffineOpen_top _) (isAffineOpen_top _) (M.ptArrow φ e)
    (fun _ _ => trivial) (fun p _ => M.isBC_ptArrow φ e p)).comp (M.isBC_ptSec x))

lemma FP.finite_pt (h : M.FP) (x : X.pt R) : Module.Finite R (M.pt x) := by
  have := ((M.isBC_unit x.hom).fp h).finitePresentation_sec (isAffineOpen_top _)
  exact (M.isBC_secPt_top x).finite

lemma VB.projective_pt (h : M.VB) (x : X.pt R) : Module.Projective R (M.pt x) := by
  have := ((M.isBC_unit x.hom).vb h).projective_sec (isAffineOpen_top _)
  let := (Sp.sec (R := R)).symm.toRingHom.toAlgebra
  exact Module.Projective.of_equiv' ((M.isBC_secPt_top x).equiv)

end OAI.NumberTheory.Transcendence.ModSh

namespace AlgebraicGeometry.Scheme.pt

variable {X : Scheme.{0}} {R : Type} [CommRing R] {U : X.Opens} (x : X.pt R)

lemma evalSec_secEquiv (hx : x.Lands U) (a : Γ(X, U)) :
    x.evalSec hx (X.secEquiv U a) = Sp.global.symm (x.hom.appLE U ⊤ hx a) := by
  apply Sp.sec.injective
  rw [sec_evalSec]
  change _ = (Sp R).secEquiv ⊤ (Sp.global (Sp.global.symm _))
  rw [RingEquiv.apply_symm_apply]
  exact ((Scheme.secEquiv_res _ (homOfLE hx) (x.hom.app U a)).trans
    (by rw [x.hom.secEquiv_app]; rfl)).symm

lemma bijective_evalSec [IsOpenImmersion x.hom] (hx : x.Lands U)
    (e : x.hom.opensRange = U) : Function.Bijective (x.evalSec hx) := by
  rw [← x.hom.image_top_eq_opensRange] at e
  subst U
  apply (Function.Bijective.of_comp_iff _ (X.secEquiv _).bijective).mp
  rw [show _ ∘ _ = _ from funext (x.evalSec_secEquiv hx)]
  rw [← x.hom.appIso_hom']
  exact Sp.global.symm.bijective.comp (ConcreteCategory.bijective_of_isIso (x.hom.appIso _).hom)

end AlgebraicGeometry.Scheme.pt

namespace OAI.NumberTheory.Transcendence.ModSh.QC

lemma bijective_secPt {X : Scheme.{0}} {M : X.Mod} (h : M.QC)
    {R : Type} [CommRing R] {U : X.Opens} (x : X.pt R)
    [IsOpenImmersion x.hom] (hx : x.Lands U) (e : x.hom.opensRange = U) :
    Bijective (M.secPt x hx) :=
  (h.isBC_secPt (e ▸ isAffineOpen_opensRange x.hom) x hx).bijective (x.bijective_evalSec hx e)

end OAI.NumberTheory.Transcendence.ModSh.QC
