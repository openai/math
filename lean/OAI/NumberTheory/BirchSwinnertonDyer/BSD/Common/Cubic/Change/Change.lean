module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Subst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Addition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericChart

/-!
# Group isomorphisms of admissible changes
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

open WeierstrassCurve

namespace Change

variable {W V : WeierstrassCurve R} (c : VariableChange R) (h : c • V = W)

public theorem sm_zero : actSm c h 0 = 0 := by
  rw [SmPoint.zero_eq_origin,SmPoint.zero_eq_origin]
  exact Subtype.ext (act_origin c h)

private theorem generic {G H : GS R}
    [AlgebraicGeometry.IsIntegral (G.space.prod G.space).scheme.left]
    [IsSeparated H.space.scheme.hom] (u : G.space ⟶ H.space)
    (g : ∀ {K : Type} [Field K] (i : R →+* K), Function.Injective i →
      ∀ p q, GS.spaceApp u i (p+q) = GS.spaceApp u i p + GS.spaceApp u i q)
    (f : R →+* S) (p q) :
    GS.spaceApp u f (p+q) = GS.spaceApp u f p + GS.spaceApp u f q := by
  let X := G.space.prod G.space
  let a : X ⟶ H.space :=
    ⟨fun f x => u.app f ((fun a b : G.pt f => a+b) x.1 x.2),
      fun i e x => ((congrArg (u.app _) (map_add (M := G.pt _) (N := G.pt _) (G.map i e) x.1 x.2)).symm.trans
        (u.naturality i e _))⟩
  let b : X ⟶ H.space :=
    ⟨fun f x => (fun a b : H.pt f => a+b) (u.app f x.1) (u.app f x.2),
      fun i e x => (congrArg₂ (fun (a b : H.pt _) => a+b)
        (u.naturality i e x.1) (u.naturality i e x.2)).trans
        (map_add (H.map i e) _ _).symm⟩
  have inj : Function.Injective (algebraMap R X.ff) := by
    intro x y h
    have e : algebraMap R X.Func x = algebraMap R X.Func y := by
      apply Sch.eval_eta_injective
      simpa
    simpa using congrArg (X.eval ((0 : G.pt (.id R)),(0 : G.pt (.id R)))) e
  have e : a = b := Sch.hom_ext_eta (g _ inj _ _)
  exact congr($(e).app f (p,q))

attribute [local instance] prod_smooth prod_geom in
private theorem add_domain [IsDomain R] [IsNoetherianRing R] (hd : V.Δ ≠ 0)
    (f : R →+* S) (p q : SmPoint (W.map f)) :
    actSm (c.map f) (map_eq c f h) (p+q) =
    actSm (c.map f) (map_eq c f h) p + actSm (c.map f) (map_eq c f h) q := by
  have : AlgebraicGeometry.IsIntegral
      ((sm W).space.prod (sm W).space).scheme.left := domain_total ((smSpace W).prod (smSpace W))
  have : IsSeparated (sm V).space.scheme.hom :=
    inferInstanceAs (IsSeparated (smSpace V).scheme.hom)
  refine generic (smMorphism c h) ?_ f p q
  intro K _ i hi p q
  have e : (V.map i).IsElliptic :=
    ⟨by rw [map_Δ]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr hd)⟩
  have : (W.map i).IsElliptic := by rw [← map_eq c i h]; infer_instance
  have : (sm (W.map i)).IsAV := .of_iso (upgrade _)
  exact GS.spaceApp_add (smMorphism (c.map i) (map_eq c i h))
    (sm_zero (c.map i) (map_eq c i h)) (.id K) p q

namespace Uni
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 4) Universal.Base
abbrev B := Localization.Away (X 0 : Poly)
abbrev ι := algebraMap Poly B

def vc : VariableChange B :=
  ⟨(IsLocalization.Away.algebraMap_isUnit (X 0 : Poly)).unit, ι (X 1), ι (X 2), ι (X 3)⟩

def curve := Universal.curve.map (ι.comp C)

theorem reg : Submonoid.powers (X 0 : Poly) ≤ nonZeroDivisors Poly :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero _)

instance : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors _ reg

theorem discr : curve.Δ ≠ 0 := by
  rw [curve,map_Δ,map_ne_zero_iff]
  · exact Universal.discr_ne
  · exact (IsLocalization.injective B reg).comp (C_injective ..)

theorem classify : ∃ f, vc.map f = c ∧ curve.map f = V := by
  let g := eval₂Hom (Universal.classify V) ![(c.u : R), c.r,c.s,c.t]
  have hg : IsUnit (g (X 0)) := by simp [g]
  let f : B →+* R := IsLocalization.Away.lift _ hg
  have hf (x) : f (ι x) = g x := IsLocalization.Away.lift_eq _ hg x
  refine ⟨f,?_,?_⟩
  · ext <;> simp [vc,hf,g]
  · have e : f.comp (ι.comp C) = Universal.classify V :=
      RingHom.ext fun x => by simp [hf,g]
    exact (congrArg (Universal.curve.map ·) e).trans (Universal.map_classify V)

end Uni

@[expose] public section

theorem actSm_add (p q : SmPoint W) :
    actSm c h (p+q) = actSm c h p + actSm c h q := by
  obtain ⟨f,rfl,rfl⟩ := Uni.classify (V := V) c
  have e : (Uni.vc • Uni.curve).map f = W :=
    (map_variableChange ..).symm.trans h
  cases e
  exact add_domain Uni.vc rfl Uni.discr f p q

def smooth (h : c • V = W) : sm W ⟶ sm V where
  app f := ⟨⟨_,sm_zero _ (map_eq c f h)⟩, actSm_add _ (map_eq c f h)⟩
  naturality i e x := (smMorphism c h).naturality i e x

def smIso (h : c • V = W) : sm W ≅ sm V where
  hom := smooth c h
  inv := smooth c⁻¹ (by rw [← h,inv_smul_smul])
  hom_inv_id := by
    ext S _ f x : 1
    exact Subtype.ext (congr($((spaceIso c h).hom_inv_id).app f x.val))
  inv_hom_id := by
    ext S _ f x : 1
    exact Subtype.ext (congr($((spaceIso c h).inv_hom_id).app f x.val))

variable [W.IsElliptic] [V.IsElliptic]

theorem act_zero : act c h 0 = 0 := by
  rw [Point.zero_eq_origin,Point.zero_eq_origin,act_origin]

theorem act_add (p q : Point W) :
    act c h (p+q) = act c h p + act c h q := by
  change act c h ((asSmooth W p).val + (asSmooth W q).val) = _
  rw [← val_add]
  exact (congrArg Subtype.val (actSm_add c h ..)).trans (val_add ..)

def hom (h : c • V = W) : grp W ⟶ grp V where
  app f := ⟨⟨_,act_zero _ (map_eq c f h)⟩, act_add _ (map_eq c f h)⟩
  naturality i e x := (morphism c h).naturality i e x

def iso (h : c • V = W) : grp W ≅ grp V where
  hom := hom c h
  inv := hom c⁻¹ (by rw [← h, inv_smul_smul])
  hom_inv_id := by ext S _ f x : 1; exact congr($((spaceIso c h).hom_inv_id).app f x)
  inv_hom_id := by ext S _ f x : 1; exact congr($((spaceIso c h).inv_hom_id).app f x)

theorem hom_bc (f : R →+* S) :
    (hom c h).bc f = hom (c.map f) (map_eq c f h) := rfl

theorem hom_one : hom 1 (one_smul _ W) = 𝟙 _ := by
  ext S _ f x : 1
  exact congr($(morphism_one (W := W)).app f x)

theorem hom_mul {U : WeierstrassCurve R} [U.IsElliptic]
    (d : VariableChange R) (g : d • U = V) :
    hom (c*d) (by rw [mul_smul,g,h]) = hom c h ≫ hom d g := by
  ext S _ f x : 1
  exact congr($(morphism_mul c d h g).app f x)

theorem hom_aff (f : R →+* S) {x y : S} (e : (W.map f).toAffine.Equation x y) :
    (hom c h).app f (aff W f x y e) =
      aff V f _ _ (affine _ (map_eq c f h) e) :=
  act_affine _ (map_eq c f h) e

end
end Change
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
