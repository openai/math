module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic

/-!
# Comparison of the elliptic and smooth-locus laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

namespace Universal

abbrev EllBase := Localization.Away curve.Δ

def ell : WeierstrassCurve EllBase := curve.map (algebraMap _ _)

theorem discr_ne : curve.Δ ≠ 0 := by
  let V : WeierstrassCurve ℤ := ⟨0,0,0,-1,0⟩
  have h : V.Δ ≠ 0 := by decide +revert
  intro e
  apply h
  rw [← map_classify V, WeierstrassCurve.map_Δ, e, map_zero]

instance : IsDomain EllBase := IsLocalization.isDomain_of_le_nonZeroDivisors _
  (powers_le_nonZeroDivisors_of_noZeroDivisors discr_ne)

instance : ell.IsElliptic where
  isUnit := by
    rw [ell, WeierstrassCurve.map_Δ]
    exact IsLocalization.Away.algebraMap_isUnit _

private theorem away (x : R) (g : R →+* S) (h : IsUnit (g x)) :
    ∃ f : Localization.Away x →+* S, f.comp (algebraMap _ _) = g :=
  ⟨IsLocalization.Away.lift _ h, RingHom.ext fun _ => IsLocalization.Away.lift_eq _ h _⟩

theorem exists_map_ell (W : WeierstrassCurve R) [W.IsElliptic] :
    ∃ f, ell.map f = W := by
  have h : IsUnit (classify W curve.Δ) := by
    rw [← WeierstrassCurve.map_Δ,map_classify]
    exact W.isUnit_Δ
  obtain ⟨f,e⟩ := away _ _ h
  exact ⟨f,(congrArg (curve.map ·) e).trans (map_classify W)⟩

end Universal

@[simp] theorem val_zero_eq_zero (W : WeierstrassCurve R) [W.IsElliptic] :
    (0 : SmPoint W).val = 0 := by
  rw [SmPoint.zero_eq_origin, Point.zero_eq_origin]; rfl

private theorem val_add_field (V : WeierstrassCurve K) [V.IsElliptic] (p q : SmPoint V) :
    (p+q).val = p.val + q.val := by
  classical
  obtain ⟨x,rfl⟩ := (SmPoint.interp V).surjective p
  obtain ⟨y,rfl⟩ := (SmPoint.interp V).surjective q
  rw [← SmPoint.interp_add]
  exact law.interp_add V x y

private theorem val_add_domain [IsDomain R] [IsNoetherianRing R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (f : R →+* S) (p q : SmPoint (W.map f)) :
    (p+q).val = p.val + q.val := by
  have : IsSeparated (grp W).space.scheme.hom :=
    inferInstanceAs (IsSeparated (space W).scheme.hom)
  exact sm_hom_of_field W (grp W) (incl W) (fun _ => val_add_field _) f p q

@[simp] theorem val_add {W : WeierstrassCurve R} [W.IsElliptic] (p q : SmPoint W) :
    (p+q).val = p.val + q.val := by
  obtain ⟨f,rfl⟩ := Universal.exists_map_ell W
  exact val_add_domain _ f p q

variable (W : WeierstrassCurve R) [W.IsElliptic]

def upgradeHom : sm W ⟶ grp W where
  app _ := ⟨⟨Subtype.val, val_zero_eq_zero _⟩, val_add⟩
  naturality _ _ _ := rfl

instance : IsIso (upgradeHom W) :=
  (GS.isIso_iff_app _).mpr fun _ => (asSmooth _).symm.bijective

theorem upgradeHom_bc (f : R →+* S) :
    (upgradeHom W).bc f = upgradeHom (W.map f) := rfl

/-- If the discriminant is a unit, inclusion is a group scheme isomorphism. -/
def upgrade : sm W ≅ grp W := asIso (upgradeHom W)

@[simp] theorem upgrade_hom (f : R →+* S) (p : (sm W).pt f) :
    (upgrade W).hom.app f p = p.val := rfl

@[simp] theorem upgrade_inv_val (f : R →+* S) (p : (grp W).pt f) :
    ((upgrade W).inv.app f p).val = p := congr($((upgrade W).inv_hom_id).app f p)

@[simp] theorem upgrade_hom_toSm [DecidableEq K] (f : R →+* K)
    (p : (W.map f).toAffine.Point) :
    (upgrade W).hom.app f (toSm W f p) = ofPt W f p := rfl

instance : SmoothOfRelativeDimension 1 (grp W).scheme.hom := smooth_space W

instance : GeometricallyIntegral (grp W).scheme.hom :=
  inferInstanceAs (GeometricallyIntegral (space W).scheme.hom)

instance : (grp W).IsSmooth where
  exists_model := ⟨_, SmoothOfRelativeDimension.smooth 1 (grp W).scheme.hom⟩

instance : IsProper (grp W).scheme.hom :=
  inferInstanceAs (IsProper (space W).scheme.hom)

instance : (grp W).Separated where
  exists_model := ⟨(space W).model, inferInstance⟩

instance : (grp W).FiniteType where
  exists_model := ⟨(space W).model, inferInstance, inferInstance⟩

instance : (grp W).GeomConnected where
  exists_model := ⟨_, GS.geomConn_of_geomInt (space W).scheme.hom⟩

instance (V : WeierstrassCurve R) : (sm V).GeomConnected where
  exists_model := ⟨_, GS.geomConn_of_geomInt (smSpace V).scheme.hom⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
