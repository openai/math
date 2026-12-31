module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Van
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.ClosedFiber
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Geom

/-! # The algebraic closed fiber -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site

open CategoryTheory NumberTheory.Langlands.AG Space

variable {R : Type} [CommRing R] [IsLocalRing R]
    {K : Type} [Field K]

private lemma unique [StrictLocal R] (z : R →+* K) [IsLocalHom z]
    (iz : z.IsIntegral)
    (P : GeoFld) (x y : spec P ⟶ spec K)
    (e : x ≫ sp z = y ≫ sp z) : x = y := by
  obtain ⟨x,rfl⟩ := spec.sp_surjective x
  obtain ⟨y,rfl⟩ := spec.sp_surjective y
  let := z.toAlgebra
  have : Algebra.IsIntegral R K := algebraMap_isIntegral_iff.mp iz
  rw [← sp_comp, ← sp_comp] at e
  exact congrArg sp (StrictLocal.field_hom_unique (x.comp z) x y rfl
    (spec.sp_injective e.symm) (by
      rw [(RingHom.injective_iff_ker_eq_bot x).mp x.injective,
        (RingHom.injective_iff_ker_eq_bot y).mp y.injective]))

omit [IsLocalRing R] in
public lemma integral_sp (z : R →+* K) (iz : z.IsIntegral) :
    IntegralMap (sp z) :=
  (integralMap_spec (ofRingMap (A := aff R) (B := aff K) z)).mpr iz

variable {X Y : Spc} {f : X ⟶ spec R} (z : R →+* K) [IsLocalHom z]
  (iz : z.IsIntegral)
  {v : Y ⟶ X} {g : Y ⟶ spec K} (sq : IsPullback v g f (sp z))

include iz sq

public lemma pb_inj [StrictLocal R] :
    Function.Injective (fun p : etale.Pt Y => p.map v) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ e
  obtain ⟨rfl,h⟩ := Pt.mk.inj e
  have h' := eq_of_heq h
  refine congrArg (Pt.mk p) (sq.hom_ext h' ?_)
  exact unique z iz p _ _ (by
    rw [Category.assoc,Category.assoc, ← sq.w, ← Category.assoc,h']; rfl)

public lemma pb_lift (p : etale.Pt X) (hp : (p.map f).Closed) :
    ∃ q, Pt.map q v = p := by
  let xp := ringOfSpec (S := p.F) (p.x ≫ f)
  have : IsLocalHom xp := hp
  let t := IsLocalRing.closedPoint p.F
  obtain ⟨w,hw⟩ := (integral_sp z iz).exists_lift_geom (sp xp) ((ptSpec _).symm t) (by
    refine ⟨(ptSpec _).symm (IsLocalRing.closedPoint K), ?_⟩
    rw [sp_eq_ofRingMap,sp_eq_ofRingMap,ptMap_ptSpec_symm,ptMap_ptSpec_symm]
    exact congrArg _ ((IsLocalRing.comap_closedPoint z).trans
      (IsLocalRing.comap_closedPoint xp).symm))
  replace hw := hw.trans (sp_ringOfSpec _)
  exact ⟨⟨p.probe,sq.lift _ _ hw.symm⟩,congrArg (Pt.mk _) (sq.lift_fst ..)⟩

omit [IsLocalRing R] iz in
public lemma pb_closed (p : etale.Pt Y) : ((p.map v).map f).Closed := by
  change IsLocalHom (ringOfSpec (S := p.F) (p.x ≫ v ≫ f))
  rw [sq.w, ← Category.assoc,ringOfSpec_comp,ringOfSpec_sp]
  infer_instance

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
