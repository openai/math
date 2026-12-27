module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


variable {K : Type} [Field K]

instance EC.isCurve (E : EC K) : E.space.IsCurve where
  exists_model := by
    refine ⟨E.space.model, ?_, inferInstanceAs (IsProper E.scheme.hom),
      inferInstanceAs (GeometricallyIntegral E.scheme.hom)⟩
    rw [← E.dim_eq_one]
    exact GS.smooth_dim E.toGS

namespace Sch

variable {X : Sch K} [X.IsCurve]

open LineBundle

attribute [local instance] integral_curve proper_curve smooth_dim_curve

def puncturedOpen (x : X.pts K) : X.OpenSub := (pointSection x).basicOpen

theorem puncturedOpen_field (x : X.pts K) {F : Type} [Field F] {i : K →+* F}
    (y : X.pt i) : (puncturedOpen x).contains y ↔ y ≠ X.map i rfl x :=
  (Section.mem_basicOpen_field ..).trans (not_congr (pointSection_zero ..))

theorem puncturedOpen_geom (x : X.pts K) :
    GeometricallyIntegral (puncturedOpen x).obj.scheme.hom := by
  let Y := (puncturedOpen x).obj
  constructor
  have : ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0} :=
    ⟨fun e h => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro F _ _
  let i := algebraMap K F
  apply ObjectProperty.prop_of_iso _ (Y.isPullback_bc i).isoPullback
  have := prop_bc @IsOpenImmersion (puncturedOpen x).ι inferInstance i
  have : Nonempty (Y.bc i).scheme.left := by
    let j := algebraMap F (AlgebraicClosure F)
    obtain ⟨z,h⟩ := exists_ne (X.bcPoint (j.comp i) x)
    let a : (Y.bc i).pt j := ⟨z,(puncturedOpen_field x (i := j.comp i) z).mpr h⟩
    exact ⟨(Y.bc i).support a⟩
  exact isIntegral_of_isOpenImmersion ((puncturedOpen x).ι.bc i).scheme.left

instance (x : X.pts K) : (puncturedOpen x).obj.IsAffineCurve where
  affine := by
    have := (OpenSub.isAffineOpen_opens (puncturedOpen x)).mp
      ((pointLine_ample x).isAffineOpen _)
    infer_instance
  smoothDim := smooth_dim_etale (puncturedOpen x).ι
  connected := by
    have := puncturedOpen_geom x
    exact GS.geomConn_of_geomInt _

end Sch

namespace EC

theorem exists_punctured_impl (E : EC K) :
    ∃ (X : Sch K) (j : X ⟶ E.space),
      X.IsAffineCurve ∧ IsOpenImmersion j.scheme.left ∧
      ∀ {L : Type} [Field L] (i : K →+* L),
        Set.range (j.app i) = {x : E.pt i | x ≠ 0} := by
  let o : E.toGS.pts K := 0
  refine ⟨_, (Sch.puncturedOpen (X := E.space) o).ι, inferInstance, inferInstance, ?_⟩
  intro L _ i
  have h (x : E.pt i) :
      (Sch.puncturedOpen (X := E.space) o).contains x ↔ x ≠ 0 := by
    rw [Sch.puncturedOpen_field]
    change x ≠ E.toGS.map i rfl (0 : E.toGS.pts K) ↔ _
    rw [map_zero]
  ext x
  exact ⟨by rintro ⟨a,rfl⟩; exact (h _).mp a.property, fun k => ⟨⟨x,(h _).mpr k⟩,rfl⟩⟩

end EC
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
