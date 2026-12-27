module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Force
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Crossings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Handle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphResonance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Singing paths: a perfect pairing for the curve cord; nonzero maps on loop modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

namespace Whole

open Function Cord Sing
local notation "b" => arch (placeQ ())

section
variable (X : QP ℚ) (p : X.Proj) (h : X.Dim 1)

include h
private theorem pairing :
    X.cordOne.PairQ X.cordOne (tate meshQ (-1))
      (slicePair (X.pd p b ℚ) 1 1) := by
  have hp : X.cordQ.PairQ X.cordQ (tate meshQ (-1)) (X.pd p b ℚ) :=
    (X.cord_bCup placeQ).compr₂ (X.cord_trace placeQ p h)
  have i := (X.cordKit placeQ).incl 1
  exact hp.compl₁₂ i i

include p in
theorem cancel :
    ∃ f, X.cordOne.dual.HomQ (X.cordOne.twist 1) f ∧ Bijective f := by
  have hp := ((pairing X p h).twistLeft 1).compr₂
    (Over.twist_cancel (unit meshQ) (-1) 1 rfl)
  have hc : (X.cordOne.twist 1).HomQ X.cordOne.dual
      (slicePair (X.pd p b ℚ) 1 1) := hp.curry
  let e := LinearEquiv.ofBijective _ (X.pd_slice_perfect p h b ℚ (i:=1) (j:=1) rfl).bijective_left
  have ov : (X.cordOne.twist 1).Over X.cordOne.dual (fun _ => e) := hc
  exact ⟨_,ov.symm,e.symm.bijective⟩

end

theorem mkSings (H : Cord meshQ) {C : QP ℚ} [C.AffCurve] (x : C.Seat) {u}
    (hu : C.cordOne.dual.HomQ H u) (onto : Surjective u) :
    Sings H 1 False := by
  let v := head (x.tip b) (d:=1) le_rfl
  let f := u ∘ₗ v
  have hf : (C.pathQ 1 x x).HomQ H f := hu.comp (C.path_head placeQ x le_rfl).curry
  refine ⟨C, inferInstance, x, x, False.elim, f, hf, fun z s => ?_⟩
  obtain ⟨d, rfl⟩ := onto z
  obtain ⟨r,e⟩ := (C.exact_head b (x.tip b) (d:=1) le_rfl).1 (s,d)
  have : v r = d := congrArg Prod.snd e
  subst d
  exact ⟨r,rfl,congrArg Prod.fst e⟩

section
open AlgebraicGeometry
variable (E : EC ℚ)
-- The chart remains geometrically integral
-- (argument as in OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl).
private theorem geom {C X : QP ℚ} (j : C ⟶ X)
    [IsOpenImmersion j.hom.scheme.left] [GeometricallyIntegral X.space.scheme.hom]
    (x : C.Seat) :
    GeometricallyConnected C.space.scheme.hom := by
  suffices GeometricallyIntegral C.space.scheme.hom from GS.geomConn_of_geomInt _
  have : ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0} :=
    ⟨fun e _ => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
  constructor
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  let φ := algebraMap ℚ L
  refine ObjectProperty.prop_of_iso _ (C.space.isPullback_bc φ).isoPullback ?_
  have : Nonempty (C.bc φ).space.scheme.left :=
    ⟨(C.bc φ).space.support (f := .id L) ((x.bc φ).hom.app (.id L) ())⟩
  have : AlgebraicGeometry.IsIntegral (X.bc φ).space.scheme.left :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (X.space.isPullback_bc φ)
  have := j.prop_bc @IsOpenImmersion inferInstance φ
  exact isIntegral_of_isOpenImmersion (j.bc φ).hom.scheme.left

theorem sings_E :
    Sings (E.qp.cordOne.twist 1) 1 False := by
  let o : E.qp.space.pt (.id ℚ) := (0 : E.pt (.id ℚ))
  obtain ⟨c,h⟩ := E.qp.space.exists_affChart_contains o
  let C := E.qp.chart c
  let j : C ⟶ E.qp := E.qp.chartι c
  obtain ⟨a,-⟩ := (c.contains_iff_range o).mp h
  let x := C.seat a
  have : GeometricallyIntegral E.qp.space.scheme.hom :=
    inferInstanceAs (GeometricallyIntegral E.scheme.hom)
  have : C.AffCurve := ⟨inferInstance,E.qp_dim.of_etale j,geom j x⟩
  have : ConnectedSpace (E.qp.space.pt b) := E.toGS.connected_pt b
  have : Nonempty (C.space.pt b) := ⟨x.tip b⟩
  have := j.dominant_of_preconnected_pt b
  obtain ⟨f,hf,bf⟩ := cancel E.qp E.qp_proj E.qp_dim
  let g := (bPull (j.pt b).hom.continuous ℚ).sliceQ 1
  have hg : E.qp.cordOne.HomQ C.cordOne g := j.cord_bPull_slice placeQ 1
  refine mkSings _ x (u:=f ∘ₗ g.dualMap) (hf.comp hg.dualMap) ?_
  refine bf.surjective.comp (LinearMap.dualMap_surjective_of_injective ?_)
  exact j.injective_H_one_of_dense_open b E.qp_dim ℚ

theorem sings_tate : Sings (tate meshQ 1) 1 False := by
  let C := QP.gm ℚ
  have : C.AffCurve := ⟨inferInstance,QP.gm_dim ℚ,
    inferInstanceAs (GeometricallyConnected (GS.Gm ℚ).scheme.hom)⟩
  let x := C.seat (0 : (GS.Gm ℚ).pt (.id ℚ))
  let e : ℚ ≃ₗ[ℚ] C.cordOne.space := (QP.gmMark b).windingIso ℚ
  have w : (unit meshQ).HomQ (C.cordOne.twist 1) e.toLinearMap :=
    ((QP.cord_gm_winding placeQ).twist 1).comp (Over.twist_cancel _ _ _ rfl).symm
  let f : C.cordOne.dual.space →ₗ[ℚ] ℚ := LinearMap.flip LinearMap.id (e 1)
  have hf : C.cordOne.dual.HomQ (tate meshQ 1) f :=
    ((pair_eval C.cordOne (unit meshQ)).twistRight 1).flip.left
      (w.fixed (fixed_const _ (1 : ℚ)))
  refine mkSings _ x hf ?_
  intro (r : ℚ)
  refine ⟨r • e.symm.toLinearMap,?_⟩
  change r * e.symm (e 1) = r
  rw [LinearEquiv.symm_apply_apply,mul_one]

end
end Whole

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
