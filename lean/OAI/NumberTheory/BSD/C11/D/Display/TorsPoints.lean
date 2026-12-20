module

public import OAI.NumberTheory.BSD.AG.Rel.Shape
public import OAI.NumberTheory.BSD.AG.Metric.PointAPI
import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Identification of auxiliary torsion with torsion points

Fill Shape's API by uniformization in the curve space and algebraicity of
torsion.
-/

namespace OAI.NumberTheory.BSD.C11.Tors
open AG ShaFiniteness

public theorem fillPtAPI [Curve.PtAPI] : PtAPI := by
  let e := Curve.ofDefined auxCurve alg
  have he : Function.Bijective e := Curve.ofDefined_bijective _ _
  let i := toPt.codRestrict (Algebraic auxCurve) fun t =>
    algebraic_of_tors _ t.property
  have hi : Function.Injective i :=
    fun _ _ h => toPt_injective (congrArg (Algebraic auxCurve).subtype h)
  have hei : Function.Injective (e.comp i) := he.injective.comp hi
  apply ptAPI
  refine ⟨e.comp i, hei, fun x => ?_⟩
  constructor
  · rintro ⟨t,rfl⟩
    exact hei.isOfFinAddOrder_iff.mpr (isOfFinAddOrder t)
  · obtain ⟨P,rfl⟩ := he.surjective x
    intro h
    have hv : Function.Injective (Algebraic auxCurve).subtype := Subtype.val_injective
    exact ⟨⟨P.val, hv.isOfFinAddOrder_iff.mpr (he.injective.isOfFinAddOrder_iff.mp h)⟩, rfl⟩

end OAI.NumberTheory.BSD.C11.Tors
