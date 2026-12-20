module

public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Rel.Pic
public import OAI.NumberTheory.BSD.C12.Amp.Quad

/-! # Quadratic theta pullbacks -/

public section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)

theorem isQuad_θ [CubeAPI] (E : Geo) (X : Space) :
    IsQuad (fun x : Hom X (Curve E) => Pic.cl ((θ E).pull x)) where
  neg x := Pic.cl_eq.mpr (CubeAPI.even x)
  cube x y z := by
    simp only [← map_add]
    exact Pic.cl_eq.mpr (CubeAPI.cube x y z)

end OAI.NumberTheory.BSD.AG.Curve
