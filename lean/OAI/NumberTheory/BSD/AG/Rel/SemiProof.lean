module
public import OAI.NumberTheory.BSD.AG.Rel.Semi
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Rel.SurfaceRR
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
public import OAI.NumberTheory.BSD.AG.End.Isogeny
import OAI.NumberTheory.BSD.AG.Rel.SemiGen
import OAI.NumberTheory.BSD.AG.Rel.FLF
import OAI.NumberTheory.BSD.AG.QC.Trace

/-!
# Trace for generation on the auxiliary surface
-/

namespace OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc
open AG
open scoped AuxFast

variable [Curve.GeometryAPI] [Curve.IsogenyAPI]

theorem hasTrace : Trace := by
  intro n hn E s
  have := Good.qcs (X := surf) inferInstance
  obtain ⟨t,ht,e⟩ := Hom.FLF.trace (flf_pow (Fin 2) hn.ne') E s.property
  refine ⟨⟨t,ht⟩, ?_⟩
  intro y ι _ x card inj hx
  funext j
  rw [Finset.sum_apply]
  exact e Kalg (surf.val y) (fun i => surf.val (x i))
    (by simpa using card) (fun _ _ h => inj (congrArg Prod.snd h))
    (fun i => Prod.ext rfl (hx i)) j

public theorem witness [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.CubeAPI]
    [CurveRR] [SurfaceRR] : SemiAPI :=
  api hasTrace

end OAI.NumberTheory.BSD.C11.AuxGeom.SemiCalc
