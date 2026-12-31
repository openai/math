module

public import OAI.NumberTheory.Langlands.ED.Ensemble
import OAI.NumberTheory.Langlands.ED.Assembly
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.SectionClosure

/-!
# Standard instances

-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

/-- Existence with all required geometry. -/
theorem onModel : OnModel := by
  have := AG.ampleAPI
  have := AG.embeddingAPI
  have := AG.affineLimitLaw
  have := AG.sectionCartierAPI K0
  exact assembly

namespace Standard

scoped instance : Model.GroupReady := onModel.choose
scoped instance : Curve := Model.curve

def ensemble : Ensemble := onModel.choose_spec.some

scoped instance : OriginData := ensemble.orig
scoped instance : CurveLaw := ensemble.curveLaw
scoped instance : LineData := ensemble.lines
scoped instance : Rigid := ensemble.rigid
scoped instance : FiberLaw := ensemble.fiberLaw
scoped instance : Division := ensemble.division
scoped instance : Realize := ensemble.realize
scoped instance : Division.Laws := ensemble.laws
scoped instance : GeometryLaw := ensemble.geometryLaw
scoped instance : FramedLaw := ensemble.framedLaw
scoped instance : MaskLaw := ensemble.maskLaw

theorem torsion : ∃ _ : TorsionData, TorsionLaws := ensemble.torsion

end Standard
end OAI.NumberTheory.Langlands.ED
