module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Cost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.ThetaBC
public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Evaluation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FrameSurj
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Proper
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.ThetaValid
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Joint
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.PiecesProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Framing
import OAI.NumberTheory.Langlands.CurvePlus
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.QC.BaseChangeBasis

/-!
# Canonical elliptic point model and instances

Open scope `Actual`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG ED

attribute [local instance] ampleAPI

variable (k : Type) [Field k]

theorem canonicalPieces : Pieces k := by
  exact pieces k

theorem canonicalProperTest : ProperTest k := by
  exact properTest k

attribute [scoped instance] canonicalPieces canonicalProperTest

variable [Curve] [OriginData] [CurveLaw] [Algebra K0 k]

private theorem baseChanged : BasisBC k :=
  by
    let := CurveLaw.ample.isScheme
    let : QcSepScheme E :=
      ⟨CurveLaw.ample.compact, CurveLaw.proper.separated⟩
    intro M ι b
    obtain ⟨b', h⟩ := QC.exists_basis_baseChange (σ := algebraMap K0 k)
      ((RingHom.flat_algebraMap_iff ..).mpr inferInstance) b
    exact ⟨b', fun x i => by rw [h]; rfl⟩

theorem canonicalValid : Valid k := by
  exact valid (baseChanged k)

theorem canonicalFit : Fit k := by
  exact fit (baseChanged k)

attribute [scoped instance] canonicalValid canonicalFit

theorem canonicalGood : Good k := by
  exact good k Valid.proper

attribute [scoped instance] canonicalGood

theorem canonicalAccess : Points.AccessAPI k := by
  exact access k

theorem canonicalHeight : Points.HeightAPI k := by
  let := jointClass k
  exact heightAPI

attribute [scoped instance] canonicalAccess canonicalHeight

private theorem liftFiber : FiberLift :=
  by
    constructor
    intro A x z hz
    obtain ⟨n, hn, h⟩ := CurveLaw.mul_locally_free z hz
    obtain ⟨B, f, i, sq, hb⟩ := h A x
    exact ⟨B, f, i.app (𝟙 B),
      congrArg (fun g : Spec B ⟶ E => g.app (𝟙 B)) sq.w, n, hn, hb⟩

variable [LineData] [Division] [Realize] [FramedLaw]

omit [CurveLaw] in
theorem canonicalFlatProduct : Framed.FlatProductLaw := by
  exact flatProductLaw

omit [CurveLaw] in
theorem canonicalProduct : Framed.ProductLaw := by
  exact productLaw

variable [Division.Laws]

theorem canonicalSurj : Points.FrameSurj k := by
  let := liftFiber
  exact frameSurj

theorem canonicalPull : Points.FramePull k := by
  exact framePull

attribute [scoped instance] canonicalFlatProduct canonicalProduct canonicalSurj canonicalPull

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
