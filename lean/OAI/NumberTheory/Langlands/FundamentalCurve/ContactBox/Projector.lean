module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glass.GlassProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Strips
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.DriftCompact
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Projection inputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level

class Projector : Prop where
  toHaveMixed : HaveMixed
  toHaveCompactArc : HaveCompactArc
  toLevelSourceAPI : LevelSourceAPI
  toHaveCanSpec : HaveCanSpec
  toEvalRank : EvalRank
  toChamberGrade : ChamberGrade
  toEvalExtreme : EvalExtreme
  toRevalueAPI : LMS.RevalueAPI.{0}
  toDichotomyAPI : LMS.DichotomyAPI.{0}
  convolution : LMS.ConvolutionAPI.{0}

attribute [scoped instance low] Projector.toHaveMixed
  Projector.toHaveCompactArc
  Projector.toLevelSourceAPI
  Projector.toHaveCanSpec
  Projector.toEvalRank
  Projector.toChamberGrade
  Projector.toEvalExtreme
  Projector.toRevalueAPI
  Projector.toDichotomyAPI

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}

omit [Projector] [T.Valid] in
lemma independent : L.unary.Independent := by infer_instance

lemma drift (x : L.CompactPt) : Drift x.read L.constants x.residue := drift_compact x

omit [T.Valid] in
lemma strips (x : L.CompactPt) : Reel.Strips x.read :=
  chamber_strips x.eval _ _

omit [T.Valid] in
lemma glass (x : L.CompactPt) {d} (hd : 0 < d) : HasGlass (x.read d) d :=
  Glass.chamber x.eval hd _ _ Projector.convolution

-- As in PinProof
lemma Shoot.kernel_right (m : Shoot L) (k : ℝ) (w : NNReal) (f : Profile L.K) (z : L.Z) :
    L.D.action.act z ((m.hl k).kernel w f) = (m.hl k).kernel w (f.right z) := by
  apply L.D.sub.incl.injective
  rw [← L.D.eval_incl,(m.hl k).onWires.incl_kernel,(m.hl k).onWires.incl_kernel]
  exact (m.hl k).eval_kernel w.property f z

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
