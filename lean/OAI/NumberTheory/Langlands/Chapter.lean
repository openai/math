module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Drifts
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionBasic
import OAI.NumberTheory.Langlands.WireSys.Sub.CompleteLift
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Benefits

/-!
# Horizontal categories: combined conclusions

On regular systems. The completed horizontal category also has a
realization in case of form-completeness of the ambient arithmetic.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]
  (D : R.wires.SubRightAct (TimeGroup G))

/-- Chapter of horizontal categories associated to a system.

There are uncompleted and completed categories (models). Each carries
the translation action. Whenever the realization is claimed,
there's a realized model (valid resolution), the chosen `horiz`.
All realized models have the good coherent arithmetic with convolution. -/
structure Chapter : Prop where
  exists_model (c : Bool) : ∃ H, D.sub.Describes c H
  action {c} {H} : D.sub.Describes c H → ∃ r, D.Drifts H r
  valid (c : Bool) : (c = true → R.FormComplete) → (D.sub.horiz c).Valid c
  realized {c} {H : D.sub.arithModel.Resolution} :
    H.Valid c → H.Good c ∧ H.R.Compatible
  chosen (c : Bool) : (c = true → R.FormComplete) →
    D.Drifts (D.sub.horiz c).toArithModel (D.translate c)

end OAI.NumberTheory.Langlands.WireSys.SubRightAct

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- General horizontal category result. See other files for the lift
and coherence calculus, interval dictionary, and naturality. -/
class ChapterAPI : Prop where
  chapter {R : Arith} [R.Compatible] {G : Type} [Group G]
      (D : R.wires.SubRightAct (TimeGroup G)) :
    D.sub.Regular → D.ScalesDegree → D.Chapter

theorem chapterAPI_of_apis [Resolutions] [RegularResolutionAPI] [ReflectionAPI]
    [BasedLifts] [BasedTestAPI] [BasedUniqueAPI] [HaveFormCompletion] :
    ChapterAPI where
  chapter D hd hs := {
    exists_model := D.sub.exists_describes
    action := fun v => hs.exists_drifts v
    valid := fun c hc => D.sub.horiz_valid c hc
    realized := fun v => ⟨hd.good v, (hd.good v).compatible⟩
    chosen := fun c hc => (hs.translate (D.sub.horiz_valid c hc)).drifts }

end OAI.NumberTheory.Langlands.FundamentalCurve
