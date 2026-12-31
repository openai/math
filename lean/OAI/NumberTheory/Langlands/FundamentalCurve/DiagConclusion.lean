module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ClockArc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SoundDiag.FlatConclusion
import all OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SoundDiag.FlatConclusion -- unfold SoundDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcCov

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

variable [Clock.Tracks.Excesses]

theorem diag_result (T : Tower B) [T.Valid] [SecondCountableTopology T.K] (hi : i ≠ y) :
    T.DiagLaws y i where
  toCalendar := (T.clock_tracks hi).calendar
  val_act v z := ((T.clock_tracks hi).warp_act v z).val
  val_reindex g z s _ _ _ t x a := by
    have e := ((T.clock_tracks hi).warp_reindex g
      (T.clock_tracks (g.injective.ne hi)) z).val s t x a
    simp only [one_mul] at e
    exact e
  residue_act v z := (T.clock_tracks hi).res_act v z
  residue_reindex g z := (T.clock_tracks hi).res_reindex g (T.clock_tracks (g.injective.ne hi)) z
  residue_axis z := (T.clock_tracks hi).res_axis z
  lights := (T.clock_tracks hi).lights

theorem Atlas.diag_result (A : T.Atlas) [A.Valid] (hi : i ≠ y) :
    A.DiagArcLaws y i where
  toJetArc := ((T.clock_tracks hi).touch A 1).valid
  shows := (T.clock_tracks hi).shows A
  const hf := ((T.clock_tracks hi).touch A 1).mem_cross hf
  residue_jet hf _ x z := ((T.clock_tracks hi).touch A z).cross_jet hf x
  residue_gCut hab hb _ x z := ((T.clock_tracks hi).touch A z).cross_gCut hab hb x
  residue_capsule hab hb _ x z := ((T.clock_tracks hi).touch A z).cross_capsule hab hb x
  axis hf _ x := (((T.clock_tracks hi).touch A 1).valid.via_unary hf x).symm.trans
    ((A.axisUnary_result i).jet hf x)
  reindex g _ _ hf _ x := (((T.clock_tracks hi).touch A 1).valid.via_reindex g
    ((T.clock_tracks (g.injective.ne hi)).touch A 1).valid hf x).symm
  act hv _ _ hf _ x := ((T.clock_tracks hi).touch A 1).valid.via_act hf x hv

theorem Atlas.sound_diag (A : T.Atlas) [A.Valid] (y : J) : A.SoundDiag y :=
  fun _ hi z d => (T.clock_tracks hi).sound A z d

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable [SurveyCore] [Tower.Clock.Tracks.Excesses]

theorem HaveDiagLength.make : HaveDiagLength where
  toHaveVertical := HaveVertical.make
  diagLaws T _ _ := T.diag_result
  diagArcLaws A _ := A.diag_result

attribute [local instance] HaveDiagLength.make

theorem HaveDiagFlat.make : HaveDiagFlat where
  toHaveDiagLength := HaveDiagLength.make
  diagFormulas A _ := (A.sound_diag _).formulas
  diagFlatDense T _ _ _ _ y := by
    obtain ⟨A,_,_⟩ := HaveAtlas.valid T
    exact (A.sound_diag y).dense
  diagLadders T _ _ _ _ y := by
    obtain ⟨A,_,_⟩ := HaveAtlas.valid T
    exact (A.sound_diag y).ladders

end OAI.NumberTheory.Langlands.FundamentalCurve
