module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.DeskGrade
public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.VerticalMore
import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.ActiveRead.SolidProof

/-! # Assembly of series -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal



variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveWindowCore] [HaveVertical]
    [BasedUniqueAPI] [BasedLiftAPI false] [BasedTestAPI]

public theorem make_series
    (A : T.Atlas) [A.Valid] [A.Unit] (q : LieQuotient T.K)
    {S : Scene y (Level.lie (T := T) q) .bare} (hs : S.Good)
    (l : Lamp S) :
    Nonempty (Series A S) := by
  have G : SeriesInput A S :=
    ⟨hs,ActiveRead.solid A y q,A.verticalLaws y,VerticalMore.make A y _⟩
  let d {w} (a : Date A (Level.lie (T := T) q) w) :=
    ((G.drum a).some.desk G).some
  let i {w} (a) := ((d (w := w) a).pf G l).some
  exact ⟨{
    slot a := (i a).slot
    good a := (i a).good G
    shift p _ _ a b h :=
      ((d a).post_shift (d b) G p h).some.between hs l (i a) (i b)
    grade := fun {w a b} h =>
      (((d b).post_restrict G (d a) h).some.grade h G l (i a) (i b)).some
    rigid := fun _ _ => l.vertical.ext (d _).J.exactC (d _).J.exactC
    shift_grade _ _ _ _ _ _ _ _ _ _ _ :=
      Between.grade l ((i _).good G) .. }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
