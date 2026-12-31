module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.Portrait
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.PalettesBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Stage
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-! # Interpolation at a prime -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open EN ArithmeticIntersections Arith Meters FundamentalCurve LatticeModifications

class Concerto [GenericKit.{0}] : Prop where
  play [VelocityKit.{0}]
    [HaveSun] {B : Base} [B.Valid] [Full B.R] [SlopeTensor B.R]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    [StarTensor C] [WindowTensor C]
    (d : Donor T.K) [(B.prime d.p).Central]
    (f : Festival B P R) [f.lift.Good] [f.sky.Good] [f.sky.Grouped]
    (s : SkySample (B.prime d.p) C) [(s.projection.seq (genT C)).wireSys.Attained]
    (m : Marking B)
    {w : Mixed.Spindle B.R} {k : Mixed.Flow B w} :
    w.Valid B.pal Set.univ 1 → k.Good P → k.marking P ≤ m →
    f.Ready d.p → (∀ b, (f.screen.slot b).Valid Set.univ Physical.rate b) →
    s.Actual → s.e = d.eval →
    (s.tour m).Valid →
    (∀ {S U}, Guitar S U →
      (f.lift.vocal s).Motions (f.choir s.e) S U ((s.tour m).raw S U)) →
    ∃ t a, s.Portrays t ∧
      Bravo d f s.projection t a (s.tour m).mixer s.e (f.lift.vocal s)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
