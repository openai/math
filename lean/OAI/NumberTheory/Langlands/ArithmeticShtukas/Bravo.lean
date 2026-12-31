module

public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rhythm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Still.Staged
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantabile
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Refrain
public import OAI.NumberTheory.Langlands.Soloist
public import OAI.NumberTheory.Langlands.Evaluators
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.WireTransverse

/-! # The disk package -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open EN ArithmeticIntersections Arith Meters FundamentalCurve LatticeModifications

variable [GenericKit.{0}]
variable [HaveSys] {B : Base} [LengthComplete B.R.G] [B.R.NeutralTensor] {T : Tower B}
  {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

/-- Disk credentials at one donor, also transportable to a definitionally different
realization channel `F`. The evaluation argument `e` will usually be `d.eval`. -/
structure Bravo (d : Donor T.K) (f : Festival B P R)
    (F : TFun B.R.N (FB C))
    (t : Still T.D.sub.sys F) (a : Cantata d F) (m : Mixer d.p C)
    (e : (B.prime d.p).Eval) (v : Vocal (f.rep.seq F.core) (f.sky.fiber e)) : Prop where
  chorus : Chorus d t a
  rhythm (A : T.Atlas) [A.Valid] [A.Unit] : Rhythm d a A
  staged : t.Staged d.eval
  mixer : m.Valid
  refrain {U g} : m.watch U g → a.Refrain U g
  cantabile (w : PosReal) :
    Cantabile a ((f.choir e).model w) (fun A => f.rep.wire (R w A))
      (fun x => v.draw (repeated x))
  onto (x) : ∃ g ∈ d.good, d.chi g = x
  transverse : UniversalTransverse T.D.sub.sys.mass
  faithful (n : ℕ) (g : T.K) : g ∈ d.good →
    (∀ ⦃X⦄ ⦃x : T.D.sub.sys.pred X⦄, (T.atLevel (d.rung n)).mem x →
      T.D.action.act (1,g) x = x) → g ∈ d.rung n

end OAI.NumberTheory.Langlands.ArithmeticShtukas
