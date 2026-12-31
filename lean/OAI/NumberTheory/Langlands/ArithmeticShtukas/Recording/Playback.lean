module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Listen

/-! Play back an actual dynamic/static pair on a level. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open CategoryTheory.Langlands
open FundamentalCurve WireSys Cyc

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
variable {L : T.Lock} {d : Donor T.K}

def window (h : d.good ≤ L.H) : L.unary.Emb (T.atLevel d.joined).sys :=
  Sub.inclusion (T.atLevel_anti (d.joined_good.trans h))

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {V : TFun B.R.N (FB C)}

structure Plays (s : Still T.D.sub.sys V) (f : Cantata d V)
    (r : Recording L (V.seq (genT C)).wireSys d.p) : Prop where
  good : d.good ≤ L.H
  F : r.F = d.F
  still : r.still = s.comp L.unarySub.incl
  swing (z : Pt d.p) : r.swing z = (f.view z).comp (window good)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
