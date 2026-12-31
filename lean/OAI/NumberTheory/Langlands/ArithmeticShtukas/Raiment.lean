module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata.Virtuoso
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rhythm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Still.Staged
public import OAI.NumberTheory.Langlands.Evaluators
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.Star
public import OAI.CategoryTheory.Langlands.WindowTensor

/-!
# Raiment

Statement kit for building a tiltable unary slot sequence from
a donor film. Meant to go from the geometric inputs (tape and atlas)
through the untilted seed to the raised slot kit.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open FundamentalCurve

class Raiment [GenericKit.{0}] : Prop where
  slots [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
      {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [LocalCore C]
      [Subsingleton (Eval C)]
      [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
      [StarTensor C] [WindowTensor C]
      {A : Cloud} [A.Central]
      {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
      (d : Donor T.K)
      (s : Still T.D.sub.sys (G.seq F))
      (f : Cantata d (G.seq F))
      (L : Low.Dock A F)
      (v : f.Virtuoso L)
      (chorus : Chorus d s f)
      (staged : s.Staged d.eval)
      (rhythm : ∀ (a : T.Atlas) [a.Valid] [a.Unit], Rhythm d f a) :
    ∃ (I : Type) (U : UFrame I), U.CI ∧ (f.guitar v.toFingered).pod.HasSlots U

end OAI.NumberTheory.Langlands.ArithmeticShtukas
