module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Resonant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Still.Staged
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rhythm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Refrain
public import OAI.NumberTheory.Langlands.Evaluators
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.WireSys.Buffer

/-! # Generation of horizontal disk -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}

@[expose] def Separates (w : Gig d F) : Prop :=
  ∀ n, ∀ g ∈ d.good,
    (∀ {X} (x : (Choir d).pred X), w.check.Has x → (rung d n).mem x →
      let u := (T.atLevel d.joined).incl x
      T.D.action.act (1,g) u = u) → g ∈ d.rung n

structure Parade (w : Gig d F) : Prop where
  valid : w.check.Valid
  buffer : (Choir d).Buffer
  transverse : (Choir d).HasTransverse
  indep : (Choir d).Independent
  resonant : w.Resonant
  separates : w.Separates
  staged : w.still.Staged d.eval
  quiet {X : B.R.N} (x : B.R.wires.pred X) : B.R.wireDeg x = 0 →
    T.D.sub.mem x ∧ ∀ z, T.D.eval z x = x

structure Encores (w : Gig d F) (a : Cantata d F) : Prop where
  shows : w.check.Shows a
  chorus : Chorus d w.still a
  rhythm (A : T.Atlas) [A.Valid] [A.Unit] : Rhythm d a A
  refrain {U g} : w.watch U g → a.Refrain U g

end

class CurtainAPI : Prop where
  encores {B : Base} [B.Valid] [B.R.NeutralTensor] [LengthComplete B.R.G]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
    [LMS.CompletionTheory.{0}] [Subsingleton (Eval C)]
    {d : Donor T.K} {F : TFun B.R.N (FB C)} [(F.seq (genT C)).wireSys.Attained]
    {w : Gig d F} (h : w.Parade) : ∃ a, w.Encores a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
