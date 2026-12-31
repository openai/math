module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Resonant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Still.Staged
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.HasPP
public import OAI.NumberTheory.Langlands.Evaluators
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireTransverse

/-! Bringing on stage the scalar tools for the atlas. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}
variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {X : B.R.N}

structure Setlist (w : Gig d F) : Prop where
  valid : w.check.Valid
  closed : valid.access.AttainClosed
  transverse : (Choir d).HasTransverse
  indep : (Choir d).Independent
  resonant : w.Resonant
  staged : w.still.Staged d.eval
  quiet {X : B.R.N} (x : B.R.wires.pred X) : B.R.wireDeg x = 0 →
    T.D.sub.mem x ∧ ∀ z, T.D.eval z x = x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
