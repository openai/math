module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SplitTune
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Interlace

/-! Pair property and AJ interface. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}

abbrev Choir (d : Donor T.K) := (T.atLevel d.joined).sys

abbrev hall (d : Donor T.K) : (Choir d).Emb B.R.wires :=
  T.D.sub.incl.comp (T.atLevel d.joined).incl

def Tone (w : Gig d F) : SlotPair B :=
  fun c _ u v =>
    ∃ x y, hall d x = u ∧ hall d y = v ∧
      w.check.Has x ∧ w.check.Has y ∧ w.check.Crosses c y x

def Resonant (w : Gig d F) : Prop :=
  ∀ A : Tape B.P (1/50), A.Valid → A.Full → A.uses = Set.univ → A.mult = 1 →
    Tunes w.Tone A

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
