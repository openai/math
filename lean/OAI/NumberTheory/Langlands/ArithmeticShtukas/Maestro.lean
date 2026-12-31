module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cantata.Virtuoso
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Refrain
public import OAI.NumberTheory.Langlands.WireTransverse

/-!
# Building the pod

From the disk theorem, make the Gaussian polynomial apparatus.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open FundamentalCurve Cyc
open scoped Ac

def RungFaithful {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
    (d : Donor T.K) : Prop :=
  ∀ (n : ℕ) (g : T.K), g ∈ d.good →
    (∀ ⦃X⦄ ⦃x : T.D.sub.sys.pred X⦄, (T.atLevel (d.rung n)).mem x →
      T.D.action.act (1,g) x = x) → g ∈ d.rung n

class Maestro : Prop where
  make {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
    [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}] [Wires.ExtensionKit.{0,0}]
    {A : Cloud} [A.Central] {G : TFun B.R.N A.N} {F : TFun A.N (FB C)}
    {d : Donor T.K} {f : Cantata d (G.seq F)} {s} (L : Low.Dock A F) :
    Chorus d s f → UniversalTransverse T.D.sub.sys.mass →
    (∃ g, Jensen.On (FB.system C) (punct d.p) g ∧ f.Refrain (punct d.p) g) →
    (∀ a, ∃ h ∈ d.good, d.chi h = a) → RungFaithful d → f.Virtuoso L

end OAI.NumberTheory.Langlands.ArithmeticShtukas
