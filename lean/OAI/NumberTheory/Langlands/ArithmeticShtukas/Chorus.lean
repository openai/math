module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Warm
public import OAI.NumberTheory.Langlands.Donor.Cyclo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AtLevel

/-!
# Disk interpolation over horizontal wires
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open FundamentalCurve Cyc

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]

/-- Disk interpolation at a donor, defined on the joined system. -/
abbrev Cantata (d : Donor T.K) (F : TFun B.R.N (FB C)) :=
  Film d.p (T.atLevel d.joined).sys F

/-- All base samples and cyclotomic covariance, and the jump rule at good levels. -/
structure Chorus (d : Donor T.K) {F : TFun B.R.N (FB C)}
    (s : Still T.D.sub.sys F) (f : Cantata d F) : Prop where
  law : f.Law
  warm : f.Warm
  sample {X} (k : ℤ) (x : (T.atLevel d.joined).sys.pred X) :
    f.genCut (base d.p k) x =
      s.genCut (T.D.action.act (d.F ^ k) ((T.atLevel d.joined).incl x))
  spin {X} {z} : Good z → ∀ g ∈ d.good, ∀ x : (T.atLevel d.joined).sys.pred X,
    f.genCut (pow (d.chi g) z) x = f.genCut z ((T.atLevelAct d.joined).act (1,g⁻¹) x)
  jump {X} (x : (T.atLevel d.joined).sys.pred X) :
    (T.atLevel d.good).mem ((T.atLevel d.joined).incl x) → f.Jump x

end OAI.NumberTheory.Langlands.ArithmeticShtukas
