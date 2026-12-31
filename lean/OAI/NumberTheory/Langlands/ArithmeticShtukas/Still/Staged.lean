module

public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Red
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film

/-! Compatibility of the base sample with evaluated readings. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Still

open CategoryTheory.Langlands

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {v : R.Place}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {F : TFun R.N (FB C)}

def Staged {S : R.wires.Sub} (s : Still S.sys F) (e : v.Eval) : Prop :=
  ∀ {V : R.N → Type} {I : Type} {X} (d : ℝ) (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.sys.pred Y) (age : I → ℝ),
    rk (t.read (S := (F.toAF.seq (win d)).rankPP.toRawPP)
      (fun i => s.cut d (x i)) (fun i => (tau (age i) _).range)) =
    e.trialLen v.canSpec d R.nIncl t (fun i => S.incl (x i)) age

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Still
