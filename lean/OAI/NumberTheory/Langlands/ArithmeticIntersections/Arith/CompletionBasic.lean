module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id

/-!
# Arithmetic with completed forms

Paper 1, `amb:completion`. Completion data consists of another arithmetic over
the same generics with an arithmetic map over identity. The validity predicate
says all cut degrees persist, old forms are dense and the new form spaces are
complete.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith)

structure FormCompletion where
  over : R.toGen.Over
  inclusion : MapOver R over.toArith (.id _)

namespace FormCompletion

variable {R} (Q : R.FormCompletion)

/-- New arithmetic. -/
abbrev S : Arith := Q.over.toArith

/-- Arithmetic inclusion, over identity on generics. -/
abbrev incl : Map R Q.S := Q.inclusion.map

/-- Take a form into the completion. -/
@[expose]
def form {X : R.G} (L : Form X) : Form (R := Q.S) X := Q.incl.form L

structure Valid : Prop where
  cutExact : Q.incl.CutExact
  dense (X : R.G) : DenseRange (Q.form (X := X))
  complete : Q.S.FormComplete

instance : Nonempty R.FormCompletion :=
  ⟨⟨R.over, (Map.id R).over⟩⟩

end FormCompletion

/-- A chosen completion (valid when possible). -/
def formCompletion : R.FormCompletion :=
  Classical.epsilon FormCompletion.Valid

theorem valid_formCompletion_of_exists (h : ∃ Q : R.FormCompletion, Q.Valid) :
    R.formCompletion.Valid :=
  Classical.epsilon_spec h

/-- Basic completion theorem. -/
class HaveFormCompletion : Prop where
  valid (R : Arith) : R.formCompletion.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
