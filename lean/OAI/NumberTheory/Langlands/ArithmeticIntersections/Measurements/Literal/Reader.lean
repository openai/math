module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Tag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe

/-!
# Reading a literal matrix as a probe
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter

variable {s : Scale} {F N L : Type}

/-- Entry data indexed by labels and tags. -/
abbrev Entries (F L : Type) (A B : Bundle s) (T : Tag N) :=
  L → T.Val → Block F A B

structure Valid [CommRing F] (p : Budget s F) (A B : Bundle s) (T : Tag N)
    (f : Entries F L A B T) : Prop where
  grade : A.grade = B.grade
  runs : ∀ l t, Runs p A B (f l t)

/-- A price reader; meaningful on valid inputs. -/
structure Reader (s : Scale) (F N : Type) (D : ProbeData.{1}) where
  read {L : Type} [Finite L] (A B : Bundle s) (T : Tag N)
    (f : Entries F L A B T) : Probe D L

namespace Reader

variable {D : ProbeData.{1}}
variable (r : Reader s F N D)

def price (A B : Bundle s) (T : Tag N) (f : T.Val → Block F A B) : EReal :=
  (r.read A B T (fun _ : Unit => f)).price

def cost (A B : Bundle s) (f : Block F A B) : EReal :=
  r.price A B .one (fun _ => f)

variable [CommRing F]

open Classical in
def wire (X : Space s) (t u : ℝ) (c d : Scores X) : EReal :=
  r.cost (.leaf X t c) (.leaf X u d) (fun _ b a => if b = a then 1 else 0)

open Classical in
def ticket [Finite L] {I : Type} [Finite I] (x : Book N) (f : L → I) (s : I → ℝ) :
    Probe D L :=
  r.read .one .one (.single x s) (fun l i _ _ _ => if f l = i then 1 else 0)

def record [Finite L] {I : Type} [Finite I] (x : Book N) (f : L → I) : Probe D L :=
  r.ticket x f 0

end Reader

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
