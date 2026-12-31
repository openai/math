module

public import OAI.NumberTheory.Langlands.EN.PrintWorld.WorldPrint
public import OAI.NumberTheory.Langlands.EN.Print.PrintPull
public import OAI.NumberTheory.Langlands.EN.PullWorld

/-! # Pullbacks of print worlds along repetitions -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.EN.PrintWorld

variable {K L : LabelKit} {V : Type} {C : Ac} [Tensor C] [Rows C]
variable {W : World K V} {D : LMS.ArithSetup C V} {F : SGFun K.groupoid (Row.core C)} {t}
  (P : PrintWorld W D F t)

def pull (R : KitFun L K) : PrintWorld (W.pull R) D (R.sg.seq F) t where
  gen := P.gen.pull R
  loc v := (P.loc v).pull R

variable {R : KitFun L K} {A : Lab L}

theorem site_pull (p) (x : State ((W.pull R).geo p) A) :
    (P.pull R).site p x = P.site p (repeatedAt p x) := by cases p <;> rfl

theorem refs_pull {S : RefSpec V} (z : (W.pull R).Refs S A) :
    (P.pull R).refs z = P.refs (fun i => repeatedAt _ (z i)) :=
  funext fun i => P.site_pull _ (z i)

variable {P}

theorem OK.pull (h : P.OK) (R : KitFun L K) : (P.pull R).OK where
  neutral A := h.neutral (R A)
  wt := h.wt
  height x := h.height (repeated x)
  sun v _ x := h.sun v (repeated x)

theorem MapsMin.pull (h : P.MapsMin) (R : KitFun L K) : (P.pull R).MapsMin := by
  intro S hs A z
  change P.gen (repeated _) = _
  rw [repeated_minimizer, P.refs_pull]
  exact h hs _

end OAI.NumberTheory.Langlands.EN.PrintWorld
