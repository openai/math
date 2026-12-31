module

public import OAI.NumberTheory.Langlands.EN.PrintWorld.WorldPrint
import OAI.NumberTheory.Langlands.EN.GoodHeight.InduceHeight
import OAI.NumberTheory.Langlands.EN.WorldLaw.InduceLaw
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-! # World axioms induced via a print -/

public section

namespace OAI.NumberTheory.Langlands.EN.PrintWorld.OK

variable {K : LabelKit} {V : Type} {C : Ac} [Tensor C] [Rows C]
variable {W : World K V} {D : LMS.ArithSetup C V} {F : SGFun K.groupoid (Row.core C)}

theorem site_sun {t} {P : PrintWorld W D F t} (h : P.OK) (p) {A} (x : State W.gen A) :
    D.sunAt p (P.gen x) = P.site p (W.sunAt p x) := by
  cases p with
  | gen => rfl
  | loc v => exact h.sun v x

/-- Inherit world axioms from an arithmetic setup via an isometric print. -/
theorem law [IsCone W.gen] {P : PrintWorld W D F 1} (h : P.OK) (hd : D.Good)
    (ha : ∀ A t, W.height (anchor W.gen A t) = 0) : WorldLaw W := by
  have he {A} (x : State W.gen A) : D.height (P.gen x) = W.height x := (h.height x).trans (by
    change ↑(1:ℝ) * _ = W.height x
    rw [EReal.coe_one, one_mul])
  have := hd.cone
  refine .of_goodHeight W (fun A => ?_) ha ?_ ?_
  · exact (hd.goodHeight (h.neutral A)).induce P.gen.app (fun p => (P.site p).app)
      (P.gen.similar _) (fun p => (P.site p).similar _) (P.gen.map_zero _)
      (fun p => h.site_sun p) h.wt he
  · intro A B e x
    rw [← he, P.gen.map_push, hd.height_act (h.neutral _) (h.neutral _), he]
  · intro A B x y
    have hn := hd.neutral_mul (h.neutral A) (h.neutral B)
    rw [← he, P.gen.map_tens, hd.height_act hn (h.neutral _),
      hd.height_mul (h.neutral _) (h.neutral _), he, he]

end OAI.NumberTheory.Langlands.EN.PrintWorld.OK
