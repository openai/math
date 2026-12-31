module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting
public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting

/-! # Castings from prints -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting

open EN

variable {K : LabelKit} {C : Ac.{0}} [Tensor C] [Rows C]
    {S : Script K} {p : Nat.Primes} {T : LMS C} {F : SGFun K.groupoid (Row.core C)}
    {G : Geo K} (P : Acting S p (State G)) {t} (f : Print G T F t)

noncomputable def cast : Casting S p T F where
  anchor := f.line
  sample i := f (P.sample i)
  shot i r := f (P.shot i r)

theorem eval_cast {A} (x : S.T p A) :
    (P.cast f).play.eval x = f (P.stage.eval x) := by
  induction x with
  | anchor | sample | shot => rfl
  | push e x h => rw [Play.eval,h,Play.eval]; exact (f.map_push e _).symm
  | tens x y hx hy =>
    rw [Play.eval,hx,hy,Play.eval]
    exact (f.map_tens ..).symm

theorem correct_cast (v rate m) :
    (P.cast f).Correct v rate (t.val*m) ↔ P.stage.Correct (fun _ => dist) v rate m := by
  simp only [Casting.Correct,Play.Correct,eval_cast,f.dist_sq,mul_assoc,
    mul_right_inj' t.property.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting
