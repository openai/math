module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Daylight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Multi
public import OAI.NumberTheory.Langlands.LMS.RailPull

/-!
# A single atlas niche at squared multiplier `k*w`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


variable {K : LabelKit} {S : Script finiteKit} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C} {F : SGFun K.groupoid (Row.core C)}

@[implicit_reducible] def Casting.niche (P : Casting (S.multi R) p T F) (w : PosReal) :
    Casting S p T ((R w).sg.seq F) where
  anchor A := P.anchor (R w A)
  sample i := P.sample (w, i)
  shot i := P.shot (w, i)

variable {P : Casting (S.multi R) p T F}
variable {rK : Lab K → ℝ} {k : ℝ} {w : PosReal} {r : Lab finiteKit → ℝ}

lemma Casting.niche_eval {A} (x : S.T p A) :
    (P.niche w).play.eval x = (P.play.slot w).eval x := by
  induction x with
  | anchor | sample | shot => rfl
  | push _ _ h => rw [Play.eval, Play.eval, h]; rfl
  | tens x y h k =>
    rw [Play.eval, Play.eval, h, k]
    apply LMS.act_trans

lemma Casting.GoodAt.niche {c} (g : P.GoodAt rK k c) (hr : ∀ A, rK (R w A) = w * r A) :
    (P.niche w).GoodAt r (k * w) c := by
  intro _ x y _ h
  rw [Casting.niche_eval,Casting.niche_eval]
  exact (Play.GoodAt.slot g w hr) h


lemma Daylight.niche (g : Daylight P rK k) (hr : ∀ A, rK (R w A) = w * r A) :
    Daylight (P.niche w) r (k * w) := by
  refine ⟨g.good.niche hr, g.rail.pull _, fun A => ?_, fun i a b => ?_⟩
  · rw [mul_assoc, ← hr]
    exact g.speed _
  · rw [mul_assoc k w.val (S.shots.mass i)]
    exact g.shot (w,i) a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

