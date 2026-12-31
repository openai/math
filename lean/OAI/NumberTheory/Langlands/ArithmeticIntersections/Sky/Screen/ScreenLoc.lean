module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting.ActingEval

/-! # Reading measurements on components -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen

open EN Meters

variable {K : LabelKit} {B : Base} {N : Sky K B.R} {S : Script K}
  (M : Screen B N S) {p : Nat.Primes} {v : B.R.Place}

/-- The measurements on a component of prime p. -/
def loc (p) (v : B.R.Place) : Acting S p (State (N.loc v)) where
  sample i := N.res v (M.sample i)
  shot i t := N.sun v (dilate t (M.shot i))

def evalLoc (p) {v : B.R.Place} (ω : v.Eval) : Acting S p (State (N.fiber ω)) where
  sample i := N.eval ω (N.res v (M.sample i))
  shot i t := N.fiberSun ω (dilate t (M.shot i))

variable [N.Grouped]

theorem res_eval (hv : v.SectorOf (B.prime p)) {A} (x : S.T p A) :
    N.res v ((M.prime p).stage.eval x) = (M.loc p v).stage.eval x := by
  have h := N.restricts hv
  have hr : (M.prime p).stage.Rel (M.loc p v).stage (fun _ x y => N.res v x = y) := {
    anchor A t := (h.warm 0 t).trans (congrArg (fun z => warm z t) (h.zero A))
    sample _ := rfl
    shot _ _ := h.sun _
    push e := by rintro _ _ rfl; exact h.push e _
    tens := by rintro _ _ _ _ _ _ rfl rfl; exact h.tens .. }
  exact hr.eval x

namespace Valid

variable {M} [N.Good] {E : Set Nat.Primes} {r : Lab K → ℝ} {m : ℝ}
  (h : M.Valid E r m) (hp : p ∈ E) (hv : v.SectorOf (B.prime p))
include h hp hv

theorem loc_rel :
    (M.loc p v).stage.Rel (Play.pi (fun ω : v.Eval => (M.evalLoc p ω).stage))
      (fun _ x y => N.reg x ∧ ∀ ω, N.eval ω x = y ω) :=
  Acting.rel_eval (N.evalGood _) (fun i => ⟨(N.restricts hv).reg (h.reg hp i), fun _ => rfl⟩)
    (fun _ _ => ⟨Good.reg_sun .., fun _ => Good.eval_sun ..⟩)

theorem goodAt_evalLoc (ω : v.Eval) {c : Condition}
    (hc : c.holds (B.sectors (ω.expand (B.prime p)))) :
    (M.evalLoc p ω).GoodAt r m c := by
  intro A x y r req
  have hx := (h.loc_rel hp hv).eval x
  have hy := (h.loc_rel hp hv).eval y
  have hx' := (h.prime_rel hp).eval x
  have hy' := (h.prime_rel hp).eval y
  simp only [Play.pi_eval] at hx hy hx' hy'
  dsimp only
  rw [← hx.2 ω, ← hy.2 ω, ← M.res_eval hv x, ← M.res_eval hv y,
    (N.restricts hv).eval ω hx'.1 hy'.1, hx'.2 _, hy'.2 _]
  exact h.goodAt_eval hp _ hc req

theorem good_evalLoc (ω : v.Eval) :
    (M.evalLoc p ω).GoodAt r m .always :=
  h.goodAt_evalLoc hp hv ω trivial

theorem goodAt_loc {c : Condition}
    (hc : ∀ ω : v.Eval, c.holds (B.sectors (ω.expand (B.prime p)))) :
    (M.loc p v).GoodAt r m c :=
  Acting.goodAt_of_eval (N.evalGood v) (h.loc_rel hp hv)
    (fun ω => h.goodAt_evalLoc hp hv ω (hc ω))

theorem good_loc : (M.loc p v).GoodAt r m .always :=
  h.goodAt_loc hp hv (fun _ => trivial)

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
