module

public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Play.Rel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting.ActingEval
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Reading measurements in a sky -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid

open EN Meters

variable {K : LabelKit} {B : Base} {N : Sky K B.R} {S : Script K} {M : Screen B N S}
  {E : Set Nat.Primes} {r : Lab K → ℝ} {m : ℝ} {p : Nat.Primes}

theorem mono (h : M.Valid E r m) {D} (hD : D ⊆ E) : M.Valid D r m where
  pos := h.pos
  rate_eq := h.rate_eq
  reg hp := h.reg (hD hp)
  height := h.height
  correct hp := h.correct (hD hp)

theorem shot_finite (h : M.Valid E r m) (i) : N.height (M.shot i) < ⊤ := by
  obtain ⟨b,hb⟩ := S.shots.nonempty i
  exact (h.height i b hb).trans_lt (EReal.coe_lt_top _)

theorem goodAt_eval (h : M.Valid E r m) (hp : p ∈ E) (ω : (B.prime p).Eval)
    {c : Condition} (hc : c.holds (B.sectors ω)) :
    (M.eval ω).GoodAt r m c :=
  ((M.eval ω).stage.correct_iff ..).mp (h.correct hp ω) c hc

theorem good_eval (h : M.Valid E r m) (hp : p ∈ E) (ω : (B.prime p).Eval) :
    (M.eval ω).GoodAt r m .always :=
  h.goodAt_eval hp ω trivial

private theorem rate_solar {G H : Geo K} (R : Solar G H) (A) :
    H.rate A = G.rate A := by
  have e (t) := congrArg (· ^ 2) (R.norm (warm (0 : State G A) t))
  simp only [R.map_warm, dist_warm_zero_sq] at e
  linarith [e 1, e (-1), e 0]

theorem rate_loc (h : M.Valid E r m) (v A) :
    (N.loc v).rate A = m * r A :=
  (rate_solar (N.sun v) A).trans (h.rate_eq A)

theorem rate_fiber (h : M.Valid E r m) {v : B.R.Place} (ω : v.Eval) (A) :
    (N.fiber ω).rate A = m * r A :=
  (rate_solar (N.fiberSun ω) A).trans (h.rate_eq A)

variable [N.Good]

theorem prime_rel (h : M.Valid E r m) (hp : p ∈ E) :
    (M.prime p).stage.Rel (Play.pi (fun ω : (B.prime p).Eval => (M.eval ω).stage))
      (fun _ x y => N.reg x ∧ ∀ ω, N.eval ω x = y ω) :=
  Acting.rel_eval (N.evalGood _) (fun i => ⟨h.reg hp i, fun _ => rfl⟩)
    (fun _ _ => ⟨Good.reg_sun .., fun _ => Good.eval_sun ..⟩)

theorem goodAt_prime (h : M.Valid E r m) (hp : p ∈ E)
    {c : Condition} (hc : ∀ ω : (B.prime p).Eval, c.holds (B.sectors ω)) :
    (M.prime p).GoodAt r m c :=
  Acting.goodAt_of_eval (N.evalGood _) (h.prime_rel hp) (fun ω => h.goodAt_eval hp ω (hc ω))

theorem good_prime (h : M.Valid E r m) (hp : p ∈ E) : (M.prime p).GoodAt r m .always :=
  h.goodAt_prime hp (fun _ => trivial)

theorem shot_norm (h : M.Valid E r m) (he : E.Nonempty) (i) :
    dist (M.shot i) 0 ^ 2 = m * S.shots.mass i := by
  obtain ⟨p,hp⟩ := he
  simpa [prime, Solar.norm] using ((h.good_prime hp).shot i 1).1

private theorem lon_solar {G H : Geo K} (R : Solar G H) {A} (x : State G A) :
    lon (R x) = lon x := by
  have e (t) := congrArg (· ^ 2) (R.norm (warm x t))
  simp only [R.map_warm, dist_warm_zero_sq] at e
  linarith [e 1, e (-1)]

theorem shot_lon (h : M.Valid E r m) (he : E.Nonempty) (i) :
    lon (M.shot i) = m * S.shots.mass i := by
  obtain ⟨p,hp⟩ := he
  simpa [prime, lon_solar] using ((h.good_prime hp).shot i 1).2.1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
