module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script

/-! # Relations on interpretations of meter scripts -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Play

open Lab

variable {K : LabelKit} {S : Script K} {p : Nat.Primes} {X Y : Lab K → Type}

structure Rel (P : Play S p X) (Q : Play S p Y)
    (r : ∀ A, X A → Y A → Prop) : Prop where
  anchor (A t) : r _ (P.anchor A t) (Q.anchor A t)
  sample (i) : r _ (P.sample i) (Q.sample i)
  shot (i h) : r _ (P.shot i h) (Q.shot i h)
  push {A B} (e : Gate A B) {x x'} :
    r A x x' → r B (P.push e x) (Q.push e x')
  tens {A B x x' y y'} :
    r A x x' → r B y y' → r _ (P.tens x y) (Q.tens x' y')

variable {P : Play S p X} {Q : Play S p Y} {r : ∀ A, X A → Y A → Prop}

theorem Rel.eval (h : P.Rel Q r) {A} (x : S.T p A) :
    r A (P.eval x) (Q.eval x) := by
  induction x with
  | anchor => exact h.anchor ..
  | sample => exact h.sample ..
  | shot => exact h.shot ..
  | push _ _ ih => exact h.push _ ih
  | tens _ _ hx hy => exact h.tens hx hy

theorem Rel.goodAt (h : P.Rel Q r) {d d' rate m m' c}
    (hd : ∀ ⦃A x x' y y' a⦄, r A x x' → r A y y' →
      d A x y ^ 2 = m * a → d' A x' y' ^ 2 = m' * a)
    (hp : P.GoodAt d rate m c) : Q.GoodAt d' rate m' c :=
  fun _ x y _ hr => hd (h.eval x) (h.eval y) (hp hr)

variable {ι : Type} {X : ι → Lab K → Type}

def pi (P : ∀ i, Play S p (X i)) : Play S p (fun A => ∀ i, X i A) where
  anchor A t i := (P i).anchor A t
  sample x i := (P i).sample x
  shot x h i := (P i).shot x h
  push e x i := (P i).push e (x i)
  tens x y i := (P i).tens (x i) (y i)

theorem pi_eval (P : ∀ i, Play S p (X i)) {A} (x : S.T p A) :
    (pi P).eval x = fun i => (P i).eval x := by
  induction x with
  | anchor | sample | shot => rfl
  | push _ _ ih => rw [eval, ih]; rfl
  | tens _ _ hx hy => rw [eval, hx, hy]; rfl

theorem Rel.pi_eval {P : ∀ i, Play S p (X i)} {r}
    (h : (pi P).Rel Q r) {A} (x : S.T p A) :
    r A (fun i => (P i).eval x) (Q.eval x) := by
  rw [← Play.pi_eval]; exact h.eval x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Play
