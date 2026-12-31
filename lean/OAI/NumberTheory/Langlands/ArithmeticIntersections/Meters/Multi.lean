module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script
public import OAI.NumberTheory.Langlands.RateAtlas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting
public import OAI.NumberTheory.Langlands.EN.EntropyPull

/-!
# Scripts repeated along a rate atlas, with rate-joining demands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped NNReal

variable {K : LabelKit}

@[instance_reducible] def Samples.multi (D : Samples finiteKit) (R : RateAtlas K) :
    Samples K where
  Name p := PosReal × D.Name p
  lab i := R i.1 (D.lab i.2)
  sq i := i.1 * D.sq i.2
  lon i := i.1 * D.lon i.2

@[instance_reducible] def Shots.multi (Y : Shots finiteKit) (R : RateAtlas K) :
    Shots K where
  Name := PosReal × Y.Name
  lab i := R i.1 (Y.lab i.2)
  mass i := i.1 * Y.mass i.2
  budget i := (fun x => i.1 * x) '' Y.budget i.2
  nonempty i := (Y.nonempty i.2).image _

@[simp] def Term.multi {D : Samples finiteKit} {Y : Shots finiteKit} {p}
    (R : RateAtlas K) (w : PosReal) :
    ∀ {A}, Term D Y p A → Term (D.multi R) (Y.multi R) p (R w A)
  | _, .anchor _ t => .anchor _ t
  | _, .sample i => .sample (S := D.multi R) (p := p) (w, i)
  | _, .shot i t => .shot (Y := Y.multi R) (w, i) t
  | _, .push e x => .push ((R w).gate e) (x.multi R w)
  | _, .tens x y => .push ((R w).mul ..) (.tens (x.multi R w) (y.multi R w))

namespace Script

abbrev MT (S : Script finiteKit) (R : RateAtlas K) (p : Nat.Primes) :=
  Term (S.samples.multi R) (S.shots.multi R) p

inductive MultiTest (S : Script finiteKit) (R : RateAtlas K) {p} :
    ∀ {A}, Condition → S.MT R p A → S.MT R p A → ℝ → Prop where
  | term {A c} {x y : S.T p A} {r} (w : PosReal) (h : S.test c x y r) :
    MultiTest S R c (x.multi R w) (y.multi R w) (w * r)
  | sample (i : S.samples.Name p) {a b w} (h : a + b = w) :
    MultiTest S R .always
      (.push (R.join h _) (.tens
        (Term.multi R a (.sample (S := S.samples) (p := p) i))
        (Term.multi R b (.sample (S := S.samples) (p := p) i))))
      (Term.multi R w (.sample (S := S.samples) (p := p) i)) 0
  | shot (i : S.shots.Name) (t : ℝ≥0) {a b w} (h : a + b = w) :
    MultiTest S R (p := p) .always
      (.push (R.join h _) (.tens
        (Term.multi R a (.shot (Y := S.shots) i t))
        (Term.multi R b (.shot (Y := S.shots) i t))))
      (Term.multi R w (.shot (Y := S.shots) i t)) 0

@[instance_reducible] def multi (S : Script finiteKit) (R : RateAtlas K) : Script K where
  samples := S.samples.multi R
  shots := S.shots.multi R
  test := MultiTest S R

end Script

variable {S : Script finiteKit} {R : RateAtlas K} {p : Nat.Primes} {X : Lab K → Type}

/-- Play at one rate. -/
def Play.slot (P : Play (S.multi R) p X) (w : PosReal) :
    Play S p (fun A => X (R w A)) where
  anchor A := P.anchor (R w A)
  sample i := P.sample (w, i)
  shot i := P.shot (w, i)
  push e := P.push ((R w).gate e)
  tens x y := P.push ((R w).mul ..) (P.tens x y)

lemma Play.eval_multi (P : Play (S.multi R) p X) (w) {A} (x : S.T p A) :
    P.eval (x.multi R w) = (P.slot w).eval x := by
  induction x with
  | anchor | sample | shot => rfl
  | push _ _ ih => rw [Term.multi, eval, eval, ih]; rfl
  | tens _ _ ih jh => rw [Term.multi, eval, eval, eval, ih, jh]; rfl

variable {rate : Lab finiteKit → ℝ} {rK : Lab K → ℝ}

lemma Script.Request.multi {A c} {x y : S.T p A} {r} (h : S.Request rate c x y r)
    (w : PosReal) (hr : ∀ A, rK (R w A) = w * rate A) :
    (S.multi R).Request rK c (x.multi R w) (y.multi R w) (w * r) := by
  cases h with
  | test ht => exact .test (Script.MultiTest.term w ht)
  | sample i t =>
    convert Script.Request.sample (S := S.multi R) (rate := rK) (p := p) (w, i) t using 1
    all_goals try rfl
    simp only [Script.multi, Samples.multi, hr]
    ring
  | shot i h t =>
    convert Script.Request.shot (S := S.multi R) (rate := rK) (p := p) (w, i) h t using 1
    all_goals try rfl
    simp only [Script.multi, Shots.multi, hr]
    ring

namespace Play

variable {P : Play (S.multi R) p X} {d mult c}

lemma GoodAt.slot (h : P.GoodAt d rK mult c) (w)
    (hr : ∀ A, rK (R w A) = w * rate A) :
    (P.slot w).GoodAt (fun A => d (R w A)) rate (mult * w) c := by
  intro A x y r hx
  rw [← eval_multi, ← eval_multi, mul_assoc]
  exact h (hx.multi w hr)

lemma GoodAt.join_sample (h : P.GoodAt d rK mult .always) (i : S.samples.Name p)
    {a b w} (hj : a + b = w) :
    d _ (P.push (R.join hj _) (P.tens (P.sample (a, i)) (P.sample (b, i))))
      (P.sample (w, i)) ^ 2 = 0 :=
  (h (.test (Script.MultiTest.sample i hj))).trans (mul_zero _)

lemma GoodAt.join_shot (h : P.GoodAt d rK mult .always) (i : S.shots.Name) (t : ℝ≥0)
    {a b w} (hj : a + b = w) :
    d _ (P.push (R.join hj _) (P.tens (P.shot (a, i) t) (P.shot (b, i) t)))
      (P.shot (w, i) t) ^ 2 = 0 :=
  (h (.test (Script.MultiTest.shot i t hj))).trans (mul_zero _)

end Play

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Single rates in a multi-rate act
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open EN
open scoped NNReal

namespace Acting

variable {S : Script finiteKit} {K} {R : RateAtlas K} {p : Nat.Primes} {G : Geo K}
variable {P : Acting (S.multi R) p (State G)}

/-- Act at one rate. -/
def slot (P : Acting (S.multi R) p (State G)) (w : PosReal) :
    Acting S p (State (G.pull (R w))) :=
  (P.stage.slot w).acting

variable {rK rate mult c}

lemma GoodAt.slot (h : P.GoodAt rK mult c) (w)
    (hr : ∀ A, rK (R w A) = w * rate A) :
    (P.slot w).GoodAt rate (mult * w) c :=
  Play.GoodAt.slot h w hr

lemma GoodAt.join_sample (h : P.GoodAt rK mult .always) (i : S.samples.Name p)
    {a b w} (hj : a + b = w) :
    push (R.join hj _)
      (repeated ((P.slot a).sample i) ⊗ₑ repeated ((P.slot b).sample i)) =
      repeated ((P.slot w).sample i) :=
  h.eq (Script.MultiTest.sample i hj)

lemma GoodAt.join_shot (h : P.GoodAt rK mult .always) (i : S.shots.Name) (t : ℝ≥0)
    {a b w} (hj : a + b = w) :
    push (R.join hj _)
      (repeated ((P.slot a).shot i t) ⊗ₑ repeated ((P.slot b).shot i t)) =
      repeated ((P.slot w).shot i t) :=
  h.eq (Script.MultiTest.shot i t hj)

end Acting
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
