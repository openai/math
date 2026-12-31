module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script
public import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Acting in an entropy geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open EN
open scoped NNReal

namespace Acting

variable {K : LabelKit} {S : Script K} {p : Nat.Primes} {G : Geo K}

def stage (P : Acting S p (State G)) : Play S p (State G) where
  anchor := anchor G
  sample := P.sample
  shot := P.shot
  push := push
  tens := tens

abbrev GoodAt (P : Acting S p (State G)) (rate : Lab K → ℝ) (mult : ℝ) (c : Condition) :=
  P.stage.GoodAt (fun _ => dist) rate mult c

variable {P : Acting S p (State G)} {rate : Lab K → ℝ} {w : ℝ}

private lemma stats {A} {x : State G A} {sq l r : ℝ}
    (h : ∀ t, dist x (anchor G A t) ^ 2 = w * (sq - 2 * t * l + t^2 * r)) :
    dist x 0 ^ 2 = w * sq ∧ lon x = w * l ∧ G.rate A = w * r := by
  simp only [dist_anchor_sq] at h
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma GoodAt.sample (h : P.GoodAt rate w .always) (i : S.samples.Name p) :
    dist (P.sample i) 0 ^ 2 = w * S.samples.sq i ∧
    lon (P.sample i) = w * S.samples.lon i ∧
    G.rate (S.samples.lab i) = w * rate (S.samples.lab i) :=
  stats fun t => h (.sample i t)

lemma GoodAt.shot (h : P.GoodAt rate w .always) (i : S.shots.Name) (t : ℝ≥0) :
    dist (P.shot i t) 0 ^ 2 = w * (t^2 * S.shots.mass i) ∧
    lon (P.shot i t) = w * (t * S.shots.mass i) ∧
    G.rate (S.shots.lab i) = w * rate (S.shots.lab i) :=
  stats fun a => h (.shot i t a)

lemma GoodAt.eq {c A} (h : P.GoodAt rate w c) {x y : S.T p A} (ht : S.test c x y 0) :
    P.stage.eval x = P.stage.eval y := by simpa using h (.test ht)

end Acting

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
