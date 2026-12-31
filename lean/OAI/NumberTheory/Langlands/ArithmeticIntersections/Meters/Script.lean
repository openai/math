module

public import Mathlib.Basic.NNReal.Basic
public import OAI.NumberTheory.Langlands.EntropyLabels
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.PlacesDefs

/-!
# Local comparisons in realization

Paper 1, realization F+T -> BX. Packaging the data to transport through the two limits,
the selection and the EC returns.

* `Samples`: the digit points we shall transport.
* `Shots`: the physical installations, or the ordinary flags.
* `Script`: those two lists and a set of demanded distances, possibly on specified
  sectors.
* `Play`: interpretation of the points (the *whole ray* in the case of shots),
  products and gates. This notion is agnostic to the choice of registers.
* `Correct`: evaluated measurements are as demanded, with a multiplier on squares as
  needed for the replication construction. We also specify norms and longitude by
  measurements against the anchors, to check parallelism.

This file covers just the distance specifications; with the shots we separately track
global heights; with the samples we separately track joint Jensen.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Lab
open scoped NNReal

structure Samples (K : LabelKit) where
  Name : Nat.Primes → Type 1
  lab {p} : Name p → Lab K
  sq {p} : Name p → ℝ
  lon {p} : Name p → ℝ

structure Shots (K : LabelKit) where
  Name : Type 1
  lab : Name → Lab K
  mass : Name → ℝ
  budget : Name → Set ℝ
  nonempty (i : Name) : (budget i).Nonempty

variable {K : LabelKit}

/-- Terms in anchors, samples, shots at arbitrary duration, gates and tensor. -/
inductive Term (S : Samples K) (Y : Shots K) (p : Nat.Primes) : Lab K → Type 1 where
  | anchor (A : Lab K) (t : ℝ) : Term S Y p A
  | sample (i : S.Name p) : Term S Y p (S.lab i)
  | shot (i : Y.Name) (h : ℝ≥0) : Term S Y p (Y.lab i)
  | push {A B} (e : Gate A B) (x : Term S Y p A) : Term S Y p B
  | tens {A B} (x : Term S Y p A) (y : Term S Y p B) : Term S Y p (A.prod B)

/-- Selected sectors at the evaluation. -/
abbrev Sectors := (F : GField) → FinPlace F

/-- A demand may be conditional on a fixed sector being selected. -/
inductive Condition
| always
| sector (F : GField) (v : FinPlace F)

def Condition.holds (c : Condition) (v : Sectors) : Prop :=
  match c with
  | .always => True
  | .sector F w => v F = w

structure Script (K : LabelKit) where
  samples : Samples K
  shots : Shots K
  test {p : Nat.Primes} {A : Lab K} :
    Condition → Term samples shots p A → Term samples shots p A → ℝ → Prop

structure Play (Script : Script K) (p : Nat.Primes) (X : Lab K → Type) where
  anchor (A : Lab K) (t : ℝ) : X A
  sample (i : Script.samples.Name p) : X (Script.samples.lab i)
  shot (i : Script.shots.Name) (h : ℝ≥0) : X (Script.shots.lab i)
  push {A B} (e : Gate A B) : X A → X B
  tens {A B} : X A → X B → X (A.prod B)

abbrev Script.T (S : Script K) (p : Nat.Primes) (A : Lab K) := Term S.samples S.shots p A

variable {S : Script K} {p : Nat.Primes} {X : Lab K → Type}

@[simp] def Play.eval (P : Play S p X) : ∀ {A}, S.T p A → X A
  | _, .anchor A t => P.anchor A t
  | _, .sample i => P.sample i
  | _, .shot i h => P.shot i h
  | _, .push e x => P.push e (P.eval x)
  | _, .tens x y => P.tens (P.eval x) (P.eval y)

/-- The requested readings, including energy measurements against anchors. -/
inductive Script.Request (S : Script K) (rate : Lab K → ℝ) {p : Nat.Primes} :
    ∀ {A}, Condition → S.T p A → S.T p A → ℝ → Prop where
  | sample (i : S.samples.Name p) (t : ℝ) :
    S.Request rate .always (.sample i) (.anchor _ t)
      (S.samples.sq i - 2 * t * S.samples.lon i + t^2 * rate (S.samples.lab i))
  | shot (i : S.shots.Name) (h : ℝ≥0) (t : ℝ) :
    S.Request rate .always (.shot i h) (.anchor _ t)
      (h^2 * S.shots.mass i - 2 * t * (h * S.shots.mass i) + t^2 * rate (S.shots.lab i))
  | test {A c} {x y : S.T p A} {r} (h : S.test c x y r) : S.Request rate c x y r

/-- Measurements hold at a given evaluation, using its (pseudo-)distance `d` on the
interpreting spaces. `mult` is the multiplier on *squares*. -/
def Play.Correct (P : Play S p X) (d : ∀ A, X A → X A → ℝ)
    (v : Sectors) (rate : Lab K → ℝ) (mult : ℝ) : Prop :=
  ∀ ⦃A c⦄ ⦃x y : S.T p A⦄ ⦃r⦄, S.Request rate c x y r → c.holds v →
    d A (P.eval x) (P.eval y) ^ 2 = mult * r

def Play.GoodAt (P : Play S p X) (d : ∀ A, X A → X A → ℝ)
    (rate : Lab K → ℝ) (mult : ℝ) (c : Condition) : Prop :=
  ∀ ⦃A⦄ ⦃x y : S.T p A⦄ ⦃r⦄, S.Request rate c x y r →
    d A (P.eval x) (P.eval y) ^ 2 = mult * r

lemma Play.correct_iff (P : Play S p X) (d : ∀ A, X A → X A → ℝ) (v rate mult) :
    P.Correct d v rate mult ↔ ∀ c : Condition, c.holds v → P.GoodAt d rate mult c :=
  ⟨fun h _ hc _ _ _ _ hr => h hr hc, fun h _ _ _ _ _ hr hc => h _ hc hr⟩

/-- The points underlying a play. -/
structure Acting (Script : Script K) (p : Nat.Primes) (X : Lab K → Type) where
  sample (i : Script.samples.Name p) : X (Script.samples.lab i)
  shot (i : Script.shots.Name) (h : ℝ≥0) : X (Script.shots.lab i)

def Play.acting (P : Play S p X) : Acting S p X := ⟨P.sample, P.shot⟩

def Acting.map {Y : Lab K → Type} (P : Acting S p X)
    (f : ∀ ⦃A⦄, X A → Y A) : Acting S p Y where
  sample i := f (P.sample i)
  shot i h := f (P.shot i h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
