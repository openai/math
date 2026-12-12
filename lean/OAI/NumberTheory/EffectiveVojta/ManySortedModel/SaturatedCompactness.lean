module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TheoryExtension
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic
import OAI.ModelTheory.Ultraproduct

/-!
# Compactness with countable saturation

We prove Łoś's theorem for the one-sorted search language and use countable
saturation of the ultraproduct for its many-sorted reduct.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Filter
open OAI.ModelTheory.Ultraproduct (sequenceFilter Holds)

universe u

namespace Ultra

variable (v : ℕ → World)

abbrev Seq := (i : ℕ) → (v i).D
abbrev rel := sequenceFilter.productSetoid (fun i => (v i).D)
abbrev inj (a : Seq v) := Quotient.mk (rel v) a

def prod : World where
  D := Quotient (rel v)
  con k := inj v (fun i => (v i).con k)
  un k := Quotient.map (fun x i => (v i).un k (x i)) (by
    intro x y h
    change ∀ᶠ i in sequenceFilter, (v i).un k (x i) = (v i).un k (y i)
    filter_upwards [show ∀ᶠ i in sequenceFilter, x i = y i from h] with i he
    rw [he])
  bin k := Quotient.map₂ (fun x y i => (v i).bin k (x i) (y i)) (by
    intro x₁ y₁ h₁ x₂ y₂ h₂
    change ∀ᶠ i in sequenceFilter, (v i).bin k (x₁ i) (x₂ i) = (v i).bin k (y₁ i) (y₂ i)
    filter_upwards [show ∀ᶠ i in sequenceFilter, x₁ i = y₁ i from h₁,
      show ∀ᶠ i in sequenceFilter, x₂ i = y₂ i from h₂] with i he₁ he₂
    rw [he₁, he₂])
  truth := Quotient.lift (fun x => ∀ᶠ i in sequenceFilter, (v i).truth (x i)) (by
    intro x y h
    apply propext
    apply eventually_congr
    filter_upwards [show ∀ᶠ i in sequenceFilter, x i = y i from h] with i he
    rw [he])

theorem term (t : Tm) (e : List (Seq v)) :
    t.eval (prod v) (e.map (inj v)) =
      inj v (fun i => t.eval (v i) (e.map (· i))) := by
  induction t with
  | var j =>
    simp only [Tm.eval, List.getElem?_map]
    erw [List.getElem?_map]
    cases e[j]? <;> rfl
  | con => rfl
  | un k t ih => rw [Tm.eval, ih]; rfl
  | bin k t s iht ihs => rw [Tm.eval, iht, ihs]; rfl

local instance dom_ne (w : World) : Nonempty w.D := ⟨w.con 0⟩

theorem formula (φ : Fm) (e : List (Seq v)) :
    φ.eval (prod v) (e.map (inj v)) ↔ Holds (fun i => φ.eval (v i) (e.map (· i))) := by
  induction φ generalizing e with
  | eq => rw [Fm.eval, term, term]; exact Quotient.eq
  | neg ψ ih => simp only [Fm.eval, ih, OAI.ModelTheory.Ultraproduct.holds_not]
  | conj ψ χ ihψ ihχ => simp only [Fm.eval, ihψ, ihχ, OAI.ModelTheory.Ultraproduct.holds_and]
  | truth => rw [Fm.eval, term]; rfl
  | all ψ ih =>
    simp only [Fm.eval, OAI.ModelTheory.Ultraproduct.holds_forall]
    refine Iff.trans Quotient.forall (forall_congr' ?_)
    intro x
    exact ih (x :: e)

theorem num (c : Clock) (n : ℕ) :
    c.num (prod v) n = inj v (fun i => c.num (v i) n) := by
  induction n with
  | zero => exact term v c.z []
  | succ n ih =>
    rw [Clock.num, ih]
    exact term v c.tick [fun i => c.num (v i) n]

variable (C : Type u)

def push (A : Fam C) (x : Seq v) : (reduct C (prod v)).ty A :=
  ⟨(prod v).un A.key (inj v x), _, rfl⟩

theorem surj (A : Fam C) : Function.Surjective (push v C A) := by
  rintro ⟨_, y, rfl⟩
  induction y using Quotient.inductionOn
  exact ⟨_, rfl⟩

-- Evaluating an applied predicate in the many-sorted model of a raw model
def test (A : Fam C) (w : World) (q x : w.D) : Prop :=
  let P : Fam C := .prop
  w.truth <| w.un P.key <| w.bin (Nat.pair A.key P.key)
    (w.un (A ⟶ₛ P).key q) (w.un A.key x)

theorem sat : (reduct C (prod v)).Saturated := by
  constructor
  intro A q fin
  let r (n) := (surj v C _ (q n)).choose
  let p (n) (i) (x) := test C A (v i) (r n i) x
  have h (n) (x : Seq v) :
      (q n (push v C A x)) ↔ Holds (fun i => p n i (x i)) := by
    conv => lhs; rw [← (surj v C _ (q n)).choose_spec]
    rfl
  have g (m : ℕ) : ∃ x : Seq v, ∀ n ≤ m, Holds (fun i => p n i (x i)) := by
    obtain ⟨a, ha⟩ := fin (m+1)
    obtain ⟨x, rfl⟩ := surj v C A a
    exact ⟨x, fun n hn => (h n x).mp (ha n (Nat.lt_succ_of_le hn))⟩
  obtain ⟨x, hx⟩ := OAI.ModelTheory.Ultraproduct.saturate p g
  exact ⟨push v C A x, fun n => (h n x).mpr (hx n)⟩

end Ultra
open Ultra

/-- An ultraproduct giving weak compactness for theories and query failures. -/
public theorem compact (C : Type u) (s : ℕ → World) :
    ∃ w : World, (reduct C w).Saturated ∧
      (∀ φ : Fm, (∀ᶠ i in atTop, φ.eval (s i) []) → φ.eval w []) ∧
      (∀ (c : Clock) (ψ : Fm) (n m : ℕ),
        (∀ᶠ i in atTop, ¬ψ.eval (s i) [c.num (s i) n, c.num (s i) m]) →
          ¬ψ.eval w [c.num w n, c.num w m]) := by
  refine ⟨prod s, sat s C, fun φ h => ?_, fun c ψ n m h => ?_⟩
  · exact (formula s φ []).mpr (h.filter_mono OAI.ModelTheory.Ultraproduct.sequenceFilter_le_atTop)
  · rw [num, num]
    let e := [fun i => c.num (s i) n, fun i => c.num (s i) m]
    exact (formula s (.neg ψ) e).mpr (h.filter_mono OAI.ModelTheory.Ultraproduct.sequenceFilter_le_atTop)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
