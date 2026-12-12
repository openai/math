module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Clauses
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Nat.Find

/-!
# Clause ultraproducts; countable saturation

For our `Raw.Model`/`Clause` semantics. See also mathlib ModelTheory.Ultraproducts for
Łoś in first-order logic. For a similar findGreatest diagonal argument see
OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Saturated.

-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Raw

universe v

variable {S : Type v}

namespace Ultra

open Filter

local notation "U" => Ultrafilter.toFilter (hyperfilter ℕ)

variable (m : ℕ → Model.{0} S)

def lift (f : ∀ n, (m n).R → (m n).R) :
    (U).Product (fun n => (m n).R) → (U).Product (fun n => (m n).R) :=
  Quotient.map (fun x n => f n (x n)) (fun _ _ h =>
    Eventually.mono h fun n hn => congrArg (f n) hn)

def model : Model.{0} S where
  R := (U).Product (fun n => (m n).R)
  unit := (fun n => (m n).unit)
  pair := Quotient.map₂ (fun x y n => (m n).pair (x n) (y n)) (fun _ _ h _ _ h' =>
    (Eventually.and h h').mono fun _ e => congr (congrArg _ e.1) e.2)
  fst := lift m fun n => (m n).fst
  snd := lift m fun n => (m n).snd
  act s := lift m fun n => (m n).act s

def lim (x : ∀ n, (m n).R) : (model m).big.R := ULift.up (Quotient.mk _ x)

lemma surj : Function.Surjective (lim m) := by
  rintro ⟨z⟩
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
  exact ⟨x,rfl⟩

lemma eval (x y : ∀ n, (m n).R) (t : Tm S) :
    (model m).big.eval (lim m x) (lim m y) t =
    lim m (fun n => (m n).eval (x n) (y n) t) := by
  induction t <;> simp only [Model.eval, *] <;> rfl

lemma eq (x y : ∀ n, (m n).R) (a b : Tm S) :
    (model m).big.eval (lim m x) (lim m y) a = (model m).big.eval (lim m x) (lim m y) b ↔
      ∀ᶠ n in U, (m n).eval (x n) (y n) a = (m n).eval (x n) (y n) b := by
  erw [eval, eval, lim, lim, ULift.up.injEq]
  exact Quotient.eq

lemma has (c : Clause S) (h : ∀ᶠ n in U, (m n).Has c) : (model m).big.Has c := by
  intro x y
  obtain ⟨x,rfl⟩ := surj m x
  obtain ⟨y,rfl⟩ := surj m y
  by_contra! hn
  simp only [Model.ClauseAt, eq, Classical.not_imp, not_exists, not_and, ← Ultrafilter.eventually_not] at hn
  obtain ⟨n,hn',h₁,h₂⟩ := (h.and (
    ((eventually_all_finite c.1.finite_toSet).mpr hn.1).and
    ((eventually_all_finite c.2.finite_toSet).mpr hn.2))).exists
  obtain ⟨_,hab,e⟩ := hn' (x n) (y n) h₁
  exact h₂ _ hab e

lemma saturated : (model m).big.Saturated := by
  classical
  intro a b p h
  choose y hy using fun i => surj m (p i)
  rw [← funext hy] at h ⊢
  let P (n i) (x : (m n).R) := (m n).eval x (y i n) (a i) = (m n).eval x (y i n) (b i)
  let Good (n k) := ∃ x, ∀ i < k, P n i x

  have ev (k : ℕ) : ∀ᶠ n in U, Good n k := by
    obtain ⟨x,hx⟩ := h k
    obtain ⟨x,rfl⟩ := surj m x
    have evx : ∀ᶠ n in U, ∀ i ∈ Finset.range k, P n i (x n) :=
      (eventually_all_finite (Finset.range k).finite_toSet).mpr fun i hi =>
        (eq ..).mp (hx i (Finset.mem_range.mp hi))
    exact evx.mono fun n hn => ⟨_,fun _ hi => hn _ (Finset.mem_range.mpr hi)⟩
  let K n := Nat.findGreatest (Good n) n
  have hk (n) : Good n (K n) := Nat.findGreatest_spec (Nat.zero_le _)
    ⟨default, fun _ hi => by omega⟩
  choose x hx using hk
  refine ⟨lim m x, fun i => (eq ..).mpr ?_⟩
  filter_upwards [ev (i+1), (eventually_ge_atTop (i+1)).filter_mono Nat.hyperfilter_le_atTop] with n h₁ h₂
  exact hx n i (Nat.le_findGreatest h₂ h₁)

end Ultra

end Raw
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
