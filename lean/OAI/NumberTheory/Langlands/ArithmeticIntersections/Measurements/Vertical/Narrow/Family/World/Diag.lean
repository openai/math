module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Lift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading

/-!
Valuation diagonals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

variable [Process] [Helpers]

lemma Full.of_rat (hx : w.Open X) (h : ∀ z : ℚ, (z:ℝ) < b → w.Has (A.full x X z)) :
    w.Full x X b := by
  apply full_back hx
  filter_upwards [eventually_countable_forall.mpr fun i : {z : ℚ // (z:ℝ) < b} =>
    (h i i.property).future] with v k r a ha
  obtain ⟨z, hz, l⟩ := exists_rat_btwn ha
  exact Vertical.World.Has.full_lower (k ⟨z, l⟩ r) hz.le

lemma Read.of_rat (hx : w.Open X)
    (h : ∀ z : ℚ, (z:ℝ) < b → ∀ q, w.Has (A.step x X z q)) :
    w.Read x X b := by
  let : Countable ℚ≥0 := inferInstanceAs (Countable {q : ℚ // 0 ≤ q})
  apply read_back hx
  filter_upwards [eventually_countable_forall.mpr fun i : {z : ℚ // (z:ℝ) < b} × ℚ≥0 =>
    (h i.1 i.1.property i.2).future] with v k r a ha q
  obtain ⟨z, hz, l⟩ := exists_rat_btwn ha
  exact Vertical.World.Has.step_lower (k (⟨z, l⟩, q) r) hz.le

lemma diag_val {f : ℕ → A.World} {Z : ℕ → Raw p Ls}
    (h : ∀ᶠ i in atTop, (f i).Val t (Z i) b) :
    ∀ᶠ g in A.diagonal, (diag g f).Val t (splice g Z) b := by
  simp only [val_iff] at h ⊢
  have l : ∀ᶠ g in A.diagonal, (diag g f).LiveAt t (splice g Z) := by
    unfold LiveAt
    filter_upwards [diag_k f, eventually_slow (h.mono fun _ h => h.1)] with g he k
    rwa [he]
  filter_upwards [l, eventually_countable_forall.mpr fun i : {z : ℚ // (z:ℝ) < b} =>
    diag_has (h.mono fun _ h => h.2 i i.property)] with g l k
  exact ⟨l, Full.of_rat l.isOpen fun z hz => k ⟨z, hz⟩⟩

theorem diagonal (x : ℕ → Raw p Ls) (b : ℝ)
    (hx : ∀ i, w.Val t (x i) b) (vf budget : ℕ → ℝ)
    (h : ∀ i j, i ≤ j →
      ∃ v, w.Cost v (budget i) ∧ v.Val t (x j - x i) (vf i)) :
    ∃ z, w.Val t z b ∧ ∀ i, ∃ v, w.Cost v (budget i) ∧ v.Val t (z - x i) (vf i) := by
  have base : ∀ᶠ g in A.diagonal, w.Val t (splice g x) b := by
    simpa only [diag_const] using diag_val (.of_forall hx)
  have ext : ∀ᶠ g in A.diagonal, ∀ i,
      ∃ v, w.Cost v (budget i) ∧ v.Val t (splice g x - x i) (vf i) := by
    refine eventually_countable_forall.mpr fun i => ?_
    let : Nonempty A.World := ⟨w⟩
    choose! v hc hv using h i
    filter_upwards [diag_cost ((eventually_ge_atTop i).mono hc),
      diag_val ((eventually_ge_atTop i).mono hv)] with g hc hv
    rw [diag_const] at hc
    exact ⟨_, hc, hv⟩
  obtain ⟨g, hb, he⟩ := (base.and ext).exists
  exact ⟨_, hb, he⟩

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
