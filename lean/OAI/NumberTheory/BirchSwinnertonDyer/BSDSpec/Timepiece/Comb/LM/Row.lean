module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Matrix
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Stabilization above diagonals

For *unary* Laurent matrices the notion of agreeing on and above a far subdiagonal
gives a convenient topology, equivalent to that from bounds on shifts of differences:
subcell variation can cost at most two cell widths.

Every Cauchy sequence has a limit. Moreover, after adding spectator axes, any product
with a fixed matrix (fixed left or right factor) has the expected entrywise limit.
This last observation will let us pass identities with slot operators to the limit
without any rank closure of the support rings.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM

open Filter
open scoped Classical

variable {A : Type*} [Ring A]

/-- Agreement on and above a fixed diagonal. -/
@[expose] def Match (k : ℤ) (x y : LM Unit A) : Prop :=
  ∀ i j, i () ≤ j () + k → x.entry i j = y.entry i j

/-- Convergence by stabilization above diagonals. -/
@[expose] def Stabilizes (x : ℕ → LM Unit A) (y : LM Unit A) : Prop :=
  ∀ k : ℤ, ∀ᶠ n in atTop, Match k (x n) y

lemma Stabilizes.entry {x : ℕ → LM Unit A} {y : LM Unit A}
    (h : Stabilizes x y) (i j : Unit → ℤ) :
    ∀ᶠ n in atTop, (x n).entry i j = y.entry i j := by
  filter_upwards [h (i () - j ())] with n hn
  exact hn i j (by omega)

lemma exists_stabilizes (x : ℕ → LM Unit A)
    (h : ∀ k, ∃ n, ∀ d ≥ n, ∀ e ≥ n, Match k (x d) (x e)) : ∃ y, Stabilizes x y := by
  choose n hn using h
  let a (i j) := (x (n (i () - j ()))).entry i j
  have agree (k : ℤ) (d : ℕ) (hd : n k ≤ d) (i j) (hk : i () ≤ j () + k) :
      (x d).entry i j = a i j :=
    (hn k d hd _ (le_max_left _ _) i j hk).trans
      (hn (i () - j ()) _ (le_max_right _ _) _ le_rfl i j (by omega))
  refine ⟨⟨a, ?_, ?_⟩, fun k => eventually_atTop.mpr ⟨n k, agree k⟩⟩
  · intro i b
    refine ((x (n (i () - b ()))).row i b).subset ?_
    rintro j ⟨bj, nz⟩
    exact ⟨bj, by rw [agree _ _ le_rfl i j (by have : b () ≤ j () := bj (); omega)]; exact nz⟩
  · intro b
    obtain ⟨c, hc⟩ := (x (n 0)).orthant b
    refine ⟨b ⊓ c, fun i j bj nz => ?_⟩
    by_cases hij : i () ≤ j ()
    · rw [← agree 0 _ le_rfl _ _ (by omega)] at nz
      exact inf_le_right.trans (hc _ _ bj nz)
    · exact inf_le_left.trans (bj.trans (fun _ => le_of_not_ge hij))

variable [Calculus A] {x : ℕ → LM Unit A} {y : LM Unit A} {I : Type}

private lemma Stabilizes.axes (h : Stabilizes x y) (e : Unit ↪ I) (k : ℤ) :
    ∀ᶠ n in atTop, ∀ i j, (i (e ()) ≤ j (e ()) + k ∨ ∃ t ∉ Set.range e, i t ≠ j t) →
      (onAxes e (x n)).entry i j = (onAxes e y).entry i j := by
  filter_upwards [h k] with n hn i j agree
  rw [Calculus.onAxes_entry, Calculus.onAxes_entry]
  split
  next hj =>
    rcases agree with agree | ⟨t, ht, ne⟩
    · exact hn _ _ agree
    · exact (ne (hj t ht)).elim
  next => rfl

lemma Stabilizes.mul_right (h : Stabilizes x y) (e : Unit ↪ I) (Z : LM I A) (i j) :
    ∀ᶠ n in atTop, (onAxes e (x n) * Z).entry i j = (onAxes e y * Z).entry i j := by
  obtain ⟨b, hb⟩ := Z.orthant j
  filter_upwards [h.axes e (i (e ()) - b (e ()))] with n hn
  rw [Calculus.mul, Calculus.mul]
  apply finsum_congr
  intro k
  by_cases z : Z.entry k j = 0
  · simp only [z, mul_zero]
  · have g : b (e ()) ≤ k (e ()) := hb k j le_rfl z _
    rw [hn i k (.inl (by omega))]

lemma Stabilizes.mul_left (h : Stabilizes x y) (e : Unit ↪ I) (Z : LM I A) (i j) :
    ∀ᶠ n in atTop, (Z * onAxes e (x n)).entry i j = (Z * onAxes e y).entry i j := by
  have ff : ∀ᶠ n in atTop, ∀ k ∈ {k | j ≤ k ∧ Z.entry i k ≠ 0},
      (onAxes e (x n)).entry k j = (onAxes e y).entry k j := by
    rw [eventually_all_finite (Z.row i j)]
    intro k _
    filter_upwards [h.axes e (k (e ()) - j (e ()))] with n hn
    exact hn k j (.inl (by omega))
  filter_upwards [ff, h.axes e 0] with n en hn
  rw [Calculus.mul, Calculus.mul]
  apply finsum_congr
  intro k
  by_cases z : Z.entry i k = 0
  · simp only [z, zero_mul]
  · congr 1
    by_cases le : j ≤ k
    · exact en k ⟨le, z⟩
    apply hn
    by_cases h₀ : k (e ()) ≤ j (e ())
    · left; simpa using h₀
    right
    by_contra! h₁
    apply le
    intro t
    by_cases ht : t ∈ Set.range e
    · obtain ⟨_, rfl⟩ := ht
      exact le_of_not_ge h₀
    · exact (h₁ t ht).ge

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM
