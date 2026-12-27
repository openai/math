module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Theme.Restore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Reset criterion

A complex diagram is open for resetting a group of axes to positive
baseline when the two pin increase squares are bicartesian and the
one-pin corners are acyclic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake
open scoped Cut
open P2 (CartSq CoCartSq)

/-- Later negative axes. -/
def after (T : Theme) (a : ℝ) := {b ∈ T.A | a < b}

/-- Reset criterion. -/
structure Opens {C : Type*} [Category* C] [Abelian C]
    (T : Theme) (Y : Form ⥤ CochainComplex C ℤ) (t : Form) (s : Finset ℝ) : Prop where
  cart {a} (ha : a ∈ s) : CartSq Y (T.pin a false) (T.pin a true)
  cocart {a} (ha : a ∈ s) : CoCartSq Y (T.pin a false) (T.pin a true)
  vanish {a} (ha : a ∈ s) {u} (sub : u ⊆ s) (hua : a ∉ u) (i) :
    (Y.obj (t + T.raise u + T.pin a i)).Acyclic

variable {T : Theme} {a b : ℝ}

lemma mem_after : b ∈ after T a ↔ b ∈ T.A ∧ a < b := Finset.mem_filter

lemma after_sub (T : Theme) (a) : after T a ⊆ T.A := Finset.filter_subset ..

lemma after_card (h : a ∈ T.A) : idx T.A a + ((after T a).card + 1) = T.A.card := by
  have eq : insert a (after T a) = {b ∈ T.A | ¬ b < a} := by
    ext b
    simp only [Finset.mem_insert, mem_after, Finset.mem_filter, not_lt]
    by_cases e : b = a
    · subst b; simp [h]
    · rw [lt_iff_le_and_ne]; simp [e, Ne.symm e]
  rw [← Finset.card_insert_of_notMem (show a ∉ after T a by simp [mem_after]), eq]
  exact Finset.card_filter_add_card_filter_not _

variable {C : Type*} [Category* C] [Abelian C]
  {Y Y' : Form ⥤ CochainComplex C ℤ} {t : Form} {s : Finset ℝ}

lemma Opens.of_iso (h : Opens T Y t s) (e : Y ≅ Y') : Opens T Y' t s where
  cart ha := (h.cart ha).of_iso e
  cocart ha := (h.cocart ha).of_iso e
  vanish ha _ sub hua i n := (h.vanish ha sub hua i n).of_iso (e.app _)


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn
