module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Page
public import OAI.NumberTheory.HeckeWeil.Flats.Wire

/-! Regrouping pointwise products summing local variables. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {I S : Type} {X : I → Type} [Fintype (∀ i, X i)]
  (atSite : I → S) (zero : ∀ i, X i)

/-- Vary only coordinates assigned to `s`. -/
def restricted (s : S) : Finset (∀ i, X i) :=
  {x | ∀ i, atSite i ≠ s → x i = zero i}

lemma product_sum_restricted [Fintype S] {R : Type} [CommSemiring R]
    (f : S → (∀ i, X i) → R)
    (loc : ∀ s x y, (∀ i, atSite i = s → x i = y i) → f s x = f s y) :
    ∏ s, ∑ x ∈ restricted atSite zero s, f s x = ∑ x, ∏ s, f s x := by
  rw [prod_sum_grid]
  unfold restricted
  refine sum_nbij' (fun x i => x (atSite i) i)
    (fun x s i => if atSite i = s then x i else zero i)
    (fun _ _ => mem_univ _) (fun x _ => ?_) ?_ ?_ ?_
  · exact mem_grid.mpr fun s => mem_filter.mpr ⟨mem_univ _, fun _ h => ite_eq_right h⟩
  · intro x hx
    funext s i
    split
    next h => subst s; rfl
    next h => exact ((mem_filter.mp (mem_grid.mp hx s)).2 i h).symm
  · intro x _; funext i; exact ite_eq_left rfl
  · exact fun x _ => prod_congr rfl fun s _ => loc _ _ _ fun i hi => by rw [hi]

/-- Between assignments and functions into bit words. -/
def page_equiv [Fintype I] (w : I → ℕ) : (page w) ≃ (∀ i, Bits (w i)) where
  toFun x i := bits (w i) (x.val i)
  invFun y := ⟨fun i => ofBits (y i), mem_page.mpr fun _ => ofBits_lt _⟩
  left_inv x := Subtype.ext (funext fun i => ofBits_bits _ (mem_page.mp x.property i))
  right_inv _ := funext fun _ => bits_ofBits _

lemma card_words [Fintype I] (w : I → ℕ) :
    Nat.card (∀ i, Bits (w i)) = 2 ^ (∑ i, w i) := by
  rw [← Nat.card_congr (page_equiv w), Nat.card_eq_fintype_card, Fintype.card_coe, card_page]

lemma sum_words [Fintype I] {R : Type} [AddCommMonoid R] (w : I → ℕ)
    [Fintype (∀ i, Bits (w i))]
    (g : (I → ℕ) → R) :
    ∑ x ∈ page w, g x = ∑ y : (∀ i, Bits (w i)), g (fun i => ofBits (y i)) := by
  rw [← sum_attach]
  exact (Equiv.sum_comp (page_equiv w).symm (fun x => g x.val)).symm

end OAI.NumberTheory.HeckeWeil.Flats.Press
