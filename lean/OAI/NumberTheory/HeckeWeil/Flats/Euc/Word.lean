module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Tools
public import Mathlib.InformationTheory.Hamming

/-! Alphabet boxes.

Mesh nodes: length-`n` words on `b`-bit symbols, with Hamming distance counting symbols.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

namespace Box

open Finset

variable {n b : ℕ}

/-- Alphabet of `b`-bit symbols. -/
abbrev Symbol (b : ℕ) := Fin b → ZMod 2

/-- Words of `n` symbols, also used as binary translations. -/
abbrev Word (n b : ℕ) := Fin n → Symbol b

lemma card : Fintype.card (Word n b) = 2 ^ (b * n) := by
  simp [Word, Symbol, pow_mul]

variable (x y z : Word n b)

lemma bit : x + x = 0 := by funext i j; exact CharTwo.add_self_eq_zero _

/-- Symbol support. -/
def supp (a : Word n b) : Finset (Fin n) := {i | a i ≠ 0}

/-- Symbol weight. -/
def wt (a : Word n b) := (supp a).card

/-- Unnormalized Hamming distance (symbols). -/
def H (a b : Word n b) := hammingDist a b

lemma wt_eq : wt x = H x 0 := rfl

lemma max_h : H x y ≤ n := hammingDist_le_card_fintype.trans (Fintype.card_fin _).le

lemma max_wt : wt x ≤ n := max_h x _

lemma H_offset : H (x + z) (y + z) = H x y :=
  hammingDist_comp (fun i a => a + z i) (fun _ => add_left_injective _)

lemma H_step : H x (x + y) = wt y := by
  simpa [H, wt_eq, add_comm y x, hammingDist_comm (0 : Word n b) y] using H_offset 0 y x

lemma cut {p q : ℕ} (h : wt x ≤ p + q) :
    ∃ a b, wt a ≤ p ∧ wt b ≤ q ∧ a + b = x := by
  obtain ⟨s, _, sub, e⟩ := exists_subsuperset_card_eq
    (empty_subset (supp x)) (n := min p (wt x)) (by simp) (min_le_right ..)
  let a : Word n b := fun i => if i ∈ s then x i else 0
  let c : Word n b := fun i => if i ∈ s then 0 else x i
  refine ⟨a, c, ?_, ?_, ?_⟩
  · have t : supp a ⊆ s := by intro i; by_cases u : i ∈ s <;> simp [supp, a, u]
    exact (card_le_card t).trans (by omega)
  · have t : supp c ⊆ supp x \ s := by intro i; by_cases u : i ∈ s <;> simp [supp, c, u]
    apply (card_le_card t).trans
    rw [card_sdiff_of_subset sub, e]
    unfold wt at *
    omega
  · ext i; by_cases u : i ∈ s <;> simp [a, c, u]

lemma partition (k m : ℕ) (h : wt x ≤ k * m) :
    ∃ a : Fin k → Word n b, (∀ i, wt (a i) ≤ m) ∧ ∑ i, a i = x := by
  induction k generalizing x with
  | zero =>
    have t : x = 0 := by simpa [wt_eq, H] using h
    exact ⟨0, fun i => Fin.elim0 i, by simp [t]⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨y, z, hy, hz, e⟩ := cut x h
    obtain ⟨a, ha, rfl⟩ := ih y hy
    exact ⟨Fin.cons z a, Fin.cases hz ha,
      by rw [Fin.sum_univ_succ]; simpa using (add_comm _ _).trans e⟩

/-- Possible steps, parameterized by translations of limited symbol weight. -/
abbrev Ports (n b m : ℕ) := {a : Word n b // wt a ≤ m}

lemma degree (m : ℕ) :
    Fintype.card (Ports n b m) ≤ 2 ^ (n + b * m) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun x : Ports n b m => supp x.val)), Fintype.card_sigma]
  have fiber (s : Finset (Fin n)) :
      Fintype.card {x : Ports n b m // supp x.val = s} ≤ 2 ^ (b * m) := by
    rcases isEmpty_or_nonempty {x : Ports n b m // supp x.val = s} with em | ⟨⟨z, e⟩⟩
    · simp
    apply le_trans (b := Fintype.card (s → Symbol b))
    · refine Fintype.card_le_of_injective (fun x i => x.val.val i) ?_
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      by_cases u : i ∈ s
      · exact congrFun h ⟨i, u⟩
      · have a : i ∉ supp x.val := hx ▸ u
        have b : i ∉ supp y.val := hy ▸ u
        simp [supp] at a b
        exact a.trans b.symm
    · have l : s.card ≤ m := by rw [← e]; exact z.property
      calc
        _ = 2 ^ (b * s.card) := by simp [Symbol, pow_mul]
        _ ≤ _ := by gcongr
  simpa [pow_add] using sum_le_card_nsmul univ _ _ (fun s _ => fiber s)

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
