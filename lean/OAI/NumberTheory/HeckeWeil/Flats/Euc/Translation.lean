module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Cube
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Translation energies on binary groups. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open scoped BigOperators

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma around (f : G → ℝ) (a : G) : (𝔼 x, f (x + a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma pairs (f : G → G → ℝ) :
    (𝔼 x, 𝔼 y, f x y) = 𝔼 a, 𝔼 x, f x (x + a) := by
  symm
  rw [expect_comm]
  exact expect_congr rfl (fun x _ =>
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl))

/-- Quadruple inequality for a squared distance. -/
structure Square {S : Type} (d : S → S → ℝ) : Prop where
  self (x) : d x x = 0
  comm (x y) : d x y = d y x
  quad (a b c e) : d a b + d c e ≤ d a c + d b c + d b e + d a e

/-- Translation energy at increment `a` (taking `d` the squared distance). -/
def shift (d : G → G → ℝ) (a : G) := 𝔼 x, d x (x + a)

/-- Subadditive: in a binary group, averaging `quad` on a parallelogram of increments `a` and
`b` gives equal energies for both diagonals. -/
lemma Square.subadd {d : G → G → ℝ} (h : Square d) (bit : ∀ a : G, a + a = 0)
    (a b : G) : shift d (a + b) ≤ shift d a + shift d b := by
  have s (x) :
      d x (x + (a + b)) + d (x + a) (x + a + (a + b)) ≤
      d x (x + a) + d (x + a) (x + a + b) + d (x + b) (x + b + a) + d x (x + b) := by
    rw [add_assoc x a (a + b), ← add_assoc a, bit, zero_add,
      add_assoc x, add_assoc x b a, add_comm b a, h.comm (x + a) (x + (a + b)),
      h.comm (x + b) (x + (a + b))]
    exact h.quad ..
  have sum := expect_le_expect (s := univ) (fun x _ => s x)
  simp only [expect_add_distrib,
    around (fun x => d x (x + (a + b))) a, around (fun x => d x (x + a)) b,
    around (fun x => d x (x + b)) a] at sum
  unfold shift
  linarith

lemma Square.grid {d : G → G → ℝ} (h : Square d) (bit : ∀ a : G, a + a = 0)
    {ι : Type} (f : ι → G) (s : Finset ι) :
    shift d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, shift d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shift, h.self]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h.subadd bit ..).trans (add_le_add le_rfl ih)

/-- Squared jump of a scalar function. -/
def jump {S : Type} (f : S → ℝ) (x y : S) := (f x - f y) ^ 2

lemma square_jump {S : Type} (f : S → ℝ) : Square (jump f) where
  self := by simp [jump]
  comm := by intros; unfold jump; ring
  quad a b c e := by
    unfold jump
    linear_combination sq_nonneg (f a + f b - f c - f e)

/-- Squared wire distance. -/
def hop {S : Type} (p : Price ℚ S) (x y : S) := p.d x y ^ 2

lemma square_hop [Laws] {S : Type} (p : Price ℚ S) : Square (hop p) where
  self := by simp [hop, d_self]
  comm := by intros; unfold hop; rw [d_comm]
  quad := d_quad p

/-- Mean absolute deviation. -/
def scatter {S : Type} [Fintype S] (f : S → ℝ) := 𝔼 x, |f x - (𝔼 y, f y)|

lemma scatter_le {f : G → ℝ} {e : ℝ}
    (h : ∀ a, (𝔼 x, |f x - f (x + a)|) ≤ e) : scatter f ≤ e := by
  calc
    _ ≤ 𝔼 x, 𝔼 y, |f x - f y| := expect_le_expect (fun x _ => by
      simpa [expect_sub_distrib] using (abs_expect_le univ (fun y => f x - f y)))
    _ ≤ _ := by rw [pairs]; exact expect_le univ_nonempty (fun a _ => h a)

lemma find_near {ι S : Type} [Fintype ι] [Fintype S] [Nonempty S]
    (f : ι → S → ℝ) {e : ℝ} (h : ∀ i, scatter (f i) ≤ e) :
    ∃ x, ∀ i, |f i x - (𝔼 y, f i y)| ≤ Fintype.card ι * e := by
  have b : (𝔼 x, ∑ i, |f i x - (𝔼 y, f i y)|) ≤ Fintype.card ι * e := by
    rw [expect_sum_comm]
    apply (sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans
    simp
  obtain ⟨x, _, t⟩ := exists_le_of_expect_le univ_nonempty b
  exact ⟨x, fun i => (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ i)).trans t⟩

lemma scatter_shift (f : G → ℝ) (a : G) :
    scatter (fun x => f (x + a)) = scatter f := by
  unfold scatter
  rw [around]
  exact around (fun x => |f x - _|) _

end OAI.NumberTheory.HeckeWeil.Flats.Euc
