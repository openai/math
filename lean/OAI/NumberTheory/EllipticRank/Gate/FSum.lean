module
public import OAI.NumberTheory.EllipticRank.Gate.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace FSum

variable {I J M : Type*} [Finite I] [Finite J]

lemma le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : ∑ᶠ i, f i ≤ ∑ᶠ i, g i := by
  cases nonempty_fintype I
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => h i

lemma const (c : ℝ) : ∑ᶠ _ : I, c = Nat.card I * c := by
  cases nonempty_fintype I
  simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]

omit [Finite I] in
lemma div (f : I → ℝ) (c : ℝ) : ∑ᶠ i, f i / c = (∑ᶠ i, f i)/c := by
  simp only [div_eq_mul_inv, finsum_mul]

lemma upper {f : I → ℝ} (c) (h : ∀ i, f i ≤ c) : ∑ᶠ i, f i ≤ Nat.card I * c := by
  rw [← const]
  exact le h

lemma lower {f : I → ℝ} (c) (h : ∀ i, c ≤ f i) : Nat.card I * c ≤ ∑ᶠ i, f i := by
  rw [← const]
  exact le h

variable [AddCommMonoid M]

lemma equiv (e : I ≃ J) {f : I → M} {g : J → M} (h : ∀ i, f i = g (e i)) :
    ∑ᶠ i, f i = ∑ᶠ j, g j := by
  cases nonempty_fintype I; cases nonempty_fintype J
  simp only [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e f g h

lemma prod (f : I × J → M) :
    ∑ᶠ p, f p = ∑ᶠ i, ∑ᶠ j, f (i,j) := by
  cases nonempty_fintype I; cases nonempty_fintype J
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]

lemma comm (f : I → J → M) :
    ∑ᶠ i, ∑ᶠ j, f i j = ∑ᶠ j, ∑ᶠ i, f i j := by
  cases nonempty_fintype I; cases nonempty_fintype J
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
