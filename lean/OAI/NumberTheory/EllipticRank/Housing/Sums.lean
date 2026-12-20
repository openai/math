module

public import OAI.NumberTheory.EllipticRank.Housing.Ratio
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace FS

variable {ι κ : Type*} [Finite ι] [Finite κ]

theorem const (r : ℝ) : ∑ᶠ _ : ι, r = Nat.card ι * r := by
  cases nonempty_fintype ι
  simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]

theorem prod (f : ι × κ → ℝ) : ∑ᶠ i, f i = ∑ᶠ i, ∑ᶠ j, f (i,j) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]

theorem sigma {J : ι → Type*} [∀ i, Finite (J i)]
    (f : Sigma J → ℝ) : ∑ᶠ i, f i = ∑ᶠ i, ∑ᶠ j, f ⟨i,j⟩ := by
  cases nonempty_fintype ι
  let (i : ι) := Fintype.ofFinite (J i)
  simp [finsum_eq_sum_of_fintype,Fintype.sum_sigma]

theorem comm (f : ι → κ → ℝ) : ∑ᶠ i, ∑ᶠ j, f i j = ∑ᶠ j, ∑ᶠ i, f i j := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

variable {f g : ι → ℝ}

theorem le (h : ∀ i, f i ≤ g i) : ∑ᶠ i, f i ≤ ∑ᶠ i, g i := by
  cases nonempty_fintype ι
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => h i

theorem nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ᶠ i, f i := by simpa using le h

theorem single_le (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ ∑ᶠ i, f i := by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)

end FS

variable {ι : Type*} [Finite ι] {f g : ι → ℝ} {a : ℝ}

theorem Up.fsum (h : ∀ i, Up a (f i) (g i)) :
    Up a (∑ᶠ i, f i) (∑ᶠ i, g i) := by
  cases nonempty_fintype ι
  simp only [finsum_eq_sum_of_fintype]
  exact Up.sum (fun i _ => h i)

theorem Close.fsum (h : ∀ i, Close a (f i) (g i)) :
    Close a (∑ᶠ i, f i) (∑ᶠ i, g i) :=
  ⟨Up.fsum fun i => (h i).up, Up.fsum fun i => (h i).down⟩

end OAI.NumberTheory.EllipticRank.Housing
