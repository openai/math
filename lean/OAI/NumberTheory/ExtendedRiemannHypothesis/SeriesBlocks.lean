module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.PiTopology

@[expose] public section

set_option autoImplicit false
noncomputable section
open Function

variable {σ τ R : Type*}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

/-- Glue two multi-indices. -/
def sumIndex : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (σ ⊕ τ →₀ ℕ) where
  toEquiv := Finsupp.sumFinsuppEquivProdFinsupp.symm
  map_add' x y := by ext i; cases i <;> rfl

@[simp] lemma sumIndex_inl (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inl i) = x.1 i := rfl
@[simp] lemma sumIndex_inr (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inr i) = x.2 i := rfl

lemma sumIndex_zero (i : σ →₀ ℕ) (j : τ →₀ ℕ) : sumIndex (i, j) = 0 ↔ i = 0 ∧ j = 0 := by
  rw [EmbeddingLike.map_eq_zero_iff]
  simp

open Finset in
private lemma antidiag [DecidableEq σ] [DecidableEq τ] [AddCommMonoid R]
    (i : σ →₀ ℕ) (j : τ →₀ ℕ) (f : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) → R) :
    ∑ p ∈ antidiagonal (sumIndex (i, j)), f p =
      ∑ a ∈ antidiagonal i, ∑ b ∈ antidiagonal j,
        f (sumIndex (a.1, b.1), sumIndex (a.2, b.2)) := by
  symm; rw [← sum_product']

  refine sum_equiv ((Equiv.prodProdProdComm ..).trans
    (Equiv.prodCongr sumIndex.toEquiv sumIndex.toEquiv)) ?_ (fun _ _ ↦ rfl)
  simp [← map_add]

section
variable [CommSemiring R]

def sumFn (f : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries σ (MvPowerSeries τ R) :=
  fun i j ↦ coeff (sumIndex (i, j)) f

/-- Two blocks of variables, with the first block outermost. -/
def sumEquiv : MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  toFun := sumFn
  invFun g k := coeff (sumIndex.symm k).2 (coeff (sumIndex.symm k).1 g)
  left_inv f := by
    ext k
    change f (sumIndex (sumIndex.symm k)) = f k
    rw [sumIndex.apply_symm_apply]
  right_inv g := by
    ext i j
    change g (sumIndex.symm (sumIndex (i, j))).1 (sumIndex.symm (sumIndex (i, j))).2 = g i j
    rw [sumIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext; intro i
    apply MvPowerSeries.ext; intro j
    conv => rhs; rw [coeff_mul, map_sum]; simp only [coeff_mul]
    exact (coeff_mul (sumIndex (i, j)) f g).trans (antidiag ..)
  commutes' r := by
    classical
    rw [algebraMap_apply, algebraMap_apply, algebraMap_apply]
    ext i j
    change coeff (sumIndex (i, j)) (C r) = coeff j (coeff i (C (C r)))
    simp only [coeff_C, sumIndex_zero]
    split_ifs <;> simp_all [coeff_C]

lemma ext_blocks {f g : MvPowerSeries σ (MvPowerSeries τ R)}
    (h : ∀ i j, coeff j (coeff i f) = coeff j (coeff i g)) : f = g :=
  ext (fun i ↦ ext (h i))

@[simp] lemma coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) R) (i j) :
    coeff j (coeff i (sumEquiv f)) = coeff (sumIndex (i, j)) f := rfl

@[simp] lemma coeff_sumEquiv_symm (f : MvPowerSeries σ (MvPowerSeries τ R)) (i j) :
    coeff (sumIndex (i, j)) (sumEquiv.symm f) = coeff j (coeff i f) := by
  rw [← coeff_sumEquiv, AlgEquiv.apply_symm_apply]

@[simp] lemma sumEquiv_C (x : R) : sumEquiv (σ := σ) (τ := τ) (C x) = C (C x) := by
  simpa [algebraMap_apply] using (sumEquiv (σ := σ) (τ := τ)).commutes x

@[simp] lemma sumEquiv_monomial (i : σ →₀ ℕ) (j : τ →₀ ℕ) (x : R) :
    sumEquiv (monomial (sumIndex (i, j)) x) = monomial i (monomial j x) := by
  classical
  apply ext_blocks; intro k l
  by_cases e : k = i <;> simp [coeff_monomial, e]

lemma sumIndex_single_left (i : σ) (k : ℕ) :
    sumIndex (Finsupp.single i k, (0 : τ →₀ ℕ)) = Finsupp.single (.inl i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]

lemma sumIndex_single_right (i : τ) (k : ℕ) :
    sumIndex ((0 : σ →₀ ℕ), Finsupp.single i k) = Finsupp.single (.inr i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]

@[simp] lemma sumEquiv_X_inl (i : σ) :
    sumEquiv (R := R) (τ := τ) (X (.inl i)) = X i := by
  rw [X, ← sumIndex_single_left, sumEquiv_monomial, X]
  change monomial _ (C 1) = _
  rw [map_one]

@[simp] lemma sumEquiv_X_inr (i : τ) :
    sumEquiv (R := R) (σ := σ) (X (.inr i)) = C (X i) := by
  rw [X, ← sumIndex_single_right, sumEquiv_monomial]
  rfl

@[simp] lemma renameEquiv_C (e : σ ≃ τ) (x : R) : renameEquiv R e (C x) = C x := rename_C ..
@[simp] lemma renameEquiv_X (e : σ ≃ τ) (i) : renameEquiv R e (X i) = X (e i) := rename_X ..

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
