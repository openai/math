module

public import OAI.NumberTheory.BSD.AG.FMat.Mul
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# FMat contraction

Linear evaluation by summing coordinate wise linear maps. For width pairings in
the BSD rank proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.FMat

lemma On.support_subset {m n R : Type*} [Zero R]
    {A : FMat m n R} {s : Finset m} {t : Finset n} (hA : A.On s t) :
    Function.support (fun p : m × n => A p.1 p.2) ⊆ ↑(s ×ˢ t) := by
  intro p hp
  exact Finset.mem_product.mpr
    ⟨Classical.byContradiction fun h => hp (hA.1 h),
     Classical.byContradiction fun h => hp (hA.2 h)⟩

variable {m n S R V : Type*} [CommSemiring S] [Semiring R] [Module S R]
  [AddCommMonoid V] [Module S V]

variable (S) in
def flatten : FMat m n R →ₗ[S] (m × n →₀ R) where
  toFun A := Finsupp.ofSupportFinite (fun p => A p.1 p.2) (by
    obtain ⟨s, t, h⟩ := A.exists_on
    exact (s ×ˢ t).finite_toSet.subset h.support_subset)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

variable (S) in
@[simp] lemma flatten_apply (A : FMat m n R) (p : m × n) :
    flatten S A p = A p.1 p.2 := rfl

variable (S) in
lemma flatten_single (i : m) (j : n) (r : R) :
    flatten S (single i j r) = Finsupp.single (i, j) r := by
  classical
  ext ⟨i', j'⟩
  simp [single_apply, Finsupp.single_apply, eq_comm]

lemma On.support_flatten_subset {A : FMat m n R} {s : Finset m} {t : Finset n}
    (hA : A.On s t) : (flatten S A).support ⊆ s ×ˢ t := by
  intro p hp
  exact hA.support_subset (a := p) (Finsupp.mem_support_iff.mp hp)

def contract (f : m → n → R →ₗ[S] V) : FMat m n R →ₗ[S] V :=
  (Finsupp.lsum S (Function.uncurry f)).comp (flatten S)

@[simp] lemma contract_single (f : m → n → R →ₗ[S] V) (i : m) (j : n) (r : R) :
    contract f (single i j r) = f i j r := by
  rw [contract, LinearMap.comp_apply, flatten_single, Finsupp.lsum_single]
  rfl

lemma contract_eq_sum (f : m → n → R →ₗ[S] V)
    {A : FMat m n R} {s : Finset m} {t : Finset n} (hA : A.On s t) :
    contract f A = ∑ i ∈ s, ∑ j ∈ t, f i j (A i j) := by
  rw [contract, LinearMap.comp_apply, Finsupp.lsum_apply,
    Finsupp.sum_of_support_subset _ hA.support_flatten_subset _ (fun _ _ => map_zero _),
    Finset.sum_product]
  rfl

end OAI.NumberTheory.BSD.FMat
