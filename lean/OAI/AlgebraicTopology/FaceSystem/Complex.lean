module

public import OAI.AlgebraicTopology.AugmentedComplex.DirectSum
public import OAI.AlgebraicTopology.AugmentedComplex.Homotopy
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Fin

namespace OAI

@[expose] public section

/-!
# Alternating face complex of sets of cells including with zero vertices

`FaceSystem` supplies semi-simplicial identities including augmentation. Use the involution
`(i,j) ↔ (i.succAbove j, j.predAbove i)`.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology
universe u v w w'
structure FaceSystem where
  C : ℕ → Type u
  face : ∀ {n}, Fin (n+1) → C (n+1) → C n
  face_comm : ∀ {n} (i : Fin (n+2)) (j : Fin (n+1)) (x : C (n+2)),
    face (j.predAbove i) (face (i.succAbove j) x) = face j (face i x)
namespace FaceSystem
open Function LinearMap AugmentedComplex
variable (A : FaceSystem.{u}) {B : FaceSystem.{v}} (k : Type w) [CommRing k]
variable {n : ℕ}
abbrev Chains (n) := A.C n →₀ k
theorem ext_basis {X : Type*} [AddCommGroup X] [Module k X] {f g : Chains A k n →ₗ[k] X}
 (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro x r; rw [show Finsupp.single x r = r • Finsupp.single x (1 : k) by simp, map_smul, map_smul, h x]

def δ {n : ℕ} : A.Chains k (n+1) →ₗ[k] A.Chains k n :=
  Finsupp.linearCombination k fun x => ∑ i : Fin (n+1), (-1 : k) ^ (i : ℕ) • Finsupp.single (A.face i x) 1
lemma δ_axis (x : A.C (n+1)) : A.δ k (Finsupp.single x 1) =∑ i : Fin (n+1),
    (-1 : k)^(i : ℕ) • Finsupp.single (A.face i x) 1 := by
  rw [δ, Finsupp.linearCombination_single, one_smul]

lemma alternate (i : Fin (n+1)) (j : Fin n) :
    (-1 : k)^((i.succAbove j) : ℕ)*(-1)^((j.predAbove i) : ℕ) =
    -((-1)^ (i : ℕ) * (-1)^ (j : ℕ)) := by
  rcases lt_or_ge j.castSucc i with h|h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]; simp only [Fin.val_castSucc]
    have J : i ≠ 0 := Fin.ne_zero_of_lt h; have I := congrArg Fin.val (Fin.succ_pred i J)
    change (-1 : k)^ (j : ℕ) * (-1)^((i.pred J) : ℕ) = _
    have T : (-1 : k)^(i : ℕ) = (-1)^ ((i.pred J) : ℕ) * (-1) := (congrArg (fun x => (-1 : k)^x) I.symm).trans (pow_succ ..)
    rw [T, mul_neg, mul_one, neg_mul, neg_neg, mul_comm]
  rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]; simp only [Fin.val_succ, Fin.coe_castPred, pow_succ, mul_neg, mul_one, neg_mul]
  rw [mul_comm]

lemma boundary_squared : (A.δ k (n:=n)) ∘ₗ A.δ k=0 := by
  apply ext_basis A k; intro x; change A.δ k (A.δ k (Finsupp.single x 1)) = 0
  rw [δ_axis, map_sum]; simp_rw [map_smul, δ_axis, Finset.smul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  apply Finset.sum_ninvolution (fun (ij : Fin (n+2) × Fin (n+1)) => (ij.1.succAbove ij.2, ij.2.predAbove ij.1))
  · rintro ⟨i, j⟩; exact (show (-1 : k)^ (i : ℕ) • ((-1 : k)^ (j : ℕ) • (Finsupp.single (A.face j (A.face i x)) (1 : k))) +
       (-1 : k)^ ((i.succAbove j) : ℕ) • ((-1 : k)^ ((j.predAbove i) : ℕ) • (Finsupp.single (A.face _ (A.face (i.succAbove j) x)) (1 : k))) = 0 by
       rw [A.face_comm i j x, smul_smul, smul_smul, alternate k i j, neg_smul, add_neg_cancel])
  · rintro ⟨i, j⟩ _ e; exact Fin.succAbove_ne _ _ (congrArg Prod.fst e)
  · intro; apply Finset.mem_univ
  rintro ⟨i, j⟩; exact Prod.ext (Fin.succAbove_succAbove_predAbove ..) (Fin.predAbove_predAbove_succAbove ..)

@[implicit_reducible] def chain : AugmentedComplex.{w, max u w} k :=
  { M := A.Chains k, d := A.δ k, sq := fun x => DFunLike.congr_fun (A.boundary_squared k) x }

-- expose linearity and face in `AugmentedComplex.M`.
variable {A k} {X : Type w'} [AddCommGroup X] [Module k X]
abbrev basisVector (x : A.C n) : (A.chain k).M n := Finsupp.single x 1
lemma d_basis (x : A.C (n+1)) : (A.chain k).d (basisVector x) =∑ i : Fin (n+1),
    (-1 : k)^(i : ℕ) • basisVector (A.face i x) :=
  A.δ_axis k x

def linearExtension (f : A.C n → X) : (A.chain k).M n →ₗ[k] X := Finsupp.linearCombination k f
lemma free_on (f : A.C n → X) (x : A.C n) : (linearExtension f : (A.chain k).M n →ₗ[k] X)
    (basisVector x)=f x := by
  change Finsupp.linearCombination k f (Finsupp.single _ 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
lemma ext_chainMap {f g : (A.chain k).M n →ₗ[k] X}
    (h : ∀ x : A.C n, f (basisVector x)=g (basisVector x)) : f=g := ext_basis A k h

def map {f : ∀ n, A.C n → B.C n}
    (h : ∀ n (i : Fin (n+1)) (x), B.face i (f (n+1) x) = f n (A.face i x)) : Hom (A.chain k)
    (B.chain k) := by
  let l (n) : (A.chain k).M n →ₗ[k] (B.chain k).M n := linearExtension (fun x => basisVector (f n x))
  refine ⟨l _, fun {n} x => DFunLike.congr_fun (show (B.chain k).d ∘ₗ l (n+1)=l n ∘ₗ (A.chain k).d from ?_) x⟩
  apply ext_chainMap; intro x
  simp_rw [LinearMap.comp_apply, l, free_on, d_basis, map_sum, map_smul, free_on, h]
lemma map_on {f : ∀ n, A.C n → B.C n}
    {h : ∀ n (i : Fin (n+1)) x, B.face i (f (n+1) x) = f n (A.face i x)} (x : A.C n) :
   (map (k := k) h).f (basisVector x) = basisVector (f n x) := free_on (fun x => (basisVector (f n x) : (B.chain k).M n)) x
end FaceSystem
end AlgebraicTopology

end

end

end OAI
