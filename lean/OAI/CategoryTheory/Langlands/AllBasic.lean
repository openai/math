module

public import OAI.CategoryTheory.Langlands.TensorAll
public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Algebra.BigOperators.Finprod
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.CohNat
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import Mathlib.LinearAlgebra.Multilinear.Basic

public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {I J : Type*} [Finite I] [Finite J]
  {X Y : I → C}

lemma tAllPerm_nat (f : ∀ i, Mor (X i) (Y i)) (e : J ≃ I) :
    tAllMap f ≫ₐ (tAllPerm Y e).hom =
      (tAllPerm X e).hom ≫ₐ tAllMap (fun j => f (e j)) :=
  (tAll.perm e).coh_nat f

lemma tAllPeel_nat (f : ∀ i, Mor (X i) (Y i)) (i : I) :
    tAllMap f ≫ₐ (tAllPeel Y i).hom =
      (tAllPeel X i).hom ≫ₐ f i ⊗ₐ tAllMap (fun j : {j // j ≠ i} => f j) :=
  (tAll.peel i).coh_nat f

lemma tAllMap_zero (f : ∀ i, Mor (X i) (Y i)) (i : I) (h : f i = 0) :
    tAllMap f = 0 := by
  rw [← (tAllPeel Y i).hom_isIso.cancel_right, tAllPeel_nat, h]
  simp

lemma tAllMap_update_add [DecidableEq I] (f : ∀ i, Mor (X i) (Y i)) (i : I)
    (a b : Mor (X i) (Y i)) :
    tAllMap (Function.update f i (a + b)) =
      tAllMap (Function.update f i a) + tAllMap (Function.update f i b) := by
  rw [← (tAllPeel Y i).hom_isIso.cancel_right, Mor.add_seq,
    tAllPeel_nat, tAllPeel_nat, tAllPeel_nat]
  have h (j : {j // j ≠ i}) (c) : Function.update f i c j = f j :=
    Function.update_of_ne j.2 _ _
  simp [h, add_tMap, Mor.seq_add]

private def tAllMapLinear (X Y : I → C) :
    MultilinearMap ℤ (fun i => Mor (X i) (Y i)) (Mor (tAll X) (tAll Y)) where
  toFun := tAllMap
  map_update_add' := tAllMap_update_add
  map_update_smul' f i n x := by
    let h : Mor (X i) (Y i) →+ Mor (tAll X) (tAll Y) :=
      AddMonoidHom.mk' (fun y => tAllMap (Function.update f i y)) (tAllMap_update_add f i)
    exact map_zsmul h n x

lemma tAllMap_zsmul {J : Type*} [Fintype J] {W Z : J → C}
    (r : J → ℤ) (f : ∀ j, Mor (W j) (Z j)) :
    tAllMap (fun j => r j • f j) = (∏ j, r j) • tAllMap f :=
  (tAllMapLinear W Z).map_smul_univ r f

-- Avoid redundant [Finite I] by using finsum.
lemma tAllMap_finsum {K : I → Type*} [∀ i, Finite (K i)]
    (f : ∀ i, K i → Mor (X i) (Y i)) :
    tAllMap (fun i => ∑ᶠ k, f i k) =
      ∑ᶠ k : ∀ i, K i, tAllMap (fun i => f i (k i)) := by
  classical
  let := Fintype.ofFinite I
  let := fun i => Fintype.ofFinite (K i)
  simp only [finsum_eq_sum_of_fintype]
  exact (tAllMapLinear X Y).map_sum f

/-- The tensor product of biproducts. -/
@[expose] def tAllBipro {K : I → Type*} [∀ i, Finite (K i)] {Z : ∀ i, K i → C}
    (P : ∀ i, BiproData (Z i)) :
    BiproData (fun k : ∀ i, K i => tAll fun i => Z i (k i)) where
  obj := tAll (fun i => (P i).obj)
  incl k := tAllMap fun i => (P i).incl (k i)
  proj k := tAllMap fun i => (P i).proj (k i)
  diag k := by simp [← tAllMap_seq, BiproData.diag]
  off {k k'} h := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [← tAllMap_seq]
    exact tAllMap_zero _ i ((P i).off hi)
  ext_out {Y f g} h := by
    classical
    let := fun i => Fintype.ofFinite (K i)
    let := Fintype.ofFinite (∀ i, K i)
    have e := tAllMap_finsum (fun i j => (P i).proj j ≫ₐ (P i).incl j)
    simp only [finsum_eq_sum_of_fintype, BiproData.total, tAllMap_aid, tAllMap_seq] at e
    rw [← Mor.aid_seq f, ← Mor.aid_seq g, e, Mor.sum_seq, Mor.sum_seq]
    simp only [Mor.seq_assoc, h]

end OAI.CategoryTheory.Langlands
