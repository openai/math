module

public import OAI.CategoryTheory.Langlands.TensorAll
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.Algebra.BigOperators.Finprod

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

lemma Shape.len_eval (s : Shape) (X : s.pos → C) :
    len C (s.eval X) = ∏ i, len C (X i) := by
  induction s with
  | one =>
    change len C (tUnit C) = ∏ i : Empty, len C (X i)
    simp
  | leaf =>
    change len C (X ()) = ∏ i : Unit, len C (X i)
    simp
  | pair s t ih jh =>
    rw [Shape.eval_pair, len_tObj, ih, jh]
    exact (Fintype.prod_sum_type (fun i => len C (X i))).symm

lemma len_tAll {I : Type*} [Fintype I] (X : I → C) :
    len C (tAll X) = ∏ i, len C (X i) :=
  (Shape.len_eval ..).trans ((tAll.index I).prod_comp (fun i => len C (X i)))

lemma len_tAll' {I : Type*} [Finite I] (X : I → C) :
    len C (tAll X) = ∏ᶠ i, len C (X i) := by
  let := Fintype.ofFinite I
  rw [len_tAll, finprod_eq_prod_of_fintype]

end OAI.NumberTheory.Langlands
