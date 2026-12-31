module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Base change of spectral projections

For measurements W:projection. Scalar-linear projections extend by base change
(in particular localization, quotients), retaining all cell calculus including
the product-support rule.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts

open TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {A : Type*} [CommRing A]

@[expose] public def ScalarLinear (P : CellCuts E A)
    (R : Type*) [CommRing R] [Algebra R A] : Prop :=
  ∀ c (r : R) x, P.proj c (r • x) = r • P.proj c x

namespace ScalarLinear

variable {R : Type*} [CommRing R] [Algebra R A]
variable {P : CellCuts E A} (hP : P.ScalarLinear R)
variable (S : Type*) [CommRing S] [Algebra R S]

private def extend (c : Cell E) : (S ⊗[R] A) →ₗ[S] S ⊗[R] A :=
  LinearMap.baseChange S
    ({ P.proj c with map_smul' := hP c } : A →ₗ[R] A)

private lemma extend_tmul (c : Cell E) (a : S) (x : A) :
    hP.extend S c (a ⊗ₜ x) = a ⊗ₜ P.proj c x := rfl

private lemma tmul_prod {ι : Type} (s : Finset ι) (v : ι → S) (w : ι → A) :
    (∏ i ∈ s, v i ⊗ₜ[R] w i) = (∏ i ∈ s, v i) ⊗ₜ[R] (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Algebra.TensorProduct.tmul_mul_tmul,
      Finset.prod_insert hi, Finset.prod_insert hi]

private lemma vanish {ι : Type} (s : Finset ι) {c : ι → Cell E} {d : Cell E}
    {x : ι → S ⊗[R] A}
    (hx : ∀ i ∈ s, hP.extend S (c i) (x i) = x i)
    (hd : ∀ z : ι → E, (∀ i ∈ s, z i ∈ c i) → (∑ i ∈ s, z i) ∉ d) :
    hP.extend S d (∏ i ∈ s, x i) = 0 := by
  classical
  choose k a y eq using fun i => exists_sum_tmul_eq (x i)
  have hx' i (hi : i ∈ s) :
      x i = ∑ j, a i j ⊗ₜ[R] P.proj (c i) (y i j) := by
    rw [← hx i hi, eq, map_sum]
    rfl
  rw [Finset.prod_congr rfl hx', Finset.prod_sum, map_sum]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [tmul_prod, extend_tmul]
  let z i := if hi : i ∈ s then P.proj (c i) (y i (f i hi)) else 0
  have hz (i : s) (_ : i ∈ s.attach) :
      P.proj (c i) (y i (f i i.property)) = z i := by simp only [z, dite_eq_left i.property]
  rw [Finset.prod_congr rfl hz, Finset.prod_attach, P.prod_disjoint s _ hd, tmul_zero]
  intro i hi
  simp only [z, dite_eq_left hi]
  exact P.on_proj ..

public section

/-- Extended projections. -/
def baseChange : CellCuts E (S ⊗[R] A) where
  proj c := (hP.extend S c).toAddMonoidHom
  proj_top x := by
    change hP.extend S ⊤ x = x
    induction x with
    | tmul => rw [extend_tmul, proj_top]
    | add _ _ i j => rw [map_add, i, j]
  proj_bot x := by
    change hP.extend S ⊥ x = 0
    induction x with
    | tmul => rw [extend_tmul, proj_bot, tmul_zero]
    | add _ _ i j => rw [map_add, i, j, add_zero]
  proj_proj c d x := by
    change hP.extend S c (hP.extend S d x) = hP.extend S _ x
    induction x with
    | tmul => rw [extend_tmul, extend_tmul, extend_tmul, proj_proj]
    | add _ _ i j => rw [map_add, map_add, map_add, i, j]
  sum_proj {ι s f c} hs x := by
    change ∑ i ∈ s, hP.extend S (f i) x = hP.extend S c x
    induction x with
    | tmul => simp only [extend_tmul, ← tmul_sum, P.sum_proj hs]
    | add _ _ i j => simp only [map_add, Finset.sum_add_distrib, i, j]
  prod_disjoint := hP.vanish S

theorem baseChange_tmul (c : Cell E) (a : S) (x : A) :
    (hP.baseChange S).proj c (a ⊗ₜ x) = a ⊗ₜ P.proj c x :=
  hP.extend_tmul S c a x

theorem linear_baseChange : (hP.baseChange S).ScalarLinear S :=
  fun c r x => (hP.extend S c).map_smul r x

/-- Base change preserves the common-range rule (apply both ways). -/
theorem on_baseChange {Q : CellCuts E A} (hQ : Q.ScalarLinear R) {c d}
    (h : ∀ x, P.On c x → Q.On d x)
    {x} (hx : (hP.baseChange S).On c x) : (hQ.baseChange S).On d x := by
  rw [← hx.proj_eq]
  clear hx
  induction x with
  | tmul a x =>
    rw [On, baseChange_tmul, baseChange_tmul, (h _ (P.on_proj c x)).proj_eq]
  | add _ _ i j => rw [map_add]; exact i.add j

end

end ScalarLinear
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts
