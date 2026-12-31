module

public import OAI.LieTheory.Langlands.SubTor.HWDefs
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Evaluation on Lie algebra elements

Integral formal sums of exponentials as functions on `T.h`. They separate
formal sums by Dedekind independence.
-/

@[expose] public section

noncomputable section

open Function Module
open scoped RealInnerProductSpace
open Complex (I)
open Classical

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (T : SubTor G)

open AddMonoidAlgebra

/-- Evaluate an exponential polynomial at a Lie algebra element. -/
def eval (x : T.h) : ℤ[T.h] →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ T.h
    { toFun := fun m ↦ Complex.exp (⟪m.toAdd, x⟫ * I)
      map_one' := by simp
      map_mul' := by intros; simp [inner_add_left, add_mul, Complex.exp_add] }

@[simp]
lemma eval_single (x m : T.h) (a : ℤ) :
    T.eval x (single m a) = a * Complex.exp (⟪m, x⟫ * I) := by
  rw [eval, AddMonoidAlgebra.lift_single, zsmul_eq_mul]
  rfl

lemma eval_apply (x : T.h) (f : ℤ[T.h]) :
    T.eval x f = f.coeff.sum fun m a ↦ a * Complex.exp (⟪m, x⟫ * I) := by
  rw [eval, AddMonoidAlgebra.lift_apply]
  simp_rw [zsmul_eq_mul]
  rfl

open scoped Real in
lemma linearIndependent_exponentials :
    LinearIndependent ℂ (fun m x : T.h ↦ Complex.exp (⟪m, x⟫ * I)) := by
  let e (m : T.h) : Multiplicative T.h →* ℂ :=
    { toFun := fun x ↦ Complex.exp (⟪m, x.toAdd⟫ * I)
      map_one' := by simp
      map_mul' := by intros; simp [inner_add_right, add_mul, Complex.exp_add] }
  refine (linearIndependent_monoidHom (Multiplicative T.h) ℂ).comp e ?_
  intro m n h
  by_contra hn
  let x := (π / ⟪m - n, m - n⟫) • (m - n)
  have hx : ⟪m - n, x⟫ = π := by
    rw [real_inner_smul_right, div_mul_cancel₀]
    exact mt inner_self_eq_zero.mp (sub_ne_zero.mpr hn)
  have he : Complex.exp (⟪m, x⟫ * I) = Complex.exp (⟪n, x⟫ * I) :=
    DFunLike.congr_fun h (Multiplicative.ofAdd x)
  have hr : Complex.exp (⟪m - n, x⟫ * I) = 1 := by
    rw [inner_sub_left, Complex.ofReal_sub, sub_mul, Complex.exp_sub, he,
      div_self (Complex.exp_ne_zero _)]
  rw [hx, Complex.exp_pi_mul_I] at hr
  norm_num at hr

lemma eval_ext {f g : ℤ[T.h]} (h : ∀ x, T.eval x f = T.eval x g) : f = g := by
  let e := fun m x : T.h ↦ Complex.exp (⟪m, x⟫ * I)
  have he : LinearIndependent ℤ e :=
    T.linearIndependent_exponentials.restrict_scalars (smul_left_injective ℤ one_ne_zero)
  have eval_eq (p : ℤ[T.h]) (x : T.h) :
      Finsupp.linearCombination ℤ e p.coeff x = T.eval x p := by
    simp [Finsupp.linearCombination_apply, eval_apply, Finsupp.sum, e]
  apply AddMonoidAlgebra.coeff_injective
  apply he
  funext x
  rw [eval_eq, eval_eq, h]

lemma coeff_ofMultiset [DecidableEq T.h] (s : Multiset T.h) (m : T.h) :
    ((s.map fun n ↦ (single n 1 : ℤ[T.h])).sum).coeff m = s.count m := by
  induction s using Multiset.induction with
  | empty => simp
  | cons n s ih =>
    simp [Multiset.count_cons, ih, Finsupp.single_apply, eq_comm, add_comm]

lemma multiset_ext {s r : Multiset T.h}
    (h : ∀ x : T.h, (s.map fun m ↦ Complex.exp (⟪m, x⟫ * I)).sum =
      (r.map fun m ↦ Complex.exp (⟪m, x⟫ * I)).sum) :
    s = r := by
  let f := fun m : T.h ↦ (single m 1 : ℤ[T.h])
  have hf : (s.map f).sum = (r.map f).sum := by
    apply T.eval_ext
    intro x
    simpa [f, map_multiset_sum, Function.comp_def] using h x
  ext m
  have he : (s.count m : ℤ) = r.count m := by
    rw [← T.coeff_ofMultiset, ← T.coeff_ofMultiset, hf]
  exact_mod_cast he

lemma coeff_formalChar [DecidableEq T.h] (x : URep.Class G) (m : T.h) :
    (T.formalChar x).coeff m = (T.weights x).count m :=
  T.coeff_ofMultiset _ _

end OAI.LieTheory.Langlands.SubTor
