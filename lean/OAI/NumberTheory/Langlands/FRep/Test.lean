module

public import OAI.NumberTheory.Langlands.FRep.Defs
import Mathlib.RingTheory.Flat.Basic

/-!
# Polynomial tests: rank after evaluating a polynomial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Polynomial Module

variable {k : Type} [Field k] {G : Type*} [Group G]

/-- Rank of a polynomial on the action. -/
def testRank (V : FRep k G) (g : G) (p : k[X]) : ℕ :=
  finrank k (LinearMap.range (aeval (V.ρ g) p))

variable (V : FRep k G) (g : G) (p : k[X])

theorem testRank_one : V.testRank g 1 = V.dim := by
  rw [testRank, map_one, End.one_eq_id, LinearMap.range_id, finrank_top]
  rfl

theorem testRank_zero : V.testRank g 0 = 0 := by
  simp [testRank]

theorem intertwine_aeval {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) {A : End k V} {B : End k W}
    (h : ∀ x, f (A x) = B (f x)) (p : k[X]) (x : V) :
    f ((aeval A p) x) = (aeval B p) (f x) := by
  induction p using Polynomial.induction_on' generalizing x with
  | add p q hp hq =>
      rw [map_add, LinearMap.add_apply, map_add, hp, hq, map_add, LinearMap.add_apply]
  | monomial n a =>
      induction n generalizing x with
      | zero => simp
      | succ n ih =>
          rw [← monomial_mul_X, map_mul, map_mul, aeval_X, aeval_X, End.mul_apply,
              End.mul_apply, ih, h]

theorem Iso.testRank {V W : FRep k G} (h : V.Iso W) :
    V.testRank g p = W.testRank g p := by
  obtain ⟨e⟩ := h
  have : e.toLinearEquiv.toLinearMap.comp (aeval (V.ρ g) p) =
      (aeval (W.ρ g) p).comp e.toLinearEquiv.toLinearMap :=
    LinearMap.ext (intertwine_aeval _ (LinearMap.congr_fun (e.isIntertwining' g)) p)
  rw [FRep.testRank, FRep.testRank, ← e.toLinearEquiv.range_comp (aeval (W.ρ g) p),
    ← this, LinearMap.range_comp, LinearEquiv.finrank_map_eq]

theorem aeval_pi {ι : Type} [Finite ι] (V : ι → FRep k G) (x : ∀ i, V i) (i : ι) :
    aeval ((pi V).ρ g) p x i = aeval ((V i).ρ g) p (x i) :=
  intertwine_aeval (LinearMap.proj i) (A := (pi V).ρ g) (B := (V i).ρ g) (fun _ => rfl) p x

theorem testRank_pi {ι : Type} [Fintype ι] (V : ι → FRep k G) :
    (pi V).testRank g p = ∑ i, (V i).testRank g p := by
  let f : LinearMap.range (aeval ((pi V).ρ g) p) →ₗ[k]
      (∀ i, LinearMap.range (aeval ((V i).ρ g) p)) := {
    toFun := fun y i => ⟨y.val i, by
      obtain ⟨_,x,rfl⟩ := y
      exact ⟨_, (aeval_pi g p V x i).symm⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  simp only [testRank]
  rw [← finrank_pi_fintype]
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  · intro x
    choose y hy using (fun i => (x i).property)
    refine ⟨⟨_, y, rfl⟩, funext fun i => Subtype.ext ?_⟩
    exact (aeval_pi g p V y i).trans (hy i)

theorem testRank_copies (n : ℕ) :
    (V.copies n).testRank g p = n * V.testRank g p := by
  simp [copies, testRank_pi]

theorem testRank_eq_zero : V.testRank g p = 0 ↔ aeval (V.ρ g) p = 0 := by
  rw [testRank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

theorem testRank_smul {a : k} (ha : a ≠ 0) :
    V.testRank g (a • p) = V.testRank g p := by
  rw [testRank, testRank, map_smul, LinearMap.range_smul _ _ ha]

variable (l : Type) [Field l]

theorem finrank_range_baseChange [Algebra k l]
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (f : V →ₗ[k] W) :
    finrank l (f.baseChange l).range = finrank k f.range := by
  have e : f = f.range.subtype.comp f.rangeRestrict := rfl
  conv_lhs => rw [e, LinearMap.baseChange_comp, LinearMap.range_comp]
  rw [LinearMap.range_eq_top.mpr
    (LinearMap.baseChange_surjective l f.surjective_rangeRestrict),
    Submodule.map_top, LinearMap.finrank_range_of_inj, finrank_baseChange]
  exact Flat.lTensor_preserves_injective_linearMap _ f.range.injective_subtype

theorem testRank_baseChange [Algebra k l] :
    (V.baseChange l).testRank g (p.map (algebraMap k l)) = V.testRank g p := by
  rw [testRank, testRank]
  let e := End.baseChangeHom k l V
  change finrank l (LinearMap.range (aeval (e (V.ρ g)) _)) = _
  rw [aeval_map_algebraMap, aeval_algHom_apply]
  exact finrank_range_baseChange ..

variable {l} in
theorem testRank_map (σ : k →+* l) :
    (V.map σ).testRank g (p.map σ) = V.testRank g p :=
  letI := σ.toAlgebra
  V.testRank_baseChange g p l

end OAI.NumberTheory.Langlands.FRep
