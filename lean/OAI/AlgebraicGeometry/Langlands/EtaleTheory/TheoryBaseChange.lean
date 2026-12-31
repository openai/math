module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.TheoryScale
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.ContractionBase

import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Stability of some laws under coefficient field extension
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Filter

set_option autoImplicit false

open scoped TensorProduct
open Function

variable {R : Type} [Field R] (S : Type) [Field S] [Algebra R S]

namespace GAlg

variable {A B : GAlg R}

lemma baseChange_subsingleton (A : GAlg R) (i : ℕ) (h : Subsingleton (A i)) :
    Subsingleton (A.baseChange S i) :=
  inferInstanceAs (Subsingleton (S ⊗[R] A i))

lemma Point.baseChange (h : A.Point) : (A.baseChange S).Point :=
  ⟨h.1.baseChange S, fun i hi => A.baseChange_subsingleton S i (h.2 i hi)⟩

lemma BasisOver.baseChange {ι : Type} [Finite ι]
    {f : A.Hom B} {d : ι → ℕ} {v : ∀ i, B (d i)} (h : BasisOver f d v) :
    BasisOver (f.baseChange S) d (fun i => B.inc S (v i)) := by
  classical
  intro n
  let e := TensorProduct.piRight R S S (fun s : Slot d n => A s.j)
  refine (Bijective.of_comp_iff _ e.bijective).mp ?_
  refine bijective_tmul S (LinearMap.comp _ e.toLinearMap) _ (h n) ?_
  intro x
  have ex : e (1 ⊗ₜ x) = fun s => A.inc S (x s) := by
    rw [TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    rfl
  change expand (f.baseChange S) d _ n (e _) = B.inc S _
  rw [ex, expand_apply, expand_apply, map_sum]
  simp


lemma PowerBasis.baseChange {f : A.Hom B} {d : ℕ} {t : B 2} (h : PowerBasis f d t) :
    PowerBasis (f.baseChange S) d (B.inc S t) := by
  simpa only [PowerBasis, inc_pow] using BasisOver.baseChange S h

end GAlg

namespace HTheory

variable {K : Type} [Field K] {T : HTheory K R}

lemma Basic.baseChange (h : T.Basic) : (T.baseChange S).Basic where
  point := h.point.baseChange S
  connected s u := (h.connected s u).baseChange S
  pull_c s u f l := by rw [baseChange_c, baseChange_pull_inc, h.pull_c s u, baseChange_c]
  kunneth s u v sq := GAlg.kunneth_baseChange S (h.kunneth s u v sq)
  disjoint {ι} _ {X Y f} s u hf n := by
    classical
    let := Fintype.ofFinite ι
    let e := TensorProduct.piRight R S S (fun i => T.H (Y i) n)
    refine (Bijective.of_comp_iff' e.symm.bijective _).mp ?_
    refine GAlg.bijective_tmul S (e.symm.toLinearMap.comp _) _ (h.disjoint s u hf n) ?_
    intro x
    change e.symm _ = _
    rw [LinearEquiv.symm_apply_eq, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    exact funext fun i => T.baseChange_pull_inc S (f i) x

lemma Bundles.baseChange (h : T.Bundles) : (T.baseChange S).Bundles := by
  intro d X Y f l hd s u hf
  exact (h hd s u hf).baseChange S


private lemma chop {M N : Type 1} {ι : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [DecidableEq ι] (b : Module.Basis ι R S)
    (f : M →ₗ[R] N) (x : S ⊗[R] M) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b (f.baseChange S x) i =
    f (TensorProduct.equivFinsuppOfBasisLeft b x i) := by
  induction x <;> simp_all

set_option backward.isDefEq.respectTransparency.types false in
lemma Descent.baseChange {B E Z Y : Over (spec K)} {π : B ⟶ Y} {j : E ⟶ B} {p : E ⟶ Z}
    (h : T.Descent π j p) : (T.baseChange S).Descent π j p where
  injective n := GAlg.baseChange_injective S (h.injective n)
  lift {n} x a e := by
    classical
    let b := Module.Free.chooseBasis R S
    let D := fun X => TensorProduct.equivFinsuppOfBasisLeft (N := T.H X n) b
    have component i : T.pull j n (D B x i) = T.pull p n (D Z a i) := by
      unfold D
      rw [← chop, ← chop]
      rw [show (T.pull j n).baseChange S x = (T.pull p n).baseChange S a from e]
    choose y ey using fun i => h.lift _ _ (component i)
    refine ⟨∑ i ∈ (D B x).support, b i ⊗ₜ y i, ?_⟩
    change (T.pull π n).baseChange S _ = _
    erw [map_sum]
    simp only [LinearMap.baseChange_tmul, ey]
    simpa only [D, TensorProduct.equivFinsuppOfBasisLeft_symm_apply] using!
      (D B).symm_apply_apply x


set_option backward.isDefEq.respectTransparency.types false in
lemma Kills.baseChange {B E : Over (spec K)} {j : E ⟶ B} {s : QIdeal.Stamp B.left}
    (h : T.Kills j s) : (T.baseChange S).Kills j s := by
  classical
  intro m n e x hx
  let b := Module.Free.chooseBasis R S
  let D := TensorProduct.equivFinsuppOfBasisLeft (N := T.H B m) b
  have v i : T.pull j m (D x i) = 0 := by
    unfold D
    change (T.pull j m).baseChange S x = 0 at hx
    rw [← chop, hx]
    simp
  have eq : (∑ i ∈ (D x).support, b i • (T.H B).inc S (D x i)) = x := by
    simp only [GAlg.smul_inc]
    simpa only [D, TensorProduct.equivFinsuppOfBasisLeft_symm_apply] using! D.symm_apply_apply x
  conv_lhs => arg 1; rw [← eq]
  rw [map_sum, LinearMap.sum_apply, baseChange_c]
  refine Finset.sum_eq_zero fun i _ => ?_
  change ((T.H B).baseChange S).cup _ _ _ = _
  rw [map_smul, LinearMap.smul_apply, ← GAlg.inc_cup, h e _ (v i), map_zero, smul_zero]

lemma Excises.baseChange {d : ℕ} {Z Y : Over (spec K)} {i : Z ⟶ Y} {ρ : Resolution d i}
    (h : T.Excises ρ) : (T.baseChange S).Excises ρ :=
  ⟨h.descent.baseChange S, h.kills.baseChange S⟩

end HTheory
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
