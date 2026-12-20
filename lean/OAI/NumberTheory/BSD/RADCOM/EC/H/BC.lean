module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Fiber
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Tensor
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.RelIso
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.H.Comparison
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Flat base change and geometric fibers

Flat base change holds on cochains (sections on affine charts),
thus also on cohomology. Combine with projectivity-based results to
get good base change over fields and the fiber criteria using only
geometric fibers.

Also: comparison along relative isomorphisms (the same space viewed
as a space over a different base).
-/


@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Cech

lemma bc_cochain {T : ι → X.Sub} (a : Atlas T) (φ : A →+* B)
    (V : Bundle X m) (n : ℕ) : IsBC ((cxBase V T φ).f n) := by
  have := a.finite
  exact (IsBC.pi fun w : Word ι (n+1) =>
    (V.pull (meet T w).ι).isBC_Γbase (affine_meet a w) φ : _)

lemma bc_cech [Algebra A B] [Module.Flat A B] {T : ι → X.Sub} (a : Atlas T)
    (V : Bundle X m) (n : ℕ) : IsBC (cBase V T (algebraMap A B) n) := by
  rw [cBase_eq]
  have h := (cxBase V T (algebraMap A B)).bc (bc_cochain a _ V) n
  exact h.square (equiv _ _ _).symm.toLinearMap (equiv _ _ _).symm.toLinearMap
    (fun x => by
      apply (equiv _ _ _).injective
      simp only [LinearEquiv.coe_coe, equiv_trans, LinearEquiv.apply_symm_apply])
    (equiv _ _ _).symm.bijective (equiv _ _ _).symm.bijective

end Cech

namespace Bundle

open Cech

lemma isBC_flat [X.Admissible] [Algebra A B] [Module.Flat A B]
    (V : Bundle X m) (n : ℕ) : IsBC (V.Hbase (algebraMap A B) n) :=
  (bc_cech (atlas_fam X) V n).square _ _ (toH_base (basic_fam X) (algebraMap A B))
    (toH_bijective V (atlas_fam X) n)
    (toH_bijective _ ((atlas_fam X).base _) n)

lemma good_field {F : Type} [Field F] {X : Space F} [X.Projective]
    (V : Bundle X m) : V.GoodBaseChange where
  finite := V.finite_H_field
  projective _ := inferInstance
  bc φ n :=
    let := φ.toAlgebra
    V.isBC_flat n

end Bundle

open TensorProduct in
lemma IsBC.injective_of_flat_source {M N : Type*} [AddCommGroup M] [Module A M] [Module.Flat A M]
    [AddCommGroup N] [Module B N] {φ : A →+* B} {f : M →ₛₗ[φ] N}
    (h : IsBC f) (inj : Injective φ) : Injective f := by
  let := φ.toAlgebra
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    (Algebra.linearMap A B) inj
  intro x y e
  have : (1 : A) ⊗ₜ[A] x = (1 : A) ⊗ₜ[A] y := by
    apply hi
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    exact h.equiv.injective (by rw [IsBC.equiv_tmul, IsBC.equiv_tmul, e])
  simpa using congrArg (TensorProduct.lid A M) this

namespace Bundle

private lemma of_geometric [X.Admissible] (V : Bundle X m) (n : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      Subsingleton ((V.base φ).H n)) {F : Type} [Field F] (φ : A →+* F) :
    Subsingleton ((V.base φ).H n) := by
  let f := algebraMap F (AlgebraicClosure F)
  have inj : Injective ((V.base φ).Hbase f n) :=
    ((V.base φ).isBC_flat n).injective_of_flat_source f.injective
  have : Subsingleton (((V.base φ).base f).H n) := h (f.comp φ)
  exact inj.subsingleton

lemma subsingleton_of_fibers [X.Projective] (V : Bundle X m) (n : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      Subsingleton ((V.base φ).H n)) :
    Subsingleton (V.H n) :=
  V.subsingleton_of_fields n (V.of_geometric n h)

lemma of_fibers [X.Projective] (V : Bundle X m) (n : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      (V.base φ).Concentrated n) :
    V.Concentrated n ∧ V.GoodBaseChange :=
  V.concentration_of_fields n (fun φ i hi => V.of_geometric i (fun ψ => h ψ i hi) φ)

end Bundle

namespace Cech

lemma trans_seq {ν : Type} {Y : Space B} {Z : Space C}
    {T : ι → X.Sub} {S : κ → Y.Sub} {R : ν → Z.Sub}
    {V : Bundle X m} {W : Bundle Y p} {U : Bundle Z q}
    {φ : A →+* B} {ψ : B →+* C}
    (a : (complex V T).Map φ (complex W S)) (b : (complex W S).Map ψ (complex U R))
    (n : ℕ) (x : HC V T n) :
    trans (a.seq b) n x = trans b n (trans a n x) := by
  apply (equiv U R n).injective
  rw [equiv_trans, equiv_trans, equiv_trans, Cx.Map.seq_h]

variable {Yb : Space B} {φ : A →+* B} {f : Yb ⟶ X.base φ}

lemma rel_bijective (hf : IsRelIso f) (V : Bundle X m) (T : ι → X.Sub) (n : ℕ) :
    Bijective (fun x => cPull _ _ f n (cBase V T φ n x)) := by
  rw [cPull_eq,cBase_eq]
  simp_rw [← trans_seq]
  apply trans_bijective.mpr
  apply Cx.Map.h_bijective
  intro d
  exact ((Equiv.piCongrRight (fun w : Word ι (d+1) =>
    Equiv.ofBijective _ ((hf.pullHom (meet T w)).Γ_bijective (V.pull (meet T w).ι)))).bijective : _)

end Cech

namespace Space.IsRelIso
open Cech
variable {Yb : Space B} {φ : A →+* B} {f : Yb ⟶ X.base φ}

lemma chartAffine (hf : IsRelIso f) : ChartAffine f :=
  fun _ h => (hf.pullHom _).isAffine_iff.mp h.2

lemma H_bijective [X.Admissible] (hf : IsRelIso f) (V : Bundle X m) (n : ℕ) :
    Bijective (fun x => (V.base φ).Hpull f n (V.Hbase φ n x)) := by
  have := hf.chartAffine.admissible
  have a := atlas_fam X
  have e := (toH_bijective ((V.base φ).pull f) (atlas_pre a hf.chartAffine) n).comp
    (rel_bijective hf V (fam X) n)
  refine (congrArg Bijective (funext ?_)).mp e
  intro x
  change toH _ (Cech.pull (Cech.base (fam X) φ) f) _ _ = _
  rw [toH_pull (basic_base a.toBasicCover φ), toH_base a.toBasicCover, toH_fam]

lemma concentrated [X.Admissible] (hf : IsRelIso f)
    {V : Bundle X m} {i : ℕ} (h : ((V.base φ).pull f).Concentrated i) :
    V.Concentrated i :=
  fun n hn => have := h n hn; (hf.H_bijective V n).1.subsingleton

end Space.IsRelIso
end OAI.NumberTheory.BSD.RADCOM.AG
