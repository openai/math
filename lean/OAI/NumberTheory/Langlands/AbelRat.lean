module

public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import OAI.NumberTheory.Langlands.AbelSb
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.Algebra.Module.TransferInstance

/-!
# Rational-linear additive categories

The condition `QLinear` induces the unique ℚ-module structures on morphisms
and elements. We choose them canonically depending **only** on the underlying
additive group and a proof. As usual with transport of structure, these need not
be definitionally equal to an existing module structure if, e.g., `El X` is
definitionally a particular vector space. To compare in such cases, all
additive maps automatically respect ℚ-scalars (`map_rat_smul`).

We also equip endomorphism rings with the compatible `Algebra ℚ` structure.
For any constructions adding further structures (e.g. fields), type synonyms
may help to avoid diamonds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Canonical rationals action when all positive naturals act bijectively. -/
opaque canonicalRatModule {G : Type*} [AddCommGroup G]
    (h : ∀ (n : ℕ), 0 < n → Function.Bijective (fun x : G => n • x)) :
    Module ℚ G := by
  letI : IsAddTorsionFree G := ⟨fun n hn => (h n (Nat.pos_of_ne_zero hn)).injective⟩
  have hb : Function.Bijective (DivisibleHull.coeAddMonoidHom G) := by
    refine ⟨DivisibleHull.coe_injective, ?_⟩
    intro y
    induction y using DivisibleHull.ind with
    | mk x n =>
      obtain ⟨z, rfl⟩ := (h n n.pos).surjective x
      exact ⟨z, DivisibleHull.mk_eq_mk_iff_smul_eq_smul.mpr (by simp)⟩
  exact (AddEquiv.ofBijective _ hb).module ℚ

variable {C : Ac} [QLinear C] {X Y Z : C}

namespace QLinear

theorem isUnit_natCast (X : C) (n : ℕ) (h : 0 < n) : IsUnit (n : Mor X X) :=
  (Mor.isUnit_iff _).mpr (isIso_nsmul_aid X n h)

theorem bijective_nsmul (X : C) (G : Type*) [AddCommGroup G] [Module (Mor X X) G]
    (n : ℕ) (h : 0 < n) : Function.Bijective (fun x : G => n • x) := by
  simp_rw [← Nat.cast_smul_eq_nsmul (Mor X X)]
  exact (isUnit_natCast X n h).smul_bijective

end QLinear

instance : Module ℚ (Mor X Y) :=
  canonicalRatModule (QLinear.bijective_nsmul Y _)

instance (M : ModelA C) : Module ℚ (M.El X) :=
  canonicalRatModule (QLinear.bijective_nsmul X _)

instance [Abel C] : Module ℚ (El X) :=
  canonicalRatModule (QLinear.bijective_nsmul X _)

instance : IsAddTorsionFree (Mor X Y) := IsAddTorsionFree.of_module_rat _
instance (M : ModelA C) : IsAddTorsionFree (M.El X) := IsAddTorsionFree.of_module_rat _
instance [Abel C] : IsAddTorsionFree (El X) := IsAddTorsionFree.of_module_rat _

namespace Mor

@[simp] theorem seq_qsmul (f : Mor X Y) (q : ℚ) (g : Mor Y Z) :
    f ≫ₐ (q • g) = q • (f ≫ₐ g) := map_rat_smul (preHom f) q g

@[simp] theorem qsmul_seq (q : ℚ) (f : Mor X Y) (g : Mor Y Z) :
    (q • f) ≫ₐ g = q • (f ≫ₐ g) := map_rat_smul (postHom g) q f

instance : Algebra ℚ (Mor X X) :=
  Algebra.ofModule (fun _ _ _ => seq_qsmul ..) (fun _ _ _ => qsmul_seq ..)

theorem algebraMap_eq (q : ℚ) :
    algebraMap ℚ (Mor X X) q = q • aid X := rfl

theorem isIso_qsmul_aid (X : C) {q : ℚ} (h : q ≠ 0) : (q • aid X).IsIso :=
  (isUnit_iff _).mp ((isUnit_iff_ne_zero.mpr h).map (algebraMap ℚ (Mor X X)))

def preLinear (f : Mor X Y) : Mor Y Z →ₗ[ℚ] Mor X Z :=
  (preHom f).toRatLinearMap

def postLinear (g : Mor Y Z) : Mor X Y →ₗ[ℚ] Mor X Z :=
  (postHom g).toRatLinearMap

variable [Abel C]

@[simp] theorem map_qsmul (f : Mor X Y) (q : ℚ) (x : El X) :
    f (q • x) = q • f x := map_rat_smul f.addHom q x

@[simp] theorem qsmul_apply (q : ℚ) (f : Mor X Y) (x : El X) :
    (q • f) x = q • f x :=
  map_rat_smul (AddMonoidHom.mk' (fun g : Mor X Y => g x) (fun _ _ => add_apply ..)) q f

def qLinear (f : Mor X Y) : El X →ₗ[ℚ] El Y := f.addHom.toRatLinearMap

@[simp] theorem qLinear_apply (f : Mor X Y) (x : El X) :
    f.qLinear x = f x := rfl

end Mor

namespace ModelA

variable (M : ModelA C)

@[simp] theorem act_qsmul (q : ℚ) (f : Mor X Y) (x : M.El X) :
    M.act (q • f) x = q • M.act f x :=
  map_rat_smul (AddMonoidHom.mk' (fun g => M.act g x) (fun g h => M.act_add g h x)) q f

@[simp] theorem act_map_qsmul (q : ℚ) (f : Mor X Y) (x : M.El X) :
    M.act f (q • x) = q • M.act f x := map_rat_smul _ _ _

def actLinear (f : Mor X Y) : M.El X →ₗ[ℚ] M.El Y := (M.act f).toRatLinearMap

end ModelA

namespace AF

variable {D : Ac} [QLinear D] (F : AF C D)

@[simp] theorem map_qsmul (q : ℚ) (f : Mor X Y) :
    F.map (q • f) = q • F.map f :=
  map_rat_smul (F.mapHom X Y) q f

def mapLinear (X Y : C) : Mor X Y →ₗ[ℚ] Mor (F X) (F Y) :=
  (F.mapHom X Y).toRatLinearMap

end AF

namespace Sb

variable [Abel C]

theorem qsmul_mem (S : Sb X) (q : ℚ) {x} (h : x ∈ S) : q • x ∈ S := by
  rw [← proj_eq_zero, Mor.map_qsmul, proj_eq_zero.mpr h, smul_zero]

def qSubmodule (S : Sb X) : Submodule ℚ (El X) where
  carrier := {x | x ∈ S}
  add_mem' := S.add_mem
  zero_mem' := S.zero_mem
  smul_mem' := S.qsmul_mem

end Sb

omit [QLinear C] in
theorem QLinear.of_module (modules : ∀ X : C, Module ℚ (Mor X X)) : QLinear C := by
  constructor
  intro X n hn
  let := modules X
  have hu : IsUnit (n : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  obtain ⟨g, hg⟩ := hu.smul_bijective.surjective (aid X)
  change (n : ℚ) • g = _ at hg
  rw [Nat.cast_smul_eq_nsmul] at hg
  refine ⟨g, ?_, ?_⟩
  · simpa [Mor.postHom, hg] using map_nsmul (Mor.postHom g) n (aid X)
  · simpa [Mor.preHom, hg] using map_nsmul (Mor.preHom g) n (aid X)

end OAI.NumberTheory.Langlands
