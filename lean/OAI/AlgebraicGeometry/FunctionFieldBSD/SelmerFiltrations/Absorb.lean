module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Comparing lattices
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {R S M N P : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module S P]

lemma absorb (t : R) [IsLocalization.Away t S]
    (f : M →ₛₗ[algebraMap R S] P) (g : N →ₛₗ[algebraMap R S] P)
    [Module.FinitePresentation R N] (hf : IsBC (algebraMap R S) f) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ∃ y, f y = g (t^n • x) := by
  let := Module.compHom P (algebraMap R S)
  have : IsScalarTower R S P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f' : M →ₗ[R] P := { f with map_smul' := f.map_smulₛₗ }
  let g' : N →ₗ[R] P := { g with map_smul' := g.map_smulₛₗ }
  have : IsLocalizedModule (Submonoid.powers t) f' :=
    (isLocalizedModule_iff_isBaseChange _ S f').mpr (IsBC.isBaseChange hf)
  obtain ⟨h, ⟨_,m,rfl⟩, eh⟩ :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule (Submonoid.powers t) f' g'
  filter_upwards [eventually_ge_atTop m] with n hn x
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,mul_smul]
  exact ⟨h (t^k • x), (DFunLike.congr_fun eh (t^k • x)).trans (map_smul g' _ _).symm⟩

def extend (I : Type) {R S : Type} [CommRing R] [CommRing S] (a : R →+* S) :
    (I → R) →ₛₗ[a] (I → S) where
  toFun x := a ∘ x
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

lemma bc_extend (I : Type) [Finite I] {R S : Type} [CommRing R] [CommRing S]
    (a : R →+* S) : IsBC a (extend I a) :=
  IsBC.pi (f := fun _ : I => a) (fun _ => IsBC.ringHom _)

@[simp] lemma extend_apply (I : Type) {R S : Type} [CommRing R] [CommRing S]
    (a : R →+* S) (x : I → R) (i : I) : extend I a x i = a (x i) := rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
