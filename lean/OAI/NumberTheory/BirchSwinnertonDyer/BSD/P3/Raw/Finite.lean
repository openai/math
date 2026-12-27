module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep
public import Mathlib.Topology.LocallyConstant.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open Common CategoryTheory

/-- Finiteness condition on the underlying abelian group. -/
def finiteAb : ObjectProperty (ModuleCat.{0} ℤ) := fun X => Finite X

/-- Category of finite ℤ-modules. -/
abbrev FAb := finiteAb.FullSubcategory

namespace FAb
instance finite (A : FAb) : Finite A.obj := A.property
abbrev of (X : ModuleCat.{0} ℤ) [Finite X] : FAb := ⟨X, ‹Finite X›⟩
abbrev incl := finiteAb.ι


lemma hom_ext {A B : FAb} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  finiteAb.hom_ext (ModuleCat.hom_ext (LinearMap.ext h))

end FAb

variable (H : Type) [Group H] [TopologicalSpace H]

/-- Discrete finite coefficients. -/
def finiteRep : ObjectProperty (CRep ℤ H) := fun X => Finite X ∧ DiscreteTopology X

/-- Category of finite continuous H-modules. -/
abbrev FRep := (finiteRep H).FullSubcategory

namespace FRep

abbrev incl := (finiteRep H).ι

variable {H}

instance finite (M : FRep H) : Finite M.obj := M.property.left
instance discrete (M : FRep H) : DiscreteTopology M.obj := M.property.right

/-- Rebundle discrete finite coefficients. -/
abbrev of (X : CRep ℤ H) [Finite X] [DiscreteTopology X] : FRep H :=
  ⟨X, ‹Finite X›, ‹DiscreteTopology X›⟩

abbrev ab (M : FRep H) : FAb :=
  FAb.of (ModuleCat.of ℤ M.obj)

abbrev forgetAb (H) [Group H] [TopologicalSpace H] : FRep H ⥤ FAb where
  obj := ab
  map f := ⟨ModuleCat.ofHom f.hom.hom⟩

instance : (forgetAb H).Additive where
  map_add := by intros; rfl

variable {H' : Type} [Group H'] [TopologicalSpace H']

abbrev res (M : FRep H) (f : H' →ₜ* H) : FRep H' :=
  of (M.obj.res f)

abbrev resFunctor (f : H' →ₜ* H) : FRep H ⥤ FRep H' where
  obj M := M.res f
  map φ := ⟨φ.hom.res f⟩

instance (f : H' →ₜ* H) : (resFunctor f).Additive where map_add := by intros; rfl

variable (M : FRep H)

/-- Action as endomorphism of the underlying object. -/
def spin (g : H) : M.ab ⟶ M.ab :=
  ⟨ModuleCat.ofHom (M.obj.ρ g)⟩

@[simp] lemma spin_apply (g : H) (m : M.obj) :
    (M.spin g).hom m = M.obj.ρ g m := rfl

@[simp] lemma spin_one : M.spin 1 = 𝟙 _ :=
  FAb.hom_ext fun x => by rw [spin_apply, map_one]; rfl

lemma spin_mul (g h : H) : M.spin (g * h) = M.spin h ≫ M.spin g :=
  FAb.hom_ext fun x => by rw [spin_apply, map_mul]; rfl

@[reassoc (attr := simp)]
lemma spin_mul_inv (g : H) : M.spin g ≫ M.spin g⁻¹ = 𝟙 _ := by
  rw [← spin_mul, inv_mul_cancel, spin_one]

@[reassoc (attr := simp)]
lemma spin_inv_mul (g : H) : M.spin g⁻¹ ≫ M.spin g = 𝟙 _ := by
  rw [← spin_mul, mul_inv_cancel, spin_one]

@[simp]
lemma res_spin (f : H' →ₜ* H) (g : H') : (M.res f).spin g = M.spin (f g) := rfl

@[reassoc]
lemma spin_comm {M N : FRep H} (g : H) (f : M ⟶ N) :
    M.spin g ≫ (forgetAb H).map f = (forgetAb H).map f ≫ N.spin g :=
  FAb.hom_ext (f.hom.comm g)

open Topology Filter in
lemma lc_spin : IsLocallyConstant M.spin := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  suffices ∀ᶠ h in 𝓝 g, ∀ x, M.obj.ρ h x = M.obj.ρ g x from this.mono (fun _ e => FAb.hom_ext e)
  rw [eventually_all]
  intro x
  rw [← tendsto_pure, ← nhds_discrete]
  exact (CRep.continuous_ρ continuous_id continuous_const).tendsto _

end FRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
