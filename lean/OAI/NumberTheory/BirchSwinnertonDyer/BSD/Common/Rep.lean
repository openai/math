module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuous representations

`CRep R G` packages coefficient groups with a jointly continuous action.
Scalar multiplication is required continuous in the second argument;
no topology needed on `R`. This includes both finite coefficients and
topological lattices.

Morphisms `f : X ⟶ Y` have fields `hom`, `comm`, `cont`. Writing `f x`
unfolds immediately to `f.hom x`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Topology

/-- A continuous representation on a topological `R`-module. -/
structure CRep (R G : Type) [CommRing R] [Group G] [TopologicalSpace G] where
  V : Type
  [add : AddCommGroup V]
  [mod : Module R V]
  [top : TopologicalSpace V]
  [topAdd : IsTopologicalAddGroup V]
  [constSMul : ContinuousConstSMul R V]
  ρ : Representation R G V
  cont : Continuous (fun x : G × V => ρ x.1 x.2)

namespace CRep
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

attribute [instance] add top topAdd constSMul
attribute [instance 1100] mod

instance : CoeSort (CRep R G) Type := ⟨V⟩
attribute [coe] V

section Of
variable {W : Type} [AddCommGroup W] [Module R W]

/-- Bundle a representation. -/
abbrev of [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousConstSMul R W]
    (ρ : Representation R G W)
    (cont : Continuous (fun x : G × W => ρ x.1 x.2)) : CRep R G :=
  ⟨W, ρ, cont⟩

/-- Bundle, equipping the module with the discrete topology. -/
abbrev ofDiscrete [TopologicalSpace W] [DiscreteTopology W] [IsTopologicalGroup G] (ρ : Representation R G W)
    (cont : ∀ x, ∀ᶠ g in 𝓝 (1 : G), ρ g x = x) : CRep R G :=
  letI : ContinuousConstSMul R W := ⟨fun _ => continuous_of_discreteTopology⟩
  of ρ (continuous_prod_of_discrete_right.2 fun w =>
    continuous_iff_continuousAt.2 fun g =>
    (continuousAt_const (y := ρ g w)).congr_of_eventuallyEq (by
      have h : Filter.Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
        simpa only [inv_mul_cancel] using
          (show Continuous (fun h => g⁻¹ * h) by fun_prop).tendsto g
      filter_upwards [h.eventually (cont w)] with h hh
      simpa using congrArg (ρ g) hh))

/-- Bundle, equipping the module with the discrete topology. This version
is not reducible to avoid typeclass issues when changing topology; if the
module already has discrete topology, prefer `ofDiscrete`. -/
def discrete [IsTopologicalGroup G] (ρ : Representation R G W)
    (cont : ∀ x, ∀ᶠ g in 𝓝 (1 : G), ρ g x = x) : CRep R G :=
  letI : TopologicalSpace W := ⊥
  letI : DiscreteTopology W := ⟨rfl⟩
  ofDiscrete ρ cont

instance [IsTopologicalGroup G] (ρ : Representation R G W)
    (h : ∀ x, ∀ᶠ g in 𝓝 (1 : G), ρ g x = x) :
    DiscreteTopology (discrete ρ h) := ⟨rfl⟩
end Of

variable {X Y Z : CRep R G}

@[fun_prop]
lemma continuous_ρ {A : Type*} [TopologicalSpace A] {g : A → G} {x : A → X}
    (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun a => X.ρ (g a) (x a)) :=
  X.cont.comp (hg.prodMk hx)

lemma eventually_fixed [DiscreteTopology X] (x : X) :
    ∀ᶠ g in 𝓝 (1 : G), X.ρ g x = x := by
  have h := (continuous_ρ continuous_id' (continuous_const (y := x))).tendsto 1
  simpa only [map_one, Module.End.one_apply, nhds_discrete, Filter.tendsto_pure] using h

/-- A morphism of continuous representations. Use the notation `X ⟶ Y`. -/
structure Hom (X Y : CRep R G) where
  hom : X →ₗ[R] Y
  comm (g : G) (x : X) : hom (X.ρ g x) = Y.ρ g (hom x)
  cont : Continuous hom

instance : Category (CRep R G) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ => rfl, continuous_id⟩
  comp f g := ⟨g.hom.comp f.hom, fun σ x =>
    (congrArg g.hom (f.comm σ x)).trans (g.comm σ _), g.cont.comp f.cont⟩

instance : CoeFun (X ⟶ Y) (fun _ => X → Y) where
  coe f := f.hom

lemma hom_injective : Function.Injective (Hom.hom : (X ⟶ Y) → _) := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

@[ext]
lemma hom_ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  hom_injective (LinearMap.ext h)

@[simp]
lemma hom_id : (𝟙 X : X ⟶ X).hom = LinearMap.id := rfl

@[simp]
lemma hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := rfl

lemma id_apply (x : X) : (𝟙 X) x = x := rfl

lemma comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl

@[fun_prop]
lemma continuous_hom {A : Type*} [TopologicalSpace A] (f : X ⟶ Y) {x : A → X}
    (hx : Continuous x) : Continuous (fun a => f (x a)) :=
  f.cont.comp hx

instance : Zero (X ⟶ Y) := ⟨⟨0, by simp, continuous_const⟩⟩

instance : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.hom + g.hom, by simp [Hom.comm], f.cont.add g.cont⟩⟩

instance : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨-f.hom, by simp [Hom.comm], f.cont.neg⟩⟩

instance : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.hom - g.hom, by simp [Hom.comm], f.cont.sub g.cont⟩⟩

instance : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.hom, by simp [Hom.comm], f.cont.const_smul n⟩⟩

instance : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.hom, by simp [Hom.comm], f.cont.const_smul n⟩⟩

@[simp] lemma hom_zero : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] lemma hom_add (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
@[simp] lemma hom_neg (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
@[simp] lemma hom_sub (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl
@[simp] lemma hom_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl
@[simp] lemma hom_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).hom = n • f.hom := rfl

instance : AddCommGroup (X ⟶ Y) :=
  hom_injective.addCommGroup (M₁ := X ⟶ Y) _ hom_zero hom_add hom_neg hom_sub
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (CRep R G) where
  add_comp := by intros; ext; simp
  comp_add := by intros; ext; simp

instance : SMul R (X ⟶ Y) :=
  ⟨fun r f => ⟨r • f.hom, by simp [Hom.comm], f.cont.const_smul r⟩⟩

@[simp] lemma hom_smul (r : R) (f : X ⟶ Y) : (r • f).hom = r • f.hom := rfl

instance : Module R (X ⟶ Y) :=
  Function.Injective.module R (⟨⟨Hom.hom, hom_zero⟩, hom_add⟩ :
    (X ⟶ Y) →+ (X →ₗ[R] Y)) hom_injective hom_smul

instance : Linear R (CRep R G) where
  smul_comp := by intros; ext; simp
  comp_smul := by intros; ext; simp

/-- Construct an integral coefficient morphism from an additive map. -/
abbrev Hom.ofAdd {X Y : CRep ℤ G} (f : X →+ Y)
    (comm : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (cont : Continuous f) : X ⟶ Y :=
  ⟨⟨⟨f, f.map_add⟩, fun n x => by simpa only [Int.cast_id] using! map_intCast_smul f ℤ ℤ n x⟩,
    comm, cont⟩

/-- Forget action and topology. -/
abbrev forgetModule : CRep R G ⥤ ModuleCat R where
  obj X := ModuleCat.of R X
  map f := ModuleCat.ofHom f.hom

instance : (forgetModule (R := R) (G := G)).Additive where
  map_add := by intros; rfl

instance : (forgetModule (R := R) (G := G)).Faithful where
  map_injective h := hom_injective (congrArg ModuleCat.Hom.hom h)

section Res
variable {H : Type} [Group H] [TopologicalSpace H]

/-- Restrict action. -/
abbrev res (X : CRep R G) (φ : H →ₜ* G) : CRep R H :=
  of (X.ρ.comp φ) (X.cont.comp <| (φ.continuous.comp continuous_fst).prodMk continuous_snd)

abbrev Hom.res (f : X ⟶ Y) (φ : H →ₜ* G) : X.res φ ⟶ Y.res φ :=
  ⟨f.hom, fun h => f.comm (φ h), f.cont⟩

abbrev resFunctor (φ : H →ₜ* G) : CRep R G ⥤ CRep R H where
  obj X := X.res φ
  map f := f.res φ

instance (φ : H →ₜ* G) : (resFunctor (R := R) φ).Additive where
  map_add := by intros; rfl

end Res

/-- Forget scalars (use the canonical ℤ-action).

As with `ModuleCat ℤ`, beware of diamonds if `R` was itself `ℤ`,
when the module structure on `X` need not definitionally use the
canonical action. Prefer staying generic in scalar compatibilities. -/
abbrev ab (X : CRep R G) : CRep ℤ G :=
  of (W := X) {
    toFun := fun g => (X.ρ g).restrictScalars ℤ
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
  } X.cont

abbrev Hom.ab (f : X ⟶ Y) : X.ab ⟶ Y.ab :=
  ⟨f.hom.restrictScalars ℤ, f.comm, f.cont⟩

abbrev abFunctor : CRep R G ⥤ CRep ℤ G where
  obj := ab
  map f := f.ab

instance : (abFunctor (R := R) (G := G)).Additive where
  map_add := by intros; rfl

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
