module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Bundled continuous actions on topological abelian groups
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC

/-- A topological abelian group acted on continuously by `G`. -/
structure GMod (G : Type) [Group G] [TopologicalSpace G] where
  carrier : Type
  [addGroup : AddCommGroup carrier]
  [top : TopologicalSpace carrier]
  [isTop : IsTopologicalAddGroup carrier]
  ρ : G → carrier →+ carrier
  act_one : ∀ x, ρ 1 x = x
  act_mul : ∀ g h x, ρ (g*h) x = ρ g (ρ h x)
  continuous_act : Continuous (fun z : G × carrier ↦ ρ z.1 z.2)

namespace GMod

attribute [instance] addGroup top isTop
attribute [simp] act_one

variable {G J K : Type} [Group G] [Group J] [Group K]
  [TopologicalSpace G] [TopologicalSpace J] [TopologicalSpace K]

instance : CoeSort (GMod G) Type := ⟨carrier⟩

variable (A : GMod G)

@[simp] theorem act_inv_act (g) (x) : A.ρ g⁻¹ (A.ρ g x) = x := by
  rw [← A.act_mul, inv_mul_cancel, act_one]

@[simp] theorem act_act_inv (g) (x) : A.ρ g (A.ρ g⁻¹ x) = x := by
  rw [← A.act_mul, mul_inv_cancel, act_one]

theorem act_injective (g) : Function.Injective (A.ρ g) :=
  Function.LeftInverse.injective (A.act_inv_act g)

theorem continuous_act_comp {X : Type*} [TopologicalSpace X]
    {u : X → G} {v : X → A} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ A.ρ (u x) (v x)) :=
  A.continuous_act.comp (hu.prodMk hv)

theorem continuous_act_const (g) : Continuous (A.ρ g) :=
  A.continuous_act_comp continuous_const continuous_id

/-- Restrict coefficients. Carrier, topology and additive structure unchanged. -/
abbrev res (r : J →ₜ* G) : GMod J where
  carrier := A
  ρ g := A.ρ (r g)
  act_one x := by rw [map_one, act_one]
  act_mul g h x := by rw [map_mul, act_mul]
  continuous_act :=
    A.continuous_act_comp ((map_continuous r).comp continuous_fst) continuous_snd

theorem res_act (r : J →ₜ* G) (g x) : (A.res r).ρ g x = A.ρ (r g) x := rfl

/-- Continuous equivariant additive map. -/
structure Hom (A B : GMod G) where
  f : A →+ B
  cont : Continuous f
  comm : ∀ g x, f (A.ρ g x) = B.ρ g (f x)

def Hom.id : Hom A A where
  f := AddMonoidHom.id _
  cont := continuous_id
  comm _ _ := rfl

variable {A} {B C : GMod G}

def Hom.comp (g : Hom B C) (f : Hom A B) : Hom A C where
  f := g.f.comp f.f
  cont := g.cont.comp f.cont
  comm a x := by rw [AddMonoidHom.comp_apply, f.comm, g.comm]; rfl

def Hom.res (f : Hom A B) (r : J →ₜ* G) : Hom (A.res r) (B.res r) where
  f := f.f
  cont := f.cont
  comm _ := f.comm _

@[simp] theorem Hom.id_f (x) : (id A).f x = x := rfl

@[simp] theorem Hom.comp_f (g : Hom B C) (f : Hom A B) (x) :
    (g.comp f).f x = g.f (f.f x) := rfl

theorem Hom.res_f (f : Hom A B) (r : J →ₜ* G) (x) :
    (f.res r).f x = f.f x := rfl

/-- Continuous biadditive equivariant pairing. -/
structure Pair (A B C : GMod G) where
  mul : A →+ B →+ C
  cont : Continuous (fun z : A × B ↦ mul z.1 z.2)
  comm : ∀ g x y, mul (A.ρ g x) (B.ρ g y) = C.ρ g (mul x y)

def Pair.res (p : Pair A B C) (r : J →ₜ* G) :
    Pair (A.res r) (B.res r) (C.res r) where
  mul := p.mul
  cont := p.cont
  comm _ := p.comm _

theorem Pair.res_mul (p : Pair A B C) (r : J →ₜ* G) (x y) :
    (p.res r).mul x y = p.mul x y := rfl

end GMod
end OAI.GroupTheory.Langlands.GC
