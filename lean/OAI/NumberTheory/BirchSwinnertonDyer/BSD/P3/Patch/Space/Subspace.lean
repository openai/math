module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Subspace and quotient constructions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}

/-- An invariant subgroup of a total space. -/
structure Subspace (X : Space C T) where
  group : AddSubgroup X
  shift_mem (a) {x} : x ∈ group → X.shift a x ∈ group
  peek_mem {i j : C} (h : i ≤ j) (t) {x} : x ∈ group → X.peek h t x ∈ group

namespace Subspace

variable (U : Subspace X)

instance : Membership X (Subspace X) := ⟨fun A x => x ∈ A.group⟩

@[simp] theorem mem_group {x : X} : x ∈ U.group ↔ x ∈ U := .rfl

@[simp] theorem zero_mem : (0 : X) ∈ U := U.group.zero_mem

theorem add_mem {x y : X} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.group.add_mem hx hy

theorem neg_mem {x : X} (hx : x ∈ U) : -x ∈ U := U.group.neg_mem hx

/-- Included total space. -/
def sub : Space C T where
  carrier := U.group
  shift' a :=
    { toFun := fun x => ⟨X.shift a x, U.shift_mem a x.prop⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add (X.shift a) x.val y.val) }
  peek h t :=
    { toFun := fun x => ⟨X.peek h t x, U.peek_mem h t x.prop⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add (X.peek h t) x.val y.val) }
  shift_zero' x := Subtype.ext (X.shift_zero_apply x)
  shift_add' a b x := Subtype.ext (X.shift_add_apply a b x)
  shift_peek' a _ _ h t x := Subtype.ext (X.shift_peek a h t x)

/-- Inclusion. -/
def incl : Map U.sub X :=
  Map.of ⟨⟨fun x => x.val, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

theorem degree_incl : U.incl.Degree 0 :=
  (Map.degree_zero_iff _).mpr fun _ _ _ _ _ => rfl

theorem injective_incl : Injective U.incl := fun _ _ h => Subtype.ext h

@[simp] theorem incl_mem (x) : U.incl x ∈ U := x.prop

theorem exists_incl {x} : (∃ y, U.incl y = x) ↔ x ∈ U :=
  ⟨by rintro ⟨y, rfl⟩; exact U.incl_mem _, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- Corestriction. -/
def lift (f : Map Y X) (h : ∀ y, f y ∈ U) : Map Y U.sub :=
  Map.of ⟨⟨fun y => ⟨f y, h y⟩, Subtype.ext (map_zero f)⟩,
    fun x y => Subtype.ext (map_add f x y)⟩ fun a x => Subtype.ext (f.map_shift a x)

@[simp] theorem incl_lift (f : Map Y X) (h) (y) : U.incl (U.lift f h y) = f y := rfl

theorem degree_lift {f : Map Y X} (hf : f.Degree d) (h) : (U.lift f h).Degree d :=
  U.degree_incl.cancel_injective_zero U.injective_incl hf

open QuotientAddGroup

/-- Quotient total space. -/
def quotient : Space C T where
  carrier := X ⧸ U.group
  shift' a := map _ _ (X.shift a).toAddMonoidHom fun _ hx => U.shift_mem a hx
  peek h t := map _ _ (X.peek h t) fun _ hx => U.peek_mem h t hx
  shift_zero' x := by
    obtain ⟨x, rfl⟩ := mk'_surjective _ x
    exact congrArg (mk' U.group) (X.shift_zero_apply x)
  shift_add' a b x := by
    obtain ⟨x, rfl⟩ := mk'_surjective _ x
    exact congrArg (mk' U.group) (X.shift_add_apply a b x)
  shift_peek' a _ _ h t x := by
    obtain ⟨x, rfl⟩ := mk'_surjective _ x
    exact congrArg (mk' U.group) (X.shift_peek a h t x)

/-- Projection to quotient. -/
def proj : Map X U.quotient :=
  Map.of ⟨⟨fun x => mk' U.group x, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

theorem degree_proj : U.proj.Degree 0 :=
  (Map.degree_zero_iff _).mpr fun _ _ _ _ _ => rfl

theorem surjective_proj : Surjective U.proj := mk'_surjective U.group

@[simp] theorem proj_eq_zero (x) : U.proj x = 0 ↔ x ∈ U :=
  eq_zero_iff (N := U.group) x

/-- Map out of quotient. -/
def desc (f : Map X Y) (h : ∀ x, x ∈ U → f x = 0) : Map U.quotient Y :=
  U.proj.desc U.surjective_proj f fun x hx => h x ((U.proj_eq_zero x).mp hx)

@[simp] theorem desc_proj (f : Map X Y) (h) (x) : U.desc f h (U.proj x) = f x :=
  Map.desc_apply ..

theorem degree_desc {f : Map X Y} (hf : f.Degree d) (h) : (U.desc f h).Degree d :=
  U.degree_proj.desc _ (by simpa only [zero_add]) _

/-- Zero subspace. -/
def bot (X : Space C T) : Subspace X where
  group := ⊥
  shift_mem a x h := by
    change X.shift a x = 0
    rw [show x = 0 from h, map_zero]
  peek_mem h t x hx := by
    change X.peek h t x = 0
    rw [show x = 0 from hx, map_zero]

@[simp] theorem mem_bot (x : X) : x ∈ bot X ↔ x = 0 := .rfl

/-- Sum of subspaces. -/
def join (V : Subspace X) : Subspace X where
  group := U.group ⊔ V.group
  shift_mem a x hx := by
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr
      ⟨_, U.shift_mem a hy, _, V.shift_mem a hz, (map_add (X.shift a) _ _).symm⟩
  peek_mem h t x hx := by
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact AddSubgroup.mem_sup.mpr
      ⟨_, U.peek_mem h t hy, _, V.peek_mem h t hz, (map_add (X.peek h t) _ _).symm⟩

theorem mem_join (V : Subspace X) (x : X) :
    x ∈ U.join V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x :=
  AddSubgroup.mem_sup (s := U.group) (t := V.group)

end Subspace

namespace Map

variable (f : Map X Y)

/-- Kernel subspace. -/
def ker (hf : f.Degree d) : Subspace X where
  group := f.toAddMonoidHom.ker
  shift_mem a x hx := by
    change f _ = 0
    rw [f.map_shift, show f x = 0 from hx, map_zero]
  peek_mem h t x hx := by
    change f _ = 0
    rw [hf, show f x = 0 from hx, map_zero]

@[simp] theorem mem_ker (hf : f.Degree d) (x) : x ∈ f.ker hf ↔ f x = 0 := .rfl

/-- Range subspace. -/
def range (hf : f.Degree d) : Subspace Y where
  group := f.toAddMonoidHom.range
  shift_mem a y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, f x = y := hy
    exact ⟨_, f.map_shift a x⟩
  peek_mem h t y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, f x = y := hy
    exact ⟨_, (hf.peek_sub h t x).symm⟩

@[simp] theorem mem_range (hf : f.Degree d) (y) :
    y ∈ f.range hf ↔ ∃ x, f x = y := .rfl

end Map
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
