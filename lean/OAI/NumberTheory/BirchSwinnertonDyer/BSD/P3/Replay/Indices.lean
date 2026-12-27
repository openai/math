module
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Index categories for derived recovery

We place these in the namespace used in our proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P3.Replay

/-- Packets of group data. -/
structure PG where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [cp : CompactSpace G]
  [td : TotallyDisconnectedSpace G]

attribute [instance] PG.group PG.top PG.tg PG.cp PG.td

instance : CoeSort PG Type := ⟨PG.G⟩

/-- Localization star shape. -/
inductive Leg (V : Type)
  | star
  | place (v : V)

namespace Leg
variable {V : Type}

inductive Arr : Leg V → Leg V → Type
  | id (a) : Arr a a
  | loc (v) : Arr star (place v)

def Arr.comp {a b c : Leg V} (f : Arr a b) (g : Arr b c) : Arr a c :=
  match f,g with
  | .id _, g => g
  | .loc v, .id _ => .loc v

instance : Category (Leg V) where
  Hom := Arr
  id := Arr.id
  comp := Arr.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

variable (Q : PG) (D : V → PG)

def groups : Leg V → PG
  | .star => Q
  | .place v => D v

def root (f : ∀ v, D v →ₜ* Q) : (a : Leg V) → groups Q D a →ₜ* Q
  | .star => .id _
  | .place v => f v

def along (f : ∀ v, D v →ₜ* Q) :
    {a b : Leg V} → (a ⟶ b) → groups Q D b →ₜ* groups Q D a
  | _, _, .id _ => .id _
  | _, _, .loc v => f v

end Leg

/-- Zigzag of precisions V n → E n ← V (n+1); arrows into E n. -/
inductive Fence
  | V (n : ℕ)
  | E (n : ℕ)

namespace Fence

inductive Arr : Fence → Fence → Type
  | id (x) : Arr x x
  | left (n) : Arr (V n) (E n)
  | right (n) : Arr (V (n+1)) (E n)

def Arr.comp {x y z} (f : Arr x y) (g : Arr y z) : Arr x z :=
  match f,g with
  | .id _, g => g
  | .left n, .id _ => .left n
  | .right n, .id _ => .right n

instance : Category Fence where
  Hom := Arr
  id := Arr.id
  comp := Arr.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

def n : Fence → ℕ
  | V i | E i => i

end Fence

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
