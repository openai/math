module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.Langlands.SG

/-!
# Tiny finite alphabets (P1 realization chart indexing)

For universe management in `Patchwork`, use codes for finite label sets. Finite
products and sums decode definitionally. Keep the `Fintype` similarly definitionally
compatible; switch to `Finite` (or `Nat.card`) for reindexing arbitrary alphabets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

/-- Code for a finite type. -/
inductive Abc
  | unit
  | fin (n : ℕ)
  | prod (a b : Abc)
  | sum (a b : Abc)

namespace Abc

abbrev carrier : Abc → Type :=
  rec (motive := fun _ => Type) Unit Fin (fun _ _ => Prod) (fun _ _ => Sum)

instance : CoeSort Abc Type := ⟨carrier⟩

instance fintype (a : Abc) : Fintype a :=
  rec (motive := fun a => Fintype a) (inferInstanceAs (Fintype Unit))
    (fun n => inferInstanceAs (Fintype (Fin n)))
    (fun a b _ _ => inferInstanceAs (Fintype (a × b)))
    (fun a b _ _ => inferInstanceAs (Fintype (a ⊕ b))) a

/-- A choice of code for any finite type. -/
@[instance_reducible] def of (α : Type) : Abc := fin (Nat.card α)

/-- Reindexing. -/
def equiv (α : Type) [Finite α] : of α ≃ α :=
  letI := Fintype.ofFinite α
  (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm

end Abc
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

/-!
## Raw sensors

Sensors at raw level: a family of finite nonempty sets (the alphabets).
Gates: germs of bijections (only need to be bijections eventually).
Allowing additional decorations lets us price the drawer groupoid directly.

At this level no growth restriction is necessary. Charts with added heat may
of course need a growth condition to be price-admissible.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

variable {I : Type}

/-- Raw sensor. -/
structure Sensor (I : Type) where
  abc : I → Abc
  nonempty (i : I) : Nonempty (abc i)

attribute [instance] Sensor.nonempty

namespace Sensor

/-- Alphabet. -/
@[instance_reducible] def letters (S : Sensor I) (i : I) : Type := S.abc i

instance : CoeFun (Sensor I) (fun _ => I → Type) := ⟨letters⟩
instance (S : Sensor I) (i : I) : Nonempty (S i) := S.nonempty i
instance (S : Sensor I) (i : I) : Fintype (S i) := (S.abc i).fintype

@[instance_reducible] def unit (I : Type) : Sensor I :=
  ⟨fun _ => .unit, fun _ => ⟨()⟩⟩

@[instance_reducible] def prod (S T : Sensor I) : Sensor I :=
  ⟨fun i => (S.abc i).prod (T.abc i), fun i => inferInstanceAs (Nonempty (S i × T i))⟩

end Sensor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
