module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Encodable.Basic

/-!
# Shapes

Countably many standard finite index types closed definitionally under sums and products.
Primarily for matrix indexing. Includes canonical `Fintype` and `DecidableEq` instances agreeing
definitionally with the corresponding mathlib instances.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

inductive Shape : Type
  | one
  | fin (n : ℕ)
  | sum (a b : Shape)
  | prod (a b : Shape)
  deriving DecidableEq

namespace Shape

/- Implement the interpretation behind a typeclass-argument projection. This works around
a discrimination-tree issue: after WHNF to `Sum _ _` we need each argument to be headed
by the interpretation again (not the recursor), and we avoid indexing on a recursor
(which simp can key with iota off, then look up with iota on). Internal only. -/
namespace Internal

class Code (s : Shape) where
  val : Type

@[instance_reducible]
def ty (s : Shape) [c : Code s] : Type := c.val

@[reducible] noncomputable instance code : (s : Shape) → Code s :=
  Shape.rec ⟨Unit⟩ (fun n => ⟨Fin n⟩)
    (fun a b x y => ⟨@ty a x ⊕ @ty b y⟩)
    (fun a b x y => ⟨@ty a x × @ty b y⟩)

end Internal

/-- The finite set represented by a shape. -/
abbrev Carrier (s : Shape) : Type := @Internal.ty s (Internal.code s)

instance : CoeSort Shape Type := ⟨Carrier⟩

noncomputable instance instFintype : (s : Shape) → Fintype s :=
  Shape.rec
    (inferInstanceAs (Fintype Unit))
    (fun n => inferInstanceAs (Fintype (Fin n)))
    (fun a b _ _ => inferInstanceAs (Fintype (a ⊕ b)))
    (fun a b _ _ => inferInstanceAs (Fintype (a × b)))

noncomputable instance instDecidableEq : (s : Shape) → DecidableEq s :=
  Shape.rec
    (inferInstanceAs (DecidableEq Unit))
    (fun n => inferInstanceAs (DecidableEq (Fin n)))
    (fun a b _ _ => inferInstanceAs (DecidableEq (a ⊕ b)))
    (fun a b _ _ => inferInstanceAs (DecidableEq (a × b)))

instance : Countable Shape := by
  let enc : Shape → ℕ := Shape.rec
    (Nat.pair 0 0)
    (Nat.pair 1)
    (fun _ _ l r => Nat.pair 2 (Nat.pair l r))
    (fun _ _ l r => Nat.pair 3 (Nat.pair l r))
  refine ⟨enc, fun s t => ?_⟩
  induction s generalizing t <;> cases t <;>
    simp [enc] <;> aesop

instance : Unique one.Carrier := inferInstanceAs (Unique Unit)
instance : IsEmpty (fin 0).Carrier := inferInstanceAs (IsEmpty (Fin 0))
instance : Unique (fin 1).Carrier := inferInstanceAs (Unique (Fin 1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shape
