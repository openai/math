module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Operations
public import Mathlib.Computability.Primrec.List

/-!
# Quoting standard data

Represent a standard input in the model by a numeral and one fixed decoding
symbol, uniformly over the possible inputs.
-/

public section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta

universe u

@[expose] section

/-- A tag for a type used as a code type. -/
class Named (α : Type) where
  tag : Tag

@[reducible] instance : Named ℕ := ⟨tag% "nat"⟩
@[reducible] instance : Named ℤ := ⟨tag% "int"⟩
@[reducible] instance : Named Bool := ⟨tag% "bool"⟩

abbrev prodTag (a b : Tag) : Tag := .join (tag% "prod") (.join a b)

@[reducible] instance {α β : Type} [Named α] [Named β] : Named (α × β) :=
  ⟨prodTag (Named.tag α) (Named.tag β)⟩

@[reducible] instance {α : Type} [Named α] : Named (List α) := ⟨.join (tag% "list") (Named.tag α)⟩

variable {C : Type u}

/-- Sort associated to an external code type. -/
abbrev Fam.quote (α : Type) [Nonempty α] [Named α] : Fam C :=
  ⟨Named.tag α, fun _ => α, fun _ => inferInstance⟩

abbrev Fam.prod (A B : Fam C) : Fam C :=
  ⟨prodTag A.tag B.tag, fun c => A c × B c, fun c => Nonempty.map2 Prod.mk (A.nonempty c) (B.nonempty c)⟩

def ManySortedModel.pair (M : ManySortedModel C) {A B : Fam C} (x : M.ty A) (y : M.ty B) : M.ty (A.prod B) :=
  M.fn (A ⟶ₛ B ⟶ₛ A.prod B) (tag% "Prod.mk") (fun _ => Prod.mk) x y

def ManySortedModel.boolTrue (M : ManySortedModel C) : M.ty (.quote Bool) :=
  M.fn _ (tag% "Bool.true") (fun _ => true)

def ManySortedModel.boolFalse (M : ManySortedModel C) : M.ty (.quote Bool) :=
  M.fn _ (tag% "Bool.false") (fun _ => false)

end

namespace ManySortedModel

/-- Decode with an arbitrary default. -/
@[expose] noncomputable def decodeD (α : Type) [Primcodable α] [Nonempty α] (n : ℕ) : α :=
  (decode n).getD (Classical.choice inferInstance)

variable {C : Type u} {α : Type} [Primcodable α] [Nonempty α]

@[simp] theorem decodeD_encode (x : α) :
    decodeD α (encode x) = x := by simp [decodeD]

variable [Named α]

/-- Interpret standard data by decoding its numeral in the many-sorted model. -/
noncomputable def quote (M : ManySortedModel C) (x : α) : M.ty (.quote α) :=
  M.fn (.nat ⟶ₛ .quote α) (tag% "decodeD") (fun _ => decodeD α) (M.raw (encode x))

/-- Expand `quote`. It is non-exposed to avoid accidental normalization of a
code numeral. -/
theorem quote_eq (M : ManySortedModel C) (x : α) :
    M.quote x =
      M.fn (.nat ⟶ₛ .quote α) (tag% "decodeD") (fun _ => decodeD α) (M.raw (encode x)) := by rfl

@[simp] theorem quote_std (c : C) (x : α) : (std c).quote x = x := by
  rw [quote_eq, raw_std]
  exact decodeD_encode x

attribute [irreducible] quote

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
