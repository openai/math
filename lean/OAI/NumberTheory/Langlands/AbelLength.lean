module

public import OAI.NumberTheory.Langlands.AbelSb
public import Mathlib.Basic.Real.Basic

/-!
# Abstract length

Length on an abelian category, additive on short exact sequences. Parameters: the category
and the codomain, often `ℝ`. We permit any ordered additive commutative monoid as codomain,
including `ℝ≥0∞`. Many consequences will need cancellation.

* `Length C G`: nonnegative length
* `ℓ.sb S`: length of a subobject
* `ℓ.rk f`: rank (length of range) of an arrow
* `ℓ.Faithful`: only zero objects have length zero
* `Measured C`: typeclass picking a distinguished faithful real length
-/

@[expose] public section

noncomputable section

universe u v

namespace OAI.NumberTheory.Langlands

/-- A nonnegative additive length on an abelian category. -/
structure Length (C : Ac.{u}) [Abel C] (G : Type v) [AddCommMonoid G] [PartialOrder G] where
  toFun : C → G
  zero : toFun 0 = 0
  add {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA f g → toFun Y = toFun X + toFun Z
  nonneg : ∀ X, 0 ≤ toFun X

namespace Length

variable {C : Ac} [Abel C] {G : Type v} [AddCommMonoid G] [PartialOrder G]

instance : CoeFun (Length C G) (fun _ => C → G) := ⟨toFun⟩

attribute [simp] zero

@[ext]
theorem ext {ℓ ℓ' : Length C G} (h : ∀ X, ℓ X = ℓ' X) : ℓ = ℓ' := by
  cases ℓ; cases ℓ'
  congr
  exact funext h

variable (ℓ : Length C G) {X Y : C}

/-- Length of a subobject. -/
def sb (S : Sb X) : G := ℓ S.obj

/-- Rank induced by length: length of image. -/
def rk (f : Mor X Y) : G := ℓ.sb f.range

theorem sb_nonneg (S : Sb X) : 0 ≤ ℓ.sb S := ℓ.nonneg _
theorem rk_nonneg (f : Mor X Y) : 0 ≤ ℓ.rk f := ℓ.sb_nonneg _

/-- Only zero objects can have length zero. -/
def Faithful : Prop := ∀ X, ℓ X = 0 → aid X = 0

end Length

/-- A distinguished faithful real length. -/
class Measured (C : Ac) [Abel C] where
  len : Length C ℝ
  faithful : len.Faithful

-- We want explicit category argument and `len C` not reducing at .instances transparency.
def len (C : Ac) [Abel C] [Measured C] : Length C ℝ := Measured.len

theorem len_faithful (C : Ac) [Abel C] [Measured C] : (len C).Faithful :=
  Measured.faithful


variable {C : Ac} [Abel C]

def Length.sbDist (ℓ : Length C ℝ) {X : C} (S T : Sb X) : ℝ :=
  ℓ.sb (S ⊔ T) - ℓ.sb (S ⊓ T)

/-- Completeness of the length pseudometric on subobjects. -/
def Length.Complete (ℓ : Length C ℝ) : Prop :=
  ∀ (X : C) (s : ℕ → Sb X),
    (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, ℓ.sbDist (s i) (s j) < ε) →
    ∃ S, ∀ ε > 0, ∃ N, ∀ i ≥ N, ℓ.sbDist (s i) S < ε

class LengthComplete (C : Ac) [Abel C] [Measured C] : Prop where
  complete : (len C).Complete

end OAI.NumberTheory.Langlands

