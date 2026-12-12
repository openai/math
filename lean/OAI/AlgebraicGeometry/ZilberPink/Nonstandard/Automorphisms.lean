module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
Bridges for internal field automorphisms and subfields of ℂ, in a
sufficiently good world. Following Nonstandard conventions (credits as there).
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

section
variable [M : World]

abbrev autApp (σ : ★(ℂ ≃+* ℂ)) (x : ★ ℂ) := ☆(σ x)
abbrev autInv (σ : ★(ℂ ≃+* ℂ)) (x : ★ ℂ) := ☆(σ.symm x)
abbrev fieldHas (E : ★(IntermediateField ℚ ℂ)) (x : ★ ℂ) := ☆(x ∈ E)

end

class AutWorld (M : World) [Arith M] : Prop where
  left (σ x) : autInv σ (autApp σ x) = x
  right (σ x) : autApp σ (autInv σ x) = x
  map_add (σ x y) : autApp σ (x + y) = autApp σ x + autApp σ y
  map_mul (σ x y) : autApp σ (x * y) = autApp σ x * autApp σ y
  zero (E) : fieldHas E 0
  one (E) : fieldHas E 1
  neg (E) {x} : fieldHas E x → fieldHas E (-x)
  add (E) {x y} : fieldHas E x → fieldHas E y → fieldHas E (x+y)
  mul (E) {x y} : fieldHas E x → fieldHas E y → fieldHas E (x*y)
  inv (E) {x} : fieldHas E x → fieldHas E x⁻¹

section
variable [M : World] [Arith M] [AutWorld M]

abbrev asAut (σ : ★(ℂ ≃+* ℂ)) : (★ ℂ) ≃+* (★ ℂ) where
  toFun := autApp σ
  invFun := autInv σ
  left_inv := AutWorld.left σ
  right_inv := AutWorld.right σ
  map_add' := AutWorld.map_add σ
  map_mul' := AutWorld.map_mul σ

abbrev asField (E : ★(IntermediateField ℚ ℂ)) : Subfield (★ ℂ) where
  carrier := fieldHas E
  zero_mem' := AutWorld.zero E
  one_mem' := AutWorld.one E
  neg_mem' := AutWorld.neg E
  add_mem' := AutWorld.add E
  mul_mem' := AutWorld.mul E
  inv_mem' _ := AutWorld.inv E

/-- For transfer use `simp only [mem_asField]` first or formulate
with fieldHas directly (rather than membership notation). -/
lemma mem_asField (E : ★(IntermediateField ℚ ℂ)) (x : ★ ℂ) :
    x ∈ asField E ↔ fieldHas E x := Iff.rfl

end

lemma AutWorld.event : ∀ᵂ M, AutWorld M := by
  eventually M =>
  constructor
  · transfer; simp
  · transfer; simp
  · transfer; simp
  · transfer; simp
  · transfer; simp
  · transfer; simp
  · transfer; exact fun _ _ => neg_mem
  · transfer; exact fun _ _ _ => add_mem
  · transfer; exact fun _ _ _ => mul_mem
  · transfer; exact fun _ _ => inv_mem

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
