module

public import OAI.NumberTheory.Langlands.CFT.CohomologyBasic
public import OAI.NumberTheory.Langlands.QZ
public import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Tactic.Abel

/-!
# Cyclic symbols

A ℚ/ℤ-valued character χ and an invariant coefficient a determine an H² class:
push forward the integral coboundary of χ by n ↦ a^n.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Multiplicative

variable {G A : Type} [Group G] [CommGroup A]

section Carry

/-- The carry in adding lifted character values (an integral coboundary
over ℚ). -/
def carry (r : G → ℚ) (g h : G) : ℤ :=
  open Classical in
  if h : ∃ k : ℤ, (k : ℚ) = r g + r h - r (g * h) then h.choose else 0

theorem carry_spec (χ : G →* Multiplicative QZ)
    (r : G → ℚ) (hr : ∀ g, QZ.ofRat (r g) = (χ g).toAdd) (g h : G) :
    (carry r g h : ℚ) = r g + r h - r (g * h) := by
  have hk := (QZ.ofRat_eq_zero (r g + r h - r (g * h))).1 <| by
    rw [map_sub, map_add, hr, hr, hr, map_mul, toAdd_mul, sub_self]
  rw [carry, dite_eq_left hk]
  exact hk.choose_spec

end Carry

variable (ρ : Act G A) (χ : G →* Multiplicative QZ) (a : A) (ha : ∀ g, ρ g a = a)

include ha in
/-- A cocycle representing the symbol. -/
@[expose] def symbolRep (r : G → ℚ) (hr : ∀ g, QZ.ofRat (r g) = (χ g).toAdd) : Z2 ρ :=
  ⟨fun g h => a ^ (carry r g h), by
    intro g h i
    dsimp only
    rw [map_zpow, ha, ← zpow_add, ← zpow_add]
    apply congrArg (fun n : ℤ => a ^ n)
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_add, carry_spec χ r hr, mul_assoc]
    abel⟩

/-- Cyclic symbol. -/
def symbol : H2 ρ :=
  H2.mk ρ (symbolRep ρ χ a ha
    (fun g => (QZ.ofRat_surjective (χ g).toAdd).choose)
    (fun g => (QZ.ofRat_surjective (χ g).toAdd).choose_spec))

private theorem symbolRep_eq (r s : G → ℚ) (hr hs) :
    H2.mk ρ (symbolRep ρ χ a ha r hr) = H2.mk ρ (symbolRep ρ χ a ha s hs) := by
  rw [← div_eq_one, ← map_div, H2.mk_eq_one]
  have h (g) := (QZ.ofRat_eq_zero (r g - s g)).1 <| by rw [map_sub, hr, hs, sub_self]
  refine ⟨fun g => a ^ (h g).choose, ?_⟩
  apply Subtype.ext
  funext g g'
  rw [delta_apply, map_zpow, ha, ← zpow_add, div_eq_mul_inv, ← zpow_sub]
  change a ^ (_ : ℤ) = a ^ carry r g g' / a ^ carry s g g'
  rw [div_eq_mul_inv, ← zpow_sub]
  apply congrArg (fun n : ℤ => a ^ n)
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_sub, (h _).choose_spec, carry_spec χ r hr, carry_spec χ s hs]
  abel

/-- The symbol formula, allowing arbitrary lifts. -/
theorem mk_symbolRep (r : G → ℚ) (hr) :
    H2.mk ρ (symbolRep ρ χ a ha r hr) = symbol ρ χ a ha :=
  symbolRep_eq ..

/-- Recognizing a symbolic cocycle from any expression by rational differences. -/
theorem mk_eq_symbol (r : G → ℚ) (hr : ∀ g, QZ.ofRat (r g) = (χ g).toAdd) (z : Z2 ρ)
    (h : ∀ g g', ∃ k : ℤ, (k : ℚ) = r g + r g' - r (g * g') ∧ z.val g g' = a ^ k) :
    H2.mk ρ z = symbol ρ χ a ha := by
  rw [← mk_symbolRep ρ χ a ha r hr]
  apply congrArg
  apply Subtype.ext
  funext g g'
  obtain ⟨k, hk, hz⟩ := h g g'
  rw [hz, show k = carry r g g' from Int.cast_injective <| hk.trans (carry_spec χ r hr g g').symm]
  rfl

theorem symbol_mul_right (b : A) (hb : ∀ g, ρ g b = b) :
    symbol ρ χ (a * b) (fun g => by rw [map_mul, ha, hb]) =
      symbol ρ χ a ha * symbol ρ χ b hb := by
  unfold symbol
  rw [← map_mul]
  apply congrArg
  apply Subtype.ext
  funext g g'
  exact mul_zpow a b _

private theorem lift_exists :
    ∃ r : G → ℚ, ∀ g, QZ.ofRat (r g) = (χ g).toAdd :=
  ⟨_, fun g => (QZ.ofRat_surjective (χ g).toAdd).choose_spec⟩

theorem symbol_mul_left (ψ : G →* Multiplicative QZ) :
    symbol ρ (χ * ψ) a ha = symbol ρ χ a ha * symbol ρ ψ a ha := by
  obtain ⟨r, hr⟩ := lift_exists χ
  obtain ⟨s, hs⟩ := lift_exists ψ
  rw [← mk_symbolRep ρ χ a ha r hr, ← mk_symbolRep ρ ψ a ha s hs, ← map_mul]
  symm
  apply mk_eq_symbol ρ (χ * ψ) a ha (fun g => r g + s g)
    (fun g => by rw [map_add, hr, hs]; rfl)
  intro g g'
  refine ⟨carry r g g' + carry s g g', ?_, (zpow_add _ _ _).symm⟩
  rw [Int.cast_add, carry_spec χ r hr, carry_spec ψ s hs]
  abel

theorem map_symbol {G' A' : Type} [Group G'] [CommGroup A'] (ρ' : Act G' A')
    (f : G' →* G) (i : A →* A') (he : Equivariant ρ ρ' f i) :
    H2.map ρ ρ' f i he (symbol ρ χ a ha) =
      symbol ρ' (χ.comp f) (i a) (fun g => by rw [← he, ha]) := by
  obtain ⟨r, hr⟩ := lift_exists χ
  rw [← mk_symbolRep ρ χ a ha r hr, H2.map_mk]
  apply mk_eq_symbol ρ' _ _ _ (fun g => r (f g)) (fun g => hr _)
  intro g g'
  rw [map_mul f]
  exact ⟨_, carry_spec χ r hr _ _, map_zpow i _ _⟩

/-- Symbol as homomorphism in character variable. -/
@[expose] def charSymbol : (G →* Multiplicative QZ) →* H2 ρ :=
  MonoidHom.mk' (fun χ => symbol ρ χ a ha) (fun χ ψ => symbol_mul_left ρ χ a ha ψ)

/-- Symbol as homomorphism in coefficient variable, via a hom with fixed image. -/
@[expose] def symHom {B : Type*} [Group B] (i : B →* A) (hi : ∀ g b, ρ g (i b) = i b) :
    B →* H2 ρ :=
  MonoidHom.mk' (fun b => symbol ρ χ (i b) (fun g => hi g b)) (by
    intro b c
    have h := symbol_mul_right ρ χ (i b) (fun g => hi g b) (i c) (fun g => hi g c)
    simpa only [map_mul] using h)

end OAI.NumberTheory.Langlands.CFT
