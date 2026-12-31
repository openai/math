module

public import OAI.Combinatorics.Langlands.CyclicWalkGap

/-!
# Gap identities and single-step cost over valuation rectangles.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Combinatorics.Langlands

open Submodule
open scoped ENNReal

variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
variable {p : ℕ} {v : R → ℝ≥0∞}

structure Grav (p : ℕ) (v : R → ℝ≥0∞) : Prop where
  one : v 1 = 0
  mul (a b) : v (a * b) = v a + v b
  compat {a b} : (p : R) ∣ a - b → v a = v b
  dvd {a b} : v a ≤ v b → ∃ c, (p : R) ∣ b - c * a

lemma gapMap [Module R N] (v : R → ℝ≥0∞) (f : M →ₗ[R] N)
    (X : Submodule R M) (Y : Submodule R N) :
    valGap v (X.map f) Y = valGap v X (Y.comap f) :=
  valGap_map ..

namespace Grav

variable (h : Grav p v) {X Y Z : Submodule R M}
include h

lemma zero (le : X ≤ Y) : valGap v X Y = 0 := valGap_zero h.one le

lemma split (le : X ≤ Y) (Z : Submodule R M) :
    valGap v Y Z = valGap v Y (X ⊔ Z) + valGap v X Z :=
  le_antisymm (valGap_le_split (fun a b ↦ (h.mul a b).le) _) (valGap_split_le le)

lemma add (le : X ≤ Y) (le' : Y ≤ Z) :
    valGap v Z Y + valGap v Y X = valGap v Z X := by
  rw [h.split le' X, sup_of_le_left le]

lemma sup (X Y : Submodule R M) : valGap v (X ⊔ Y) Y = valGap v X Y := by
  rw [h.split (X := X) le_sup_left, h.zero le_rfl, zero_add]

omit h in
lemma inf (v : R → ℝ≥0∞) (X Y : Submodule R M) :
    valGap v X (X ⊓ Y) = valGap v X Y := by
  conv_lhs => enter [2]; rw [← X.range_subtype, LinearMap.range_eq_map]
  conv_rhs => enter [2]; rw [← X.range_subtype, LinearMap.range_eq_map]
  rw [gapMap, gapMap, comap_inf, comap_subtype_self, top_inf_eq]

lemma residue (X : Submodule R R) (hp : (p : R) ∈ X) :
    valGap v ⊤ X = ⨅ a ∈ X, v a := by
  refine valGap_residue (R ∙ (p : R)) X
    ((span_singleton_le_iff_mem ..).mpr hp) h.one ?_
  intro a b hab
  obtain ⟨c, hc⟩ := h.dvd hab
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hc
    exact mem_span_singleton.mpr ⟨r, (mul_comm _ _).trans hr.symm⟩
  rw [← h.mul, h.compat hc]

lemma socle {x : M} (hx : p • x ∈ X) :
    valGap v (R ∙ x) X = ⨅ a : R, ⨅ (_ : a • x ∈ X), v a := by
  rw [← LinearMap.range_toSpanSingleton, LinearMap.range_eq_map, gapMap]
  exact h.residue _ (by simpa [Nat.cast_smul_eq_nsmul] using hx)
