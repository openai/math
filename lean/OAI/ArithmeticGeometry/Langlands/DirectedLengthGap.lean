module

public import OAI.ArithmeticGeometry.Langlands.CyclicWeightValuation

import OAI.Combinatorics.Langlands.CyclicWalkGap

/-!
# Length and directed gap: formal properties
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Combinatorics.Langlands NumberTheory.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

@[gcongr] theorem boxOut_mono {X' Y' : Submodule A M} (hx : X ≤ X') (hy : Y' ≤ Y) :
    boxOut p X Y ≤ boxOut p X' Y' := by
  rw [boxOut_eq, boxOut_eq]
  exact valGap_mono hx hy

theorem boxOut_zero (h : X ≤ Y) : boxOut p X Y = 0 := by
  rw [boxOut_eq]
  exact valGap_zero (boxVal_one p) h

@[simp] theorem boxOut_self (X : Submodule A M) : boxOut p X X = 0 := boxOut_zero le_rfl

@[simp] theorem boxOut_bot_left (Y : Submodule A M) : boxOut p ⊥ Y = 0 := boxOut_zero bot_le

@[simp] theorem boxOut_top_right (X : Submodule A M) : boxOut p X ⊤ = 0 := boxOut_zero le_top

theorem boxOut_le_split (X Y Z : Submodule A M) :
    boxOut p X Z ≤ boxOut p X (Y ⊔ Z) + boxOut p Y Z := by
  simp only [boxOut_eq]
  exact valGap_le_split (fun a b ↦ (boxVal_mul p a b).le) Y

theorem boxOut_split (h : Y ≤ X) (Z : Submodule A M) :
    boxOut p X Z = boxOut p X (Y ⊔ Z) + boxOut p Y Z := by
  refine le_antisymm (boxOut_le_split ..) ?_
  simp only [boxOut_eq]
  exact valGap_split_le h

theorem boxOut_add (hy : Y ≤ X) (hz : Z ≤ Y) :
    boxOut p X Y + boxOut p Y Z = boxOut p X Z := by
  rw [boxOut_split hy Z, sup_eq_left.mpr hz]

theorem boxOut_triangle (X Y Z : Submodule A M) :
    boxOut p X Z ≤ boxOut p X Y + boxOut p Y Z :=
  (boxOut_le_split X Y Z).trans (add_le_add (boxOut_mono le_rfl le_sup_left) le_rfl)

theorem boxOut_sup_left (X Y : Submodule A M) : boxOut p (X ⊔ Y) Y = boxOut p X Y := by
  rw [boxOut_split (Y := X) le_sup_left Y, boxOut_self, zero_add]

theorem boxOut_mono_left (hx : X ≤ Y ⊔ Z) : boxOut p X Z ≤ boxOut p Y Z := by
  rw [← boxOut_sup_left Y Z]
  exact boxOut_mono hx le_rfl

theorem boxOut_iSup {ι : Sort*} (X : ι → Submodule A M) (h : Directed (· ≤ ·) X)
    (Y : Submodule A M) :
    boxOut p (⨆ i, X i) Y = ⨆ i, boxOut p (X i) Y := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty, iSup_of_empty, boxOut_bot_left]; rfl
  · simp only [boxOut_eq]
    exact valGap_iSup X h

theorem boxOut_map (f : M →ₗ[A] N) (X : Submodule A M) (Y : Submodule A N) :
    boxOut p (X.map f) Y = boxOut p X (Y.comap f) := by
  rw [boxOut_eq, boxOut_eq]
  exact valGap_map f _ X Y

theorem boxOut_map_le (f : M →ₗ[A] N) (X Y : Submodule A M) :
    boxOut p (X.map f) (Y.map f) ≤ boxOut p X Y := by
  rw [boxOut_map]
  exact boxOut_mono le_rfl (map_le_iff_le_comap.mp le_rfl)

theorem boxOut_comap_le (f : M →ₗ[A] N) (X Y : Submodule A N) :
    boxOut p (X.comap f) (Y.comap f) ≤ boxOut p X Y := by
  rw [← boxOut_map]
  exact boxOut_mono (map_le_iff_le_comap.mpr le_rfl) le_rfl

theorem boxOut_map_eq (f : M →ₗ[A] N) (X : Submodule A M) (h : f.ker ≤ Y) :
    boxOut p (X.map f) (Y.map f) = boxOut p X Y := by
  rw [boxOut_map, comap_map_eq, sup_eq_left.mpr h]

theorem boxOut_comap_eq (f : M →ₗ[A] N) {X Y : Submodule A N} (hy : Y ≤ X)
    (h : X ≤ f.range ⊔ Y) :
    boxOut p (X.comap f) (Y.comap f) = boxOut p X Y := by
  rw [← boxOut_map, map_comap_eq, inf_comm, ← boxOut_sup_left,
    inf_sup_assoc_of_le _ hy, inf_eq_left.mpr h]

theorem boxOut_comap_surjective (f : M →ₗ[A] N) (hf : Surjective f) (X Y : Submodule A N) :
    boxOut p (X.comap f) (Y.comap f) = boxOut p X Y := by
  rw [← boxOut_map, map_comap_eq, LinearMap.range_eq_top.mpr hf, top_inf_eq]

theorem boxOut_top_subtype (X Y : Submodule A M) :
    boxOut p ⊤ (Y.comap X.subtype) = boxOut p X Y := by
  rw [← boxOut_map, map_subtype_top]

theorem boxOut_inf_right (X Y : Submodule A M) : boxOut p X (X ⊓ Y) = boxOut p X Y := by
  rw [← boxOut_top_subtype, comap_inf, comap_subtype_self, top_inf_eq, boxOut_top_subtype]

theorem boxOut_mono_right (hy : X ⊓ Z ≤ Y) : boxOut p X Y ≤ boxOut p X Z := by
  rw [← boxOut_inf_right X Z]
  exact boxOut_mono le_rfl hy

theorem boxOut_sup_sup_le (X Y Z : Submodule A M) :
    boxOut p (X ⊔ Z) (Y ⊔ Z) ≤ boxOut p X Y :=
  (boxOut_mono_left (Y := X) (sup_le_sup le_rfl le_sup_right)).trans
    (boxOut_mono le_rfl le_sup_left)

theorem boxOut_inf_inf_le (X Y Z : Submodule A M) :
    boxOut p (X ⊓ Z) (Y ⊓ Z) ≤ boxOut p X Y := by
  apply le_trans _ (boxOut_mono (X := X ⊓ Z) inf_le_left le_rfl)
  exact boxOut_mono_right (le_inf inf_le_right (inf_le_left.trans inf_le_right))

/-- Exact splitting across a submodule (valuation modularity). -/
theorem boxOut_split_exact (h : Y ≤ X) (Z : Submodule A M) :
    boxOut p X Y = boxOut p X (Y ⊔ Z) + boxOut p (X ⊓ Z) (Y ⊓ Z) := by
  rw [boxOut_split (Y := X ⊓ Z) inf_le_left Y, inf_sup_assoc_of_le _ h,
    boxOut_inf_right, sup_comm Z Y]
  congr 1
  rw [← boxOut_inf_right, inf_right_comm, inf_eq_right.mpr h]

theorem boxOut_map_add_ker (f : M →ₗ[A] N) (h : Y ≤ X) :
    boxOut p (X.map f) (Y.map f) + boxOut p (X ⊓ f.ker) (Y ⊓ f.ker) =
      boxOut p X Y := by
  rw [boxOut_map, comap_map_eq, ← boxOut_split_exact h]

section frobenius

variable (j : ℤ)

theorem boxOut_map_frob {σ : A →+* A} [RingHomSurjective σ]
    (hσ : ∀ x, σ x = boxPhi p j x)
    (f : M →ₛₗ[σ] N) (X : Submodule A M) (Y : Submodule A N) :
    boxOut p (X.map f) Y = (p : ℝ≥0∞)^j * boxOut p X (Y.comap f) := by
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hf : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [boxOut_eq, boxOut_eq, valGap_map]
  apply valGap_scale (ENNReal.zpow_pos hp hf j).ne' (ENNReal.zpow_ne_top hp hf j)
  intro a
  rw [hσ, boxVal_boxPhi]

/-- The map-comap formula has the Frobenius modulus. -/
theorem boxOut_map_phi (f : M →ₛₗ[(boxPhi p j : A →+* A)] N)
    (X : Submodule A M) (Y : Submodule A N) :
    boxOut p (X.map f) Y = (p : ℝ≥0∞)^j * boxOut p X (Y.comap f) :=
  boxOut_map_frob j (fun _ ↦ rfl) f X Y

end frobenius

end OAI.ArithmeticGeometry.Langlands
