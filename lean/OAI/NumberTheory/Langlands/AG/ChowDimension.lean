module

public import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Integer dimensions

Small convenience API for finite-dimensional spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k} {s t : Set X.Pt} {i j : ℤ}

/-- Dimension of closure of point as an integer. Use for finite-dimensional
spaces. -/
def iDim (x : X.Pt) : ℤ := (dimCl x).toNat

lemma iDim_nonneg (x : X.Pt) : 0 ≤ iDim x := Int.natCast_nonneg _

lemma iDim_of_dimCl {x : X.Pt} {n : ℕ} (h : dimCl x = n) : iDim x = n := by
  simp [iDim, h]

lemma iDim_eq_of_dimCl {Y : Space k} {x : X.Pt} {y : Y.Pt} (h : dimCl x = dimCl y) :
    iDim x = iDim y := by
  simp [iDim, h]

lemma dimCl_ne_top_of_dim (h : dim X ≠ ⊤) (x : X.Pt) : dimCl x ≠ ⊤ := by
  intro hx
  apply h
  apply top_unique
  simpa [hx] using dimCl_le_dim x

lemma iDim_le (h : dim X ≠ ⊤) {x y : X.Pt} (hxy : x ≤ y) : iDim y ≤ iDim x :=
  Int.ofNat_le.mpr <| ENat.toNat_le_toNat (dimCl_le hxy) (dimCl_ne_top_of_dim h x)

lemma iDim_lt (h : dim X ≠ ⊤) {x y : X.Pt} (hxy : x < y) : iDim y < iDim x := by
  have := ENat.toNat_le_toNat (dimCl_add_one_le hxy) (dimCl_ne_top_of_dim h x)
  rw [ENat.toNat_add (dimCl_ne_top_of_dim h y) (by simp), ENat.toNat_one] at this
  exact Int.ofNat_lt.mpr this

/-- Points of dimension at most `i`. Use for finite-dimensional
spaces. -/
def dimLE (X : Space k) (i : ℤ) : Set X.Pt := {x | iDim x ≤ i}

@[simp] lemma mem_dimLE {x : X.Pt} : x ∈ dimLE X i ↔ iDim x ≤ i := Iff.rfl

lemma dimLE_mono (h : i ≤ j) : dimLE X i ⊆ dimLE X j :=
  fun _ hx => le_trans hx h

lemma dimLE_closurePt (h : dim X ≠ ⊤) (x : X.Pt) : closure {x} ⊆ dimLE X (iDim x) :=
  fun _ hy => iDim_le h (pt_le_iff.mpr hy)

lemma dimSet_le_nat (h : dim X ≠ ⊤) (n : ℕ) :
    dimSet s ≤ n ↔ s ⊆ dimLE X n := by
  rw [dimSet_le_iff]
  change _ ↔ ∀ ⦃x⦄, x ∈ s → iDim x ≤ ↑n
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (dimCl_ne_top_of_dim h x)
  rw [iDim_of_dimCl hm.symm, ← hm, ← WithBot.coe_natCast, WithBot.coe_le_coe]
  simp

lemma dim_le_nat (h : dim X ≠ ⊤) (n : ℕ) :
    dim X ≤ n ↔ Set.univ ⊆ dimLE X n := by
  rw [← dimSet_le_nat h, dimSet_univ]

lemma exists_dim_le_nat (h : dim X ≠ ⊤) : ∃ n : ℕ, dim X ≤ n := by
  cases hx : dim X with
  | bot => exact ⟨0, bot_le⟩
  | coe d =>
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp (show d ≠ ⊤ from by rintro rfl; exact h hx)
    exact ⟨n, le_rfl⟩

end OAI.NumberTheory.Langlands.AG
