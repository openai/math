module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Profile
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell

/-!
# The profile of a mask

A finite family of cells represents the minimum of their supports. A family
of finite site sets can also be used: each gives a cell by taking convex hull
with the origin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Cell

/-- Profile of copies held on a cell. -/
def profile (K : Cell) : Profile :=
  ⟨K.support, K.homog_support, K.support_nonneg⟩

variable (K L : Cell)

@[simp] lemma profile_toPL : K.profile.toPL = K.support := rfl
lemma profile_apply (p : Plane) : K.profile p = K.support p := rfl

@[simp] lemma profile_le_profile : K.profile ≤ L.profile ↔ K ≤ L := K.support_le_support L

@[simp] lemma profile_zero : profile 0 = 0 :=
  Profile.toPL_injective support_zero

@[simp] lemma profile_sup : (K ⊔ L).profile = K.profile ⊔ L.profile :=
  Profile.toPL_injective (support_sup ..)

@[simp] lemma profile_add : (K + L).profile = K.profile + L.profile :=
  Profile.toPL_injective (support_add ..)

lemma profile_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).profile = K.profile.scale a := by
  apply Profile.toPL_injective
  rw [Profile.toPL_scale, max_eq_left ha]
  exact K.support_smul ha

end Cell

namespace Profile

/-- Integrated depth of a profile (with respect to half arc length). -/
def mass (f : Profile) : ℝ := ∫ p, f p ∂angular

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]

/-- Profile of a value held at a finite set of sites, and also at zero. -/
def span (s : Finset Plane) : Profile := (Cell.hull s).profile

@[simp] theorem span_empty : span ∅ = 0 := by simp [span]

@[simp] theorem span_vertices (K : Cell) : span K.vertices = K.profile := by simp [span]

theorem span_le_span {s t : Finset Plane} :
    span s ≤ span t ↔ Cell.hull s ≤ Cell.hull t := Cell.profile_le_profile ..

theorem span_mono : Monotone span :=
  fun _ _ h => span_le_span.mpr <| Cell.hull_le.mpr fun _ hx => Cell.mem_hull (h hx)

variable {ι : Type} [Finite ι] [Nonempty ι] (s : ι → Finset Plane)

/-- Profile of the mask `s`. -/
def mask : Profile :=
  letI := Fintype.ofFinite ι
  Finset.univ.inf' Finset.univ_nonempty (fun i => span (s i))

theorem le_mask {g : Profile} : g ≤ mask s ↔ ∀ i, g ≤ span (s i) := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

theorem mask_le (i : ι) : mask s ≤ span (s i) := (le_mask s).mp le_rfl i

theorem le_mask_apply {p : Plane} {a : ℝ} :
    a ≤ mask s p ↔ ∀ i, a ≤ span (s i) p := by
  let := Fintype.ofFinite ι
  simp [mask, Finset.le_inf'_iff]

theorem exists_mask_eq (p : Plane) : ∃ i, mask s p = span (s i) p := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => span (s i) p)
  exact ⟨i, le_antisymm (mask_le s i p) ((le_mask_apply s).mpr hi)⟩

@[simp]
theorem mask_const (s : Finset Plane) : mask (fun _ : ι => s) = span s :=
  le_antisymm (mask_le _ (Classical.arbitrary _)) ((le_mask _).mpr (fun _ => le_rfl))

end Profile

end OAI.NumberTheory.ExtendedRiemannHypothesis
