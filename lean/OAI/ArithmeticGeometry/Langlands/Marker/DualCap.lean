module

public import OAI.ArithmeticGeometry.Langlands.Marker.Basic
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reward
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Dipole
import OAI.ArithmeticGeometry.Langlands.Word.RedLin

/-!
# The row kernel and column image of a physical marker
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Marker

open NumberTheory.Langlands GaloisReciprocity

open _root_.Matrix BlochKato.Cal

variable {m R : Type} [Fintype m] [CommRing R] {n : Type} [Unique n]

lemma row_eq_tag (v : Marker m R) {u : R} (hu : IsUnit u)
    (x y : m → R) :
    (replicateRow n (u • v.hot)) *ᵥ x = (replicateRow n (u • v.hot)) *ᵥ y ↔
      y - x ∈ v.toTag.T := by
  change _ ↔ v.hot ⬝ᵥ (y-x) = 0
  rw [eq_comm, ← sub_eq_zero, ← mulVec_sub]
  change (fun _ : n => (u • v.hot) ⬝ᵥ (y-x)) = 0 ↔ _
  generalize y-x = z; simp [funext_iff, hu.mul_right_eq_zero]

variable [Fintype n]

lemma col_shift_tag (v : Marker m R) (x y : m → R) :
    (∃ z, y = Port.std.shift x ((replicateCol n v.cold) *ᵥ z)) ↔
      y - x ∈ v.toTag.S := by
  change _ ↔ y - x ∈ Submodule.span R {v.cold}
  rw [Submodule.mem_span_singleton]

  have e (z : n → R) : y = Port.std.shift x ((replicateCol n v.cold) *ᵥ z) ↔
      (z default) • v.cold = y - x := by
    rw [@eq_comm _ _ (y-x), sub_eq_iff_eq_add']
    have f : replicateCol n v.cold *ᵥ z = (z default) • v.cold := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [f]
    rfl
  simp only [e]
  exact ⟨fun ⟨z,h⟩ => ⟨_, h⟩, fun ⟨a,h⟩ => ⟨fun _ => a, h⟩⟩

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {v : Marker m K}

lemma Valid.row_on (h : v.Valid) (k) {u : Word K k} (hu : IsUnit u) :
    On (replicateRow n (u • (v.sig k).hot)) := by
  obtain ⟨z,hz⟩ := (h.hot_red k).exists_dot_one h.hot_unit
  exact Vent.single_on n hu hz

lemma Valid.col_into (h : v.Valid) (k) :
    Into (replicateCol n (v.sig k).cold) := by
  obtain ⟨z,hz⟩ := (h.cold_red k).exists_dot_one h.cold_unit
  rw [dotProduct_comm] at hz
  simpa using Vent.single_into n isUnit_one hz

end OAI.ArithmeticGeometry.Langlands.Marker
