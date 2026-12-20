module

public import OAI.NumberTheory.BSD.C13.Layout

/-!
# Horizontal page shape

All horizontal coordinates centered according to the layout, with a uniform width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C13
open BSD.Mixed

theorem Layout.shape_eq {X : Case} {d : ℕ} (L : Layout X d) (c t : Fin d → ℚ) :
    L.shape c t = ∑ i, (L.pair i).line (t i) (c i) := by
  apply Shape.ext
  · rw [Shape.sum_z]
    change L.zScope = _
    ext j : 1; simp [L.zScope_eq, Layout.z, eq_comm]
  · rw [Shape.sum_u]
    change L.muScope = _
    ext j : 1; simp [L.muScope_eq, Layout.mu, eq_comm]
  · rw [Shape.sum_w]
    exact L.hWidth_eq c t

variable (X : Case) (dir : Fin X.a)
  {d : ℕ} (z : Fin d ↪ ℕ) (t : Fin d → ℚ) (c : ℚ)

/-- The mixed horizontal shape. Definitionally the single slot's line if `d=1`. -/
def page : Shape :=
  (⟨dir, z⟩ : Layout X d).shape (fun _ => c) t

theorem page_one (z : Fin 1 ↪ ℕ) (t : Fin 1 → ℚ) (c : ℚ) :
    page X dir z t c = (slot X dir (z 0)).line (t 0) c := rfl

theorem page_eq :
    page X dir z t c = ∑ i, (slot X dir (z i)).line (t i) c :=
  (⟨dir, z⟩ : Layout X d).shape_eq (fun _ => c) t

end OAI.NumberTheory.BSD.C13
