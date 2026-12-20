module

public import OAI.NumberTheory.BSD.C13.Casting.Base
public import OAI.NumberTheory.BSD.C13.Frame.Defs
import OAI.NumberTheory.BSD.C13.Frame.Good

/-!
# Width tail of a gate

Bridge the gate threshold (paired markers) with the general split tails.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C13.Casting.Gate

variable {B : Box} {d : ℕ} {I : Scope} {S : Split I}
  {a c : Fin d → ℚ} {b : Axis → ℚ}

section
variable (g : Gate B) (P : Pairs S (Fin d))

/-- Base coefficients. -/
def coef : Axis → ℚ :=
  P.coef (fun _ => g.α) (fun _ => g.γ)

/-- Base of the width tail. -/
def base : Width :=
  S.diag (g.coef P)

theorem coef_y (i) : g.coef P (P.y i) = g.α := by rw [coef, P.coef_y]
theorem coef_z (i) : g.coef P (P.z i) = g.γ := by rw [coef, P.coef_z]

theorem positive : S.Positive (g.coef P) :=
  P.positive_coef.mpr ⟨fun _ => g.alpha_pos, fun _ => g.gamma_pos⟩

theorem pos_base : S.pos (g.base P) := (g.positive P).pos_diag
theorem base_nonneg : 0 ≤ g.base P := (g.positive P).diag_nonneg

theorem pos_of_tail {W : Width} (h : S.inTail (g.base P) W) : S.pos W :=
  h.pos_of_nn (g.base_nonneg P)

theorem coef_lt_iff :
    (∀ j ∈ S.m, g.coef P j < b j) ↔ g.Above (b ∘ P.y) (b ∘ P.z) := by
  simp only [P.forall_mem, coef_y, coef_z]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.v, h.h⟩⟩

theorem tail_diag_iff :
    S.inTail (g.base P) (S.diag b) ↔ g.Above (b ∘ P.y) (b ∘ P.z) :=
  S.inTail_diag_iff.trans (g.coef_lt_iff P)

theorem tail_iff :
    S.inTail (g.base P) (S.diag (P.coef a c)) ↔ g.Above a c := by
  simp only [tail_diag_iff, Function.comp_def, P.coef_y, P.coef_z]

theorem tail_center_iff {t : Fin d → ℚ} :
    S.inTail (g.base P) (P.center a c t) ↔ g.Above a c := by
  rw [← tail_iff]
  constructor
  · intro h
    rw [← P.mm_center a c t]
    exact h.mm
  · exact fun h => P.inTail_center h _

end

namespace Above

variable {g : Gate B} (h : g.Above a c) (P : Pairs S (Fin d))
include h

theorem positive : S.Positive (P.coef a c) :=
  P.positive_coef.mpr ⟨h.v_pos, h.h_pos⟩

theorem tail : S.inTail (g.base P) (S.diag (P.coef a c)) := (g.tail_iff P).mpr h

theorem tail_center (t) : S.inTail (g.base P) (P.center a c t) :=
  (g.tail_center_iff P).mpr h

end Above
end OAI.NumberTheory.BSD.C13.Casting.Gate
