module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoCanopy

/-!
# An analytic motion of the station cells

See the ADS motion argument (qpackwall). Besides analyticity we require
first-order control of gaps, relative to their size on the periodic circle.
This is a condition along the arc, no joint lifting in its parameter needed!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Analytic motion of a grid. Together with pointwise `Grid.Reg` on the
arc, this gives separation, width, center prices etc., and in particular
the hypothesis of tiny relative changes in `rel_q` then has nonvanishing
denominator for distinct sites.

No absolute smallness hypothesis on the common translation. -/
structure GapArc (g : K → Grid) : Prop where
  arc : Arc g
  zero_iff {t} : t ∈ delta → ∀ i, (g t).u i = 0 ↔ (g 0).u i = 0
  rel_u {t} : t ∈ delta → ∀ i, Price 20 (((g t).u i - (g 0).u i) / (g 0).u i)
  rel_q {t} : t ∈ delta → ∀ {i j}, (g 0).u i ≠ 0 → (g 0).u j ≠ 0 →
    Price 20 ((((g t).q i - (g t).q j) - ((g 0).q i - (g 0).q j)) /
      K.sin ((g 0).q i - (g 0).q j))

theorem GapArc.const (c : Grid) : GapArc (fun _ => c) where
  arc := .const c
  zero_iff _ _ := Iff.rfl
  rel_u _ _ := by rw [sub_self, zero_div]; exact .zero
  rel_q := by intro t ht i j hi hj; rw [sub_self, zero_div]; exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid
