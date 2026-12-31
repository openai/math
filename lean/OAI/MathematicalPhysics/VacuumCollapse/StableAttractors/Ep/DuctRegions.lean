module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-! # Duration of a duct

In log units, bounded by wire budget plus 1.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DuctRegions

set_option autoImplicit false

open scoped Price

variable [Epoch] [Designed] [DuctRegions] {p : ℋ Port}

lemma duration (i : ℋ ℤ) (hp : Ev (board.HasOut p)) :
    Ev ((duct p i).stop - (duct p i).birth ≤ (2.05 * b + 1) * Real.log K.val) := /-impl-/ by
  have mark_bd : Ev (mark (board.shift p) ≤ 2.05 * b * Real.log K.val) := by
    by_cases wire : Ev (board.IsWire p)
    · exact (wire_delay p wire).mono fun h => (div_le_iff₀ (Real.log_pos K.one_lt)).mp h.2
    · evt [hp, Ev.not_iff.mpr wire] with hp n
      unfold Board.shift
      split
      · exact (n (hp.wire ‹_›)).elim
      · rw [mark_zero]
        have hb : 0 < b :=
          mul_pos (Epoch.tiny_pos _) (add_pos (by norm_num) (one_div_pos.mpr κ_pos))
        exact mul_nonneg (mul_nonneg (by norm_num) hb.le) (Real.log_pos K.one_lt).le
  have g := DuctRegions.geo i hp
  obtain ⟨c, e⟩ := g.stop
  have large : Ev (c - gateTime ≤ Real.log K.val) := Filter.tendsto_atTop.mp K.log_tendsto _
  evt [mark_bd, g.start, e, large] with m s e large
  rw [s, add_mul, one_mul]
  rw [mark_add] at e
  price only [e, m, large]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DuctRegions
