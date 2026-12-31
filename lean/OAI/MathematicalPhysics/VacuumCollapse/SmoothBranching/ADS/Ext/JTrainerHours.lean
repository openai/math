module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Feeding the calendar into a junction

In particular, we take mesh the merged spacing, so still have a pure
time lattice after specializing the slow angle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

abbrev Year.junction (y : Year) : J.Params := ⟨y.menu, y.f, y.f_pos⟩

namespace Slip

abbrev junction (s : Slip) (mz : K) : J.Clk :=
  ⟨mz, s.time.coarse, s.time.slow, s.time.merged⟩

structure Axle (s : Slip) (mz : K) : Prop where
  pos : 0 < mz
  int : IntK mz
  price : Price (s.year.junction.fy (-s.year.junction.geom)) mz

namespace Timing

variable {l : Stage.Lane} {s : Slip} {mz : K}

theorem junction_fast (h : s.Timing l) : IntK (s.junction mz).fast⁻¹ := h.coarse_int

-- Expose the weight as F-units of the slip before arithmetic.

local macro "charges " a:term : tactic =>
  `(tactic| (dsimp only [J.Params.fy, Year.junction, year, Year.f]; eprice [$a]))

theorem junction_valid (h : s.Timing l) (hz : s.Axle mz) :
    (s.junction mz).Valid s.year.junction where
  axial_pos := hz.pos
  fast_pos := h.coarse_pos
  slow_nonneg := h.slow_nonneg
  mesh_pos := h.merged_pos
  axial_price := hz.price
  axial_inv_price := by
    have hm : 1 ≤ mz := (zero_add _).symm.le.trans (IntK.zero.add_one_le hz.int hz.pos)
    exact (Price.one.of_le (inv_pos.mpr hz.pos).le (inv_le_one_of_one_le₀ hm)).mono
      (by charges s.pos)
  fast_price := h.coarse_exact.price.mono (by charges s.pos)
  fast_inv_price := h.coarse_exact.low.inv.mono (by charges s.pos)
  slow_price := h.slow_price
  slow_inv_price := by
    by_cases he : l = .main ∧ s.age = 0
    · unfold J.Params.fy; rw [mul_neg]; exact (h.slow_low he).inv
    · change Price _ s.time.slow⁻¹
      rw [h.slow_zero he, inv_zero]
      exact Price.zero
  mesh_price := h.merged_price.mono (by charges s.pos)
  fast_mesh := h.coarse_merged
  slow_mesh := h.slow_div

end Timing
end Slip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
