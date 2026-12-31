module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Relaxing bounds on a medium
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Slab
variable {ι : Type} [Fintype ι]

variable {k : Scale} {s : ℋ (Setup ι)} {G P : ℋ (Medium ι)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ}

theorem Quiet.mono {u : ℋ (St E)} (h : Quiet k a u) (hab : a ≤ b) :
    Quiet k b u :=
  fun w y => (h w y).mono (mul_le_mul_of_nonneg_right hab (by positivity))

theorem Bounds.mono (h : Bounds k a G) (hab : a ≤ b) : Bounds k b G where
  wave := h.wave
  small y := (h.small y).mono hab
  gap y ξ := (h.gap y ξ).trans (((k.pow_mag a).1.mono hab).dom.mul .refl)

theorem Mild.mono (h : Mild k a s) (hab : a ≤ b) : Mild k b s :=
  ⟨h.hyper.mono hab, h.quiet.mono hab, h.outlet.mono hab, h.inlet.mono hab, h.fits⟩

variable {n d d' : ℕ} {times : ℋ (Set ℝ)}

theorem Admissible.mono (h : Admissible k n d b G times P)
    (hd : d' ≤ d) (hab : a ≤ b) : Admissible k n d' a G times P where
  wave := h.wave
  level := h.level.imp_left hd.trans
  lower := h.lower
  low w y hw hy := (h.low w y (hw.trans hd) hy).mono (neg_le_neg hab)
  high t ht := (h.high t ht).mono (neg_le_neg hab)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
