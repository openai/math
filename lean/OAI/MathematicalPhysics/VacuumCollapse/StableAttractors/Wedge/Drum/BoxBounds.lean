module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI

-- internal

/-!
# Position in a comoving shell

One often chooses reference time so the depth matches the current
radius; this puts points with controlled slope into a bounded spatial box,
away from the center in the transverse variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false
open scoped Accelerate

public section

open Gauge

theorem Sound.depth_shift {D : Drum} (hd : D.Sound) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    depth D.b (t - Real.log a / D.b.κ) t = a := /-impl-/ by
  rw [depth, sub_sub_cancel, mul_div_cancel₀ _ hd.κ_pos.ne', Real.exp_log ha]

variable {G : Gauge} {x : ℋ (X 4)}

section
variable {D : Drum}

/-- Slope control in the band. -/
theorem Sound.v_band (hd : D.Sound) (hx : Ev (x ∈ D.band 1)) :
    G.Dom (D.v x) (D.ρ x) := /-impl-/ by
  apply Dom.of_const (C := D.upper - D.lower + 2)
  evt [hx]
  rw [abs_of_nonneg (hd.ρ_nonneg _)]
  exact (hd.band_subset_cove hx.1 ⟨le_rfl, hx.2⟩).2

/-- With slope control, each relative coordinate is bounded by its natural size. -/
theorem Sound.rel_dom (hd : D.Sound) (hv : G.Dom (D.v x) (D.ρ x)) (i : Fin 3) :
    G.Dom (D.rel x i) (D.ρ x ^ wt D.b i) := /-impl-/ by
  induction i using Fin.cases with
  | zero => simpa only [wt_zero, Real.rpow_one] using! hv
  | succ i =>
    simp only [wt_succ]
    exact Dom.of_le (Ev.all
      ((Weights.coord_le hd.weights (D.θ x) i).trans (le_abs_self _)))

end

/-- When depth and radius agree, spatial comoving coordinates are bounded,
with transverse length bounded below (gauge sense). -/
theorem box_bounds {D : ℋ Drum} {r : ℋ ℝ}
    (hd : Ev D.Sound) (hf : ∃ b, Ev (D.b = b))
    (he : Ev (depth D.b r (x 0) = D.ρ x))
    (hv : G.Dom (D.v x) (D.ρ x)) :
    G.Dom (X.tail (uncom D.o D.b r x)) 1 ∧
    G.Dom (1 : ℋ ℝ) ‖X.tail (X.tail (uncom D.o D.b r x))‖ := /-impl-/ by
  obtain ⟨b, hb⟩ := hf
  have hw : Weights b := by
    refine Ev.const_iff.mp ?_
    evt [hd, hb]
    exact hb ▸ hd.weights
  have hp : Ev (0 < D.ρ x) := he.mono fun h => h ▸ depth_pos ..
  let y : ℋ (X 3) := X.tail (uncom D.o D.b r x)
  -- Radius becomes 1; thus transverse length is neither small nor large.
  have e : Ev (rho b (X.tail y) = 1) := by
    evt [he, hd, hb, hp]
    have hw' : Weights D.b := hd.weights
    unfold y
    rw [← hb, tail_uncom, tail_dil, he, hw'.rho_adil (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  have a : G.Dom (X.tail y) 1 := hw.rho_dom_one.mp (Dom.refl.congr_right e)
  refine ⟨Dom.tuple (Fin.cases ?_ (fun i => a.coord i)),
    hw.one_dom_rho.mp (Dom.refl.congr e)⟩
  -- Longitudinal position: just divide by depth.
  have eq : Ev ((D.ρ x)⁻¹ * D.v x = y 0) := by
    evt [he]
    unfold y
    rw [tail_uncom, he, dil_first]
    rfl
  exact ((hv.mul_left _).congr eq).congr_right (hp.mono fun hp => inv_mul_cancel₀ hp.ne')

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
