module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# Radius for the outward solve

PRS III.G: distance to the focus axes, thickened by one wavelength.
We use short axes about active foci and include the lattice translates
for periodicity. The set of axes may be empty.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro Metric

namespace Site

variable (s : Site) (b : Bool)

def axis : Set (V 4) :=
  {x | ∃ i t m, s.has i ∧ b = i.origin ∧ |t| ≤ Way.L / 4 ∧
    x = s.way.chart i (tx t 0) + tx 0 (grid m)}

def radius (x : V 4) : ℝ :=
  s.K⁻¹ + (min 1 (infEDist x (s.axis b))).toReal

theorem inv_le_radius (x : V 4) : s.K⁻¹ ≤ s.radius b x :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem radius_le (x : V 4) : s.radius b x ≤ s.K⁻¹ + 1 := by
  unfold radius
  have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left 1 (infEDist x (s.axis b)))
  rw [ENNReal.toReal_one] at this
  gcongr

theorem radius_eq_infDist (h : (s.axis b).Nonempty) (x : V 4) :
    s.radius b x = s.K⁻¹ + min 1 (infDist x (s.axis b)) := by
  unfold radius
  rw [ENNReal.toReal_min ENNReal.one_ne_top (infEDist_ne_top h), ENNReal.toReal_one]
  rfl

theorem lipschitz_radius : LipschitzWith 1 (s.radius b) := by
  rcases (s.axis b).eq_empty_or_nonempty with h | h
  · unfold radius
    simp only [h, infEDist_empty]
    exact (LipschitzWith.const _).weaken zero_le_one
  · rw [funext (radius_eq_infDist s b h)]
    simpa only [zero_add] using
      (LipschitzWith.const s.K⁻¹).add ((lipschitz_infDist_pt (s.axis b)).const_min 1)

end Site

abbrev Loc.radius (l : Loc) (b : Bool) : Hy (V 4 → ℝ) :=
  l.site.radius b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
