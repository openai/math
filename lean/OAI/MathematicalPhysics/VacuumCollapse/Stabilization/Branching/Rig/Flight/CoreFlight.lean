module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight

/-!
# Geometric input for the optical placement construction

See Mj2, Ml2, Xc4. We encode conditions on rays as tests at
physical (Cartesian puncture-coordinate) scale. We use
exponentially controlled tails in both directions; if placing
with an actual latitude cap, go only through a finite future stop.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Flight

open SmoothBranching.Bichar Set
open scoped Matrix Matrix.Norms.Elementwise

lemma work_full {c : ℝ} (hc : 1 ≤ c) : work c = Cyl.X := by
  refine Set.ext fun x => and_iff_left_of_imp fun hx => le_trans ?_ hc
  rw [div_le_iff₀ (rad_pos_iff.mpr hx), one_mul]
  exact (le_abs_self _).trans ((norm_le_pi_norm x 0).trans (norm_le_rad _))

structure Good (c B ν : ℝ) (g : Met) (h : Half) (x : V 4) (p : V 3) : Prop where
  segment : (h = .past ∨ 1 ≤ c) → ∀ q, 0 ≤ h.sign * (q - x 0) → Segment c g h x p q
  future : c < 1 → h = .future → ∃ q,
    Segment c g h x p q ∧ (q - x 0) ≤ B * rad x ∧ q / rad (pos g x p q) = c
  bounds : ∀ q, Segment c g h x p q → Bounds B ν g x p q

lemma Good.past {c B ν : ℝ} {g : Met} {h : Half} {x : V 4} {p : V 3}
    (a : Good c B ν g h x p) (hh : h = .past) :
    ∀ q ≤ x 0, Segment c g h x p q :=
  fun q hq => a.segment (.inl hh) q (by simpa [hh])

structure Cone (c B ν : ℝ) (g : Met) (h : Half) (x : V 4) (p : V 3) : Prop
    extends Good c B ν g h x p where
  lens : ∀ q, Segment c g h x p q → Lens B ν g x p q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight
