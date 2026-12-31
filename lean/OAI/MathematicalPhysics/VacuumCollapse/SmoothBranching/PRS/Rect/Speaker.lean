module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardSpeaker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial

/-!
# Transmission from lenses to chamber problems

Localizing the emission construction of PRS VI.D–E. The emitter works in
log-time on one chamber, with a spatial torus behind it. This file specifies
its inputs from a *Cartesian* background and damping profile, using the
scale-normalized camera of House. The extension to the back of the torus
is by a fixed, purely spatial compression: everything comes from the same
lens, and on slightly more than the working cylinder there is no compression.

`TransmissionAPI` gives the validity checks at periodic stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect

set_option autoImplicit false

public section
noncomputable section

open Filter Set Cyl Render House
open scoped ContDiff Topology

private theorem press_exists : ∃ p, Constraint.DiskCompression 0.121 0.124 p :=
  Constraint.exists_diskCompression (by norm_num) (by norm_num) (by norm_num)

/-- Spatial compression from torus to disk. -/
def press : V 3 → V 3 := press_exists.choose

theorem press_spec : Constraint.DiskCompression 0.121 0.124 press :=
  press_exists.choose_spec

/-- Apply the spatial compression in spacetime. -/
@[expose] def pressAt (z : V 4) : V 4 :=
  tx (z 0) (press (sp z))

theorem pressAt_cd : ContDiff ℝ ∞ pressAt :=
  (txCLE 3).contDiff.comp ((contDiff_apply ℝ ℝ (0 : Fin 4)).prodMk
    (press_spec.cd.comp contDiff_sp))

@[simp] theorem pressAt_time (z : V 4) : pressAt z 0 = z 0 := by simp [pressAt]

theorem pressAt_range (z : V 4) : rad (sp (pressAt z)) < 0.124 := by
  rw [pressAt, sp_tx]
  exact press_spec.range _

theorem pressAt_eq {z : V 4} (hz : rad (sp z) ≤ 0.121) :
    pressAt =ᶠ[𝓝 z] id := by
  filter_upwards [(continuous_sp.tendsto z).eventually (press_spec.eq _ hz)] with x hx
  rw [pressAt, hx, id_eq, tx_sp, id_eq]

/-- Emitter background in a chamber. Use gauge target recalibrated on
the Cartesian background itself. -/
@[expose] def lensSpeaker (b : Bool) (g : Fabric) (d : VField) : Speaker where
  u t x := outU b g (tx t (press x))
  p t x := outS b d (-gau d g) (tx t (press x))

section
variable (b : Bool) (g : Fabric) (d : VField) {z : V 4}

theorem lensSpeaker_u :
    (lensSpeaker b g d).u.uncurry = outU b g ∘ pressAt := rfl

theorem lensSpeaker_p :
    (lensSpeaker b g d).p.uncurry = outS b d (-gau d g) ∘ pressAt := rfl

theorem lensSpeaker_u_eq (hz : rad (sp z) ≤ 0.121) :
    (lensSpeaker b g d).u.uncurry =ᶠ[𝓝 z] outU b g :=
  (pressAt_eq hz).mono fun _ h => congrArg (outU b g) h

theorem lensSpeaker_p_eq (hz : rad (sp z) ≤ 0.121) :
    (lensSpeaker b g d).p.uncurry =ᶠ[𝓝 z] outS b d (-gau d g) :=
  (pressAt_eq hz).mono fun _ h => congrArg (outS b d (-gau d g)) h

end

/-- At periodic stations. The order bound includes slack for the gauge
target and the curvature calculation. -/
class TransmissionAPI : Prop where
  station (b : Bool) {g : Fabric} {d : VField} {k p : ℕ}
      (hk : 4 ≤ k) (hg : Sound ↑(k+1 : ℕ) g X)
      (hd : ∀ x ∈ X, ContDiffAt ℝ k d x)
      (eg : Echo p g) (ed : Echo p d) :
    (lensSpeaker b g d).Periodic (Cyl.shift p) ∧
    (lensSpeaker b g d).Valid k univ ∧
    (lensSpeaker b g d).Vac univ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect
