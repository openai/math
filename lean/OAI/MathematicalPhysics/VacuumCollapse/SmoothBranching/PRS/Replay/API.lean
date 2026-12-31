module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSignal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Roll

/-!
# Replay theorem

Reconstructs a solution to the chamber phase feedback equation (PRS III.E,
IV.C) from calibrated circuit kits at a WKB site.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay

set_option autoImplicit false

public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab.Laser Stab.Port.Control Circuit
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Given kits (for all echo counts) solving the feedback circuit,
and a growth rate for the twist beating the long-wave estimate, replay
to get a solution in the chamber. `M` lets us transmit defect constraints
for use in certifying a spectral jump. -/
class API : Prop where
  replay (w : Theater) (d : Hy (Bool → ℝ)) (side : Bool)
      (z : Hy ℂ) (band : Hy Band) (M : Hy (ℂ → Prop))
      (j : Hy ℕ) (speed : Hy ℝ) :
    let F : Hy Form := w.site.form d side
    w.Online →
    Tame w.scale.sub F.P →
    Ev (∀ x, F.P (x + tx F.d 0) = F.P x) →
    Near Filter.atTop j →
    Ev (Signal.Volley j speed F.P) →
    ‖z‖ ≲[w.scale.sub] 1 →
    Ev (1 ≤ speed) →
    Ev (Real.exp (2 * speed * F.d) ≤ ‖z‖) →
    (∀ N : Hy ℕ, Ev (2 ≤ N) →
      ∃ k : Hy Kit, Ev (k.N = N ∧ k.band = band) ∧ Armed w.scale F k z M) →
    ∃ defect : Hy ℂ, Good w.scale F z band defect ∧ Ev (band.active → M defect)

variable {Ω : Scale} {F : Hy Form} {z : Hy ℂ}
variable {band band' : Hy Band} {defect defect' : Hy ℂ}

private lemma tame_congr {f g : Hy Wave} (h : Tame Ω.sub f)
    (e : Ev (f = g)) : Tame Ω.sub g := by
  constructor
  · filter_upwards [h.cd, e] with i h e
    exact e ▸ h
  · intro x
    exact (h.jets x).congr (e.mono fun e => Filter.EventuallyEq.of_eq e.symm)

lemma Good.congr_band (h : Good Ω F z band defect)
    (e : Ev (band = band')) (q : Ev (defect = defect')) :
    Good Ω F z band' defect' := by
  constructor
  · filter_upwards [h.guardBand, e] with i h e
    exact e ▸ h
  · exact tame_congr h.column (e.mono fun e => congrArg _ e)
  · exact tame_congr h.sense (e.mono fun e => congrArg _ e)
  · refine h.rolled.congr ?_
    filter_upwards [e] with i e
    rw [e]
  · filter_upwards [h.quiet, e] with i h e
    exact e ▸ h
  · filter_upwards [h.inactive, e, q] with i h e q
    rw [← e, ← q]
    exact h
  · intro f y target hf hy ht hi
    have hi' : Ev (band.active = false → target = 0) := by
      filter_upwards [e, hi] with i e hi
      exact e.symm ▸ hi
    obtain ⟨v, hv, hu⟩ := h.voice f y target hf hy ht hi'
    refine ⟨v, hv.congr_input e (.of_forall rfl) (.of_forall rfl) (.of_forall rfl), ?_⟩
    filter_upwards [hu, q] with i hu q
    exact q ▸ hu

lemma Good.inactive_blank (h : Good Ω F z band defect) (hi : Ev (band.active = false)) :
    Good Ω F z Band.blank 0 := by
  apply h.congr_band
  · filter_upwards [h.guardBand, hi] with i h hi
    exact h.blank hi
  · filter_upwards [h.inactive, hi] with i h hi
    exact h hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay
