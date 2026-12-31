module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotFrame.Glide

/-!
# Static and moving readouts

Between mesh times we read the rescaled velocity in a fixed slot frame
or let the frame glide with its prescribed boost.
At the beginning of the interval the moving readout agrees with the
velocity in the slot frame.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.SlotFrame

open scoped OAI.Analysis.VectorCalculus.FastVector

/-- Static readout (without boosting) between two mesh times. -/
@[expose] public def static (r : SlotFrame) (W : ℕ) (e : Epoch) (v : ℝ → R3 → R3)
    (i a : ℕ) (t : ℝ) :=
  (r.place W i a).pull (e.rescale v (r.sliceTime i t))

@[expose] public def moving (r : SlotFrame) (W : ℕ) (e : Epoch) (v : ℝ → R3 → R3) (i a : ℕ) :=
  glide (r.knots i a).duration (r.static W e v i a) (r.place W i a).boost

public theorem beginning (r : SlotFrame) (W) (e : Epoch) (v) (i a : ℕ) :
    r.u W e v i a = r.moving W e v i a 0 := by
  funext x
  simp [moving, glide, static, u, Frame.vel_boost]

end StableCascade.SlotFrame

end

end OAI.MathematicalPhysics.NavierStokes
