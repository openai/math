module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameDefinition

/-! # Epochs

Data for the localization criterion (Paper IV §3). We use a discrete, completed-step
version; the certificate argument will handle continuation through any one epoch,
including operations and extension between them.
-/

open scoped OAI.Analysis.NormEstimates

open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

/-- Physical starting time, static frame (length scale, axes and center) of one epoch. -/
@[ext] structure Epoch where
  t : ℝ
  f : Frame
  static : f.u = 0

namespace Epoch

def initial : Epoch := ⟨0, .refl, rfl⟩

def timeLab (e : Epoch) (t : ℝ) : ℝ := e.t + t * e.f.l ^ 2

/-- The velocity in local units. -/
def rescale (e : Epoch) (v : ℝ → R3 → R3) (t : ℝ) : R3 → R3 := e.f.pull (v (e.timeLab t))

open Set

@[simp] lemma timeLab_zero (e : Epoch) : e.timeLab 0 = e.t := by simp [timeLab]

lemma timeLab_mono (e : Epoch) : Monotone e.timeLab :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sq_nonneg _))

lemma t_le (e : Epoch) {T : ℝ} (hT : 0 ≤ T) : e.t ≤ e.timeLab T :=
  le_add_of_nonneg_right (mul_nonneg hT (sq_nonneg _))

lemma timeLab_mem (e : Epoch) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    e.timeLab t ∈ Icc e.t (e.timeLab T) :=
  ⟨e.t_le ht.1, e.timeLab_mono ht.2⟩

end Epoch

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
