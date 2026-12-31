module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular

/-!
# Launch probes

Two viewpoints on a probe with brightness `pedestal ^ 2 * b`:

* For actual deformations use strictly positive stencil `b`. Then
  take a regular square root (`flash`).
* For calculating the response we may work with signed stencils.
  `FlashAPI` (verified in Spark) gives the tangent in cylinder
  variables corresponding to an EF wave response.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render Render.Gas
open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Steer (Stencil pedestal)

def flash (b : Launch) : Launch := pedestal * fun x p => √(b x p)

structure Bright (b : Launch) : Prop where
  stencil : Stencil b
  pos : ∀ x p, 0 < b x p

section
variable {b : Launch}

lemma flash_sq (hb : Bright b) : flash b ^ 2 = pedestal ^ 2 * b := by
  funext x p
  simp only [flash, Pi.pow_apply, Pi.mul_apply, mul_pow, Real.sq_sqrt (hb.pos x p).le]

lemma flash_css (h : Stencil b) : IsCSS (flash b) := by
  intro a ha
  change dilate a pedestal * (fun x p => √(dilate a b x p)) = _
  rw [Steer.css_pedestal _ ha, h.css _ ha]
  rfl

lemma flash_zero : flash b 0 = 0 := by
  rw [flash, Pi.mul_apply, Steer.phase_pedestal.at_zero, zero_mul]

lemma flash_profile (h : Stencil b) (x) : Profile 1 (flash b x) := by
  intro p
  simp only [flash, Pi.mul_apply, Steer.phase_pedestal.profile x p, pow_one, mul_assoc]
  by_cases he : chi (rad p) = 0
  · simp [he]
  rw [h.profile x p he]

end

theorem phase_flash {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {b : P → Launch} {a : P}
    (hs : ∀ᶠ z in 𝓝 a, Stencil (b z))
    (hd : ∀ x p, x ≠ 0 → ContDiffAt ℝ k (fun z => b z.1 z.2.1 z.2.2) (a, x, p))
    (hp : ∀ x p, 0 < b a x p) :
    Sphere.PhaseAt 1 k (fun z => flash (b z)) a where
  prop := hs.mono fun _ h => ⟨flash_zero, flash_css h, flash_profile h⟩
  smooth {x p} hx :=
    (Sphere.cdComp contDiffAt_snd ((Steer.phase_pedestal.contDiffAt hx).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))).mul
      ((hd x p hx).sqrt (hp x p).ne')

open Spec Bichar

class FlashAPI : Prop where
  probe {k : ℕ} {S : Box} {b : Launch} {T : Fin 2 → Met} {M : Fin 2 → Motion}
    (hk : 8 ≤ k) (hs : S.High 20) (hg : Damping.Gentle 20 S.g)
    (hb : Stencil b) (ht : T 0 = Steer.beam S.g b)
    (hm : WaveSolution k 0 (background S) T M) :
    ∃ e, (seedC (gasMode 2) k).mem e ∧ IsCSS e ∧
      stressLin S.seed e = stressField S.g (pedestal ^ 2 * b) ∧
      ∀ x, x ≠ 0 → met e.1 x = (M 0).g x

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap
