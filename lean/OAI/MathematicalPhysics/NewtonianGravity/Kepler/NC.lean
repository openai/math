module

public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Compactification
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NCBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# NC for elementary Kepler formulas

Closure rules for local analytic NC computation, as used for the
short flights, local maps, scaling formulas etc. of Papers I–III.
Here we give them for the basic formulas (including oscillator
coordinates); `RegNC` addresses computation of the flow itself.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

open NC

variable {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

section basic

variable {k e : E → ℝ} {q p : E → V d} {u : E → V d × V d}

theorem ncAt_energy (hk : NCAt k x) (hq : NCAt q x)
    (hp : NCAt p x) (h : q x ≠ 0) :
    NCAt (fun x => energy (k x) (q x) (p x)) x := by
  unfold energy
  nc [norm_ne_zero_iff.mpr h]

theorem ncAt_force (hk : NCAt k x) (hq : NCAt q x) (h : q x ≠ 0) :
    NCAt (fun x => force (k x) (q x)) x := by
  unfold force
  nc [pow_ne_zero 3 (norm_ne_zero_iff.mpr h)]

theorem ncAt_vec (hk : NCAt k x) (hu : NCAt u x) (h : (u x).1 ≠ 0) :
    NCAt (fun x => vec (k x) (u x)) x := by
  unfold vec
  nc [ncAt_force hk hu.fst h]

theorem ncAt_ecc (hk : NCAt k x) (hq : NCAt q x) (hp : NCAt p x)
    (h₁ : k x ≠ 0) (h₂ : q x ≠ 0) :
    NCAt (fun x => ecc (k x) (q x) (p x)) x := by
  unfold ecc
  nc [norm_ne_zero_iff.mpr h₂]

theorem ncAt_axis (hk : NCAt k x) (hq : NCAt q x)
    (hp : NCAt p x) (h₁ : k x ≠ 0) (h₂ : q x ≠ 0) (h₃ : ecc (k x) (q x) (p x) ≠ 0) :
    NCAt (fun x => axis (k x) (q x) (p x)) x := by
  unfold axis
  nc [ncAt_ecc hk hq hp h₁ h₂, norm_ne_zero_iff.mpr h₃]

theorem ncAt_action (hk : NCAt k x) (he : NCAt e x) (h : e x < 0) :
    NCAt (fun x => action (k x) (e x)) x := by
  unfold action
  nc <;> est [h]

theorem ncAt_freq (hk : NCAt k x) (he : NCAt e x) (h₁ : k x ≠ 0)
    (h₂ : e x < 0) :
    NCAt (fun x => freq (k x) (e x)) x := by
  unfold freq
  nc
  est [h₂]

theorem ncAt_period (hk : NCAt k x) (he : NCAt e x) (h₁ : k x ≠ 0)
    (h₂ : e x < 0) :
    NCAt (fun x => period (k x) (e x)) x := by
  unfold period
  nc [ncAt_freq hk he h₁ h₂]
  unfold freq
  est [h₁, h₂]

end basic

section compactification

variable {q' p' : E → V d} {f : E → Point d} {a k e : E → ℝ}

theorem ncAt_stereo (hq' : NCAt q' x) (hp' : NCAt p' x) :
    NCAt (fun x => stereo (q' x) (p' x)) x := by
  unfold stereo
  nc
  positivity

namespace Point

theorem ncAt_L (hf : NCAt f x) (h : 0 < (f x).L) :
    NCAt (fun x => L (f x)) x := by
  unfold L
  nc
  exact (Real.sqrt_pos.mp h).ne'

theorem ncAt_q (hf : NCAt f x) :
    NCAt (fun x => q (f x)) x := by
  unfold q
  nc

theorem ncAt_p (hf : NCAt f x) (h : 0 < (f x).radius) :
    NCAt (fun x => p (f x)) x := by
  unfold p
  nc [one_sub_ne_zero h]

theorem ncAt_radius (hf : NCAt f x) (h : 0 < (f x).L) :
    NCAt (fun x => radius (f x)) x := by
  unfold radius
  nc [ncAt_L hf h]

theorem ncAt_D (hf : NCAt f x) :
    NCAt (fun x => D (f x)) x := by
  unfold D
  nc

theorem ncAt_J (hf : NCAt f x) :
    NCAt (fun x => J (f x)) x := by
  unfold J
  nc

theorem ncAt_K (hf : NCAt f x) (hk : NCAt k x) (he : NCAt e x)
    (h : 0 < (f x).L) :
    NCAt (fun x => K (f x) (k x) (e x)) x := by
  unfold K
  nc [ncAt_L hf h, ncAt_radius hf h]

theorem ncAt_momentumFlip (hf : NCAt f x) :
    NCAt (fun x => momentumFlip (f x)) x := by
  unfold momentumFlip
  nc

theorem ncAt_dilate (ha : NCAt a x) (hf : NCAt f x) (h₁ : 0 < a x)
    (h₂ : (f x).Valid) :
    NCAt (fun x => dilate (a x) (f x)) x := by
  unfold dilate
  nc
  · positivity
  · exact mul_ne_zero h₁.ne' (h₂.dilate_factor_pos h₁).ne'
  · exact (h₂.dilate_factor_pos h₁).ne'

end Point

end compactification

variable {θ L : E → ℝ} {g l : E → V d}

theorem ncAt_oscDelta (hL : NCAt L x) (hl : NCAt l x) (h : ‖l x‖ < L x) :
    NCAt (fun x => oscDelta (L x) (l x)) x := by
  unfold oscDelta
  nc
  est [h]

theorem ncAt_osc (hθ : NCAt θ x) (hL : NCAt L x) (hg : NCAt g x)
    (hl : NCAt l x) (h : ‖l x‖ < L x) :
    NCAt (fun x => osc (θ x) (L x) (g x) (l x)) x := by
  unfold osc
  nc [ncAt_oscDelta hL hl h]
  est [h]

end OAI.MathematicalPhysics.NewtonianGravity.Kepler
