module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastFleet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootRun

/-!
# Reversal fields

Named data for the evolving fields on the long cylinder
(ADS ysetup). Just as for `Vessel`, parameterized by `Control`.
Also defines the front residual pair and high-pass cutoffs.

These definitions don't assume bootstrap or validity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM Ultra

section
variable [Dial] [Fleet]

/-- Normalized field v and force. -/
class Cargo where
  rawVAt [Voyage] [UIdx] (w : Control) : RawField
  rawFAt [Voyage] [UIdx] (w : Control) : RawField

export Cargo (rawVAt rawFAt)

/-- Untied field u and the pair x = (ψ, ℓ). -/
class Tow where
  rawUAt [Voyage] [UIdx] (w : Control) : RawField
  pairXAt [Voyage] [UIdx] (w : Control) : RunField

export Tow (rawUAt pairXAt)

/-- The front approximation ψ_A. -/
class Aurora where
  frontAAt [Voyage] [UIdx] (w : Control) : WaveField

export Aurora (frontAAt)

variable [Cargo] [Tow] [Aurora] [Voyage] [UIdx]

/-- Residual pair x − (ψ_A, 0). -/
def pairYAt (w : Control) : RunField := pairXAt w - wavePart† (frontAAt w)

variable [Aim]

def rawV : RawField := rawVAt control
def rawF : RawField := rawFAt control
def rawU : RawField := rawUAt control
def pairX : RunField := pairXAt control
def frontA : WaveField := frontAAt control
def pairY : RunField := pairYAt control

omit [Cargo] in
theorem pairY_def : pairY = pairX - wavePart† frontA := rfl

end

/-! ### Cutoffs -/

section
variable [Period] {I : Type}

/-- High pass in full frequency. -/
def hicut (r : ℝ) : COp I I :=
  MatOp.diag fun k => (Real.smoothTransition (lam k.1 / r - 1) : ℂ)

theorem hicut_apply (r : ℝ) (x : CField I) (k) :
    hicut r x k = (Real.smoothTransition (lam k.1 / r - 1) : ℂ) * x k := by
  rw [hicut, MatOp.diag, LinearMap.comp_apply, MatOp.run_pack,
    adj_diagOp, adj_diagOp, star_star]
  rfl

theorem mbd_hicut (w : Wt (CIdx × I)) (r : ℝ) : MBd w w (hicut r) 1 where
  nonneg := zero_le_one
  ap hx := by
    rw [one_mul]
    refine hx.of_le fun k => ?_
    rw [hicut_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

end

variable [Request] [Design] [Moment]

def medium : ℝ := N ^ zed

def hard : ℝ := m⁻¹ * N ^ (-0.2 : ℝ)

theorem medium_pos : 0 < medium := Real.rpow_pos_of_pos N_pos _

theorem hard_pos : 0 < hard :=
  mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
