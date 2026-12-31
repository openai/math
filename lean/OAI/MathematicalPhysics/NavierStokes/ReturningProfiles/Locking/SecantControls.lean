module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResponseSwitch
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Jets

/-!
# Lock tests on controls

A control consumed by a raw slot in the mesh is not determined by the
port inputs. In a comparison we can think of effective controls as
incidents of two kinds: velocity (ventilation on a positive slice)
and vorticity (marker edit at a reset operation). We compare effective
controls: data presented to the player before filtering need not be
small, smooth or even admissible. Moreover we do not need bounds on
data it doesn't use, such as edits on non-marker balls.

Both the high regularity test (`CtrlHigh`) and the normalized
discrepancy test (`CtrlStep`) are nodewise.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar Set
open scoped Analysis.VectorCalculus.FastVector

variable [Params] [Scale] [Calendar] [Almanac] [Markers]

/-- Live marker here. -/
def Live (i a j : ℕ) (b : Mark) : Prop :=
  a = 0 ∧ (j = dona i ∧ b ∈ Markers.donors i ∨ j = assign i ∧ b = assist i)

/-- High regularity at a single knot. -/
structure CtrlHigh (i a j : ℕ) (c : Ctrl) : Prop where
  gust : Positive i j →
    JetBoundOn (m + 2) 1 1 (vent i a j c) univ (high 956.2 i)⁻¹
  core : Positive i j → Mature i a j → ∀ x, 0.75 ≤ Almanac.D i (time i a j) x →
    ‖curl (vent i a j c) x‖ ≤ chilly 0.0028 i
  edits : ∀ b, Live i a j b →
    JetBoundOn (m + 2) 1 1 (edit i c b) univ (Real.exp (-(xFund i ^ (0.992 : ℝ))))

theorem CtrlHigh.zero (i a j : ℕ) : CtrlHigh i a j 0 where
  gust _ := by
    rw [vent_zero]
    exact fun _ _ => JetBoundAt.zero.weaken (inv_pos.mpr (scalePower_pos ..)).le
  core _ _ _ _ := by
    rw [vent_zero, curl_op.zero, Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le
  edits _ _ := by
    rw [edit_zero]
    exact fun _ _ => JetBoundAt.zero.weaken (Real.exp_pos _).le

/-- Discrepancy test at a single knot. -/
structure CtrlStep (i a j : ℕ) (σ : ℝ) (c₁ c₂ : Ctrl) : Prop where
  gust : Positive i j →
    JetBoundOn (m + 1) 1 1 (vent i a j c₁ - vent i a j c₂) univ (σ * (high 956.1 i)⁻¹)
  core : Positive i j → Mature i a j → ∀ x, 0.75 ≤ Almanac.D i (time i a j) x →
    ‖curl (vent i a j c₁ - vent i a j c₂) x‖ ≤ σ * chilly 0.0026 i
  edits : ∀ b, Live i a j b →
    JetBoundOn (m + 1) 1 1 (edit i c₁ b - edit i c₂ b) univ
      (σ * Real.exp (-(xFund i ^ (0.991 : ℝ))))

/-- Affine effective control in a secant test. -/
structure CtrlAffine (i a j : ℕ) (t : ℝ) (c : Fork → Ctrl) : Prop where
  gust : Positive i j → bend t (fun b => vent i a j (c b)) = 0
  edits : ∀ b, Live i a j b → bend t (fun l => edit i (c l) b) = 0

namespace Sec

/-- Knotwise secant test on effective controls. -/
structure Cabling (P : Sec) (i a j : ℕ) (c : Fork → Ctrl) : Prop where
  gust : Positive i j →
    P.Jets (m + 2) (m + 1) m (high 956 i)⁻¹ (high 955 i)⁻¹
      (fun l => vent i a j (c l)) univ
  core : Positive i j → Mature i a j → ∀ x, 0.75 ≤ Almanac.D i (time i a j) x →
    P.Bill (chilly 0.0025 i) (fun l => curl (vent i a j (c l)) x)
  edits : ∀ b, Live i a j b →
    P.Jets (m + 2) (m + 1) m
      (Real.exp (-(xFund i ^ (0.99 : ℝ)))) (Real.exp (-(xFund i ^ (0.985 : ℝ))))
      (fun l => edit i (c l) b) univ

variable {P Q : Sec} {i a j : ℕ}

theorem Cabling.upsize {c} (h : P.Cabling i a j c) (r : P.Relax 1 Q 1) :
    Q.Cabling i a j c where
  gust hj := (h.gust hj).relax le_rfl (r.factor (inv_pos.mpr (scalePower_pos ..)).le)
  core hj m x d := (h.core hj m x d).relax (r.factor (Real.exp_pos _).le)
  edits b hl := (h.edits b hl).relax le_rfl (r.factor (Real.exp_pos _).le)

end Sec

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
