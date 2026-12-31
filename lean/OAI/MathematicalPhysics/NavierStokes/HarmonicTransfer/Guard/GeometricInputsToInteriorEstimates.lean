module

public import OAI.Analysis.AsymptoticField.Trajectory.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.PairOfPolynomialPrograms
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase


open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.StandardScale AsymptoticField.Trajectory
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Guard

open AsymptoticField Set
open scoped FastCol

section
variable [Scale]

/-!
## The postmap for exterior exponential estimates

We want an exponential growth bound throughout certain intervals.
After zooming and averaging at the center of the bore, the trajectory
feels a regular polynomial command `u` in addition to the cap.
For expensive commands, push the trajectory (and variations) through
a postmap `g` cancelling the expensive part, preserving axial height
derivatives to sufficient accuracy not to spoil the cap's updraft.
This makes use only of *spatial* approximation of the postmap by the
twist. Cheap commands admit the identity postmap.
-/

section
variable [Params]

def glideDomain (I : Set 𝓡) (r : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  I ×ˢ {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ ‖Rc‖}

/-- Condition on the program on the specified interval, for paths outside
an excluded radius (all in slot units). -/
def Glide (u : Wind) (I : Set 𝓡) (r : ℝ) : Prop :=
  ∃ g v : Wind, Tether g v (glideDomain I r) (logCost 168) ∧
    ∀ t x, (t, x) ∈ glideDomain I r →
      VGap u v (logCost 168) t x ∧
      ‖g t x‖ ≤ logCost 168 ∧
      ∀ h, ‖dirDerivWithin univ h (g t) x 2 - h 2‖ ≤ (logCost 170)⁻¹ * ‖h‖

end

open MovingLoop

/-! ## Initial position for acceleration (towards Paper II §A18.5)

A position below the cone, in a small ball. These positions, carried
from the workspace, are to be protected throughout acceleration.
-/

section
variable [Score] [Session] [p : Params]

/-- Increasing k strengthens the cone condition (working around 101). -/
def Cone (x : AsymptoticVector3) (k : ℕ) : Prop :=
  ‖x‖ ≤ scalePowerNorm (p.S 230) ∧
    (x 2 ≤ 0 ∨ (x 2) ^ 2 ≤ (Session.high ^ 2 + area x / Session.cone) / k)

end

/-- The axial cone dichotomy is robust under perturbations: even of the
squared height and of the cone threshold, provided its denominator is
allowed to shrink. -/
private theorem perturb {a b s t : 𝓡} {j k : ℕ} (jp : 0 < j) (jk : j < k)
    (ht : 0 ≤ t) (nt : 1 ≤ ‖t‖)
    (e₁ : ‖b - a‖ < 1) (e₂ : ‖b ^ 2 - a ^ 2‖ < 1) (e₃ : ‖s - t‖ < 1)
    (h : a ≤ 0 ∨ a ^ 2 ≤ s / k) :
    b ≤ 0 ∨ b ^ 2 ≤ t / j := by
  refine or_iff_not_imp_left.mpr fun hb => ?_
  by_contra! fail
  have kp := jp.trans jk
  have jp' : 0 < (j : 𝓡) := by exact_mod_cast jp
  have kp' : 0 < (k : 𝓡) := by exact_mod_cast kp
  have nj : ‖(j : 𝓡)‖ = 1 := norm_natCast_col jp.ne'
  have nk : ‖(k : 𝓡)‖ = 1 := norm_natCast_col kp.ne'
  have bf := (div_lt_iff₀ jp').mp fail
  have bn := AsymptoticField.norm_mono ht bf.le
  rcases h with h | h
  · have q : b ≤ b - a := le_sub_iff_add_le.mpr (add_le_of_nonpos_right h)
    trop [bn, nj, nt, e₁, AsymptoticField.norm_mono (not_le.mp hb).le q]
  have af := (le_div_iff₀ kp').mp h
  have jkp : 0 < (k : 𝓡) - j := sub_pos.mpr (by exact_mod_cast jk)
  have d : b ^ 2 * (k - j : 𝓡) ≤ s - t + (b ^ 2 - a ^ 2) * k := by
    rw [mul_sub, sub_mul]
    calc
      _ ≤ b ^ 2 * k - t := sub_le_sub_left bf.le _
      _ = a ^ 2 * k - t + (b ^ 2 * k - a ^ 2 * k) := by abel
      _ ≤ _ := add_le_add (sub_le_sub af le_rfl) le_rfl
  have njk : ‖(k : 𝓡) - j‖ = 1 := by
    rw [← Nat.cast_sub jk.le, norm_natCast_col (Nat.sub_pos_of_lt jk).ne']
  trop [AsymptoticField.norm_mono (mul_nonneg (sq_nonneg _) jkp.le) d, njk, nj, nk, bn, nt, e₂, e₃]

/-- Allow slight shrinkage of k under small perturbations. -/
theorem Cone.shift [Score] [Session] [p : Params] [FarApart] {x y : AsymptoticVector3} {j k : ℕ}
    (hx : Cone x k) (d : ‖y - x‖ ≤ Real.exp (-0.001 * Ex.g))
    (jp : 0 < j) (jk : j < k) : Cone y j := by
  have yb : ‖y‖ ≤ scalePowerNorm (p.S 230) := by
    conv_lhs => rw [← sub_add_cancel y x]
    trop [hx.1, d]
  refine ⟨yb, ?_⟩
  have ds (i) : ‖y i - x i‖ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
  have sq (i) : ‖y i ^ 2 - x i ^ 2‖ < 1 := by
    rw [sq_sub_sq]
    trop [hx.1, d, ds i, yb, norm_le_pi_norm x i, norm_le_pi_norm y i]
  have ar : ‖area x - area y‖ < 1 := by
    rw [norm_sub_rev]
    unfold area
    rw [← sub_div, add_sub_add_comm]
    trop [sq 0, sq 1]
  have pos := Session.cone_ok.1
  have hh : Session.high ^ 2 ≤ Session.high ^ 2 + area y / Session.cone :=
    le_add_of_nonneg_right (by unfold area; positivity)
  refine perturb jp jk ((sq_nonneg _).trans hh) ?_ (by trop [d, ds 2]) (sq 2) ?_ hx.2
  · trop [Arch.norm_le Session.high_ok.2.2, AsymptoticField.norm_mono (sq_nonneg _) hh]
  · rw [add_sub_add_left_eq_sub, ← sub_div]
    trop [ar, Arch.norm_le Session.cone_ok.2.2]

end

/-! ## Setting the goal cone -/

class TargetCone [Scale] [MovingLoop.Score] [MovingLoop.Session] [Params] [Aim] : Prop where
  eq : Aim.cone = fun x => Cone x 101

theorem aimStep : WStep (MovingLoop.Session) (Aim : TargetCone) := by
  filter_upwards
  intro _ _ _ _
  let inst : Aim := ⟨fun x => Cone x 101⟩
  exact ⟨inst, ⟨rfl⟩⟩

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
