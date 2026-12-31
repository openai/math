module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Cartoon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.TransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Sharp and polarized transport in the clean station

Apply the damping/flag result for the Einstein reduction to a clean ray
through the chamber (`strip`). Here σ is exactly at slope −2, so with
half-order transport we can simply extract the exponential at rate 1.
As well as the bound on the whole fiber transport we have the decay on
the auxiliary diagonal pieces and an exact rotation formula (we use
screens themselves transported for the *body*, keeping just a scalar).

See Ci, Ha3, Ve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open EAlg.Reduced (lift proj0 proj1 proj2 flux)

/-- Exponentially compensated half-order transport. Uses clipped coefficient. -/
def spark (c : Coeff) (s : ℝ) (q : Phase) (t : ℝ) : Matrix SymIx SymIx ℝ :=
  Real.exp (-(t - s)) • WJ.LC.transportHalf (clip c) s q t

/-- Sharp conclusions with bound `D`. -/
structure Turnout (D : ℝ) (c : Coeff) (u : Fld) (s : ℝ) (q : Phase) (t : ℝ) : Prop where
  one_le : 1 ≤ D
  sharp :
    let q' := ray (metric c) s q t
    Reduced.Sharp D (t - s) (u (tx s q.1)) (cov (metric c) s q)
      (u (tx t q'.1)) (cov (metric c) t q') (spark c s q t)
  screen_eq {e} : Spin.Pos (costume u (tx s q.1)) q.2 e →
    let f := Spin.moved (costume u) s q t e
    let us := u (tx s q.1)
    let ut := u (tx t (ray (metric c) s q t).1)
    let P := proj1 us (cov (metric c) s q)
    screen f * lift ut * spark c s q t * P =
      (flux us / flux ut) • (screen e * lift us * P)

local notation "limb" => Budget.level YY

/-- Frequency-ratio condition. -/
def Ratio (g : Hy Met) (s : Hy ℝ) (q : Hy Phase) (t : Hy ℝ) : Prop :=
  ∀ u v : Hy ℝ, Ev (u ∈ Set.uIcc s t) → Ev (v ∈ Set.uIcc s t) →
    ‖(ray g s q v).2‖ ≲[limb] ‖(ray g s q u).2‖ * Real.exp |v - u|

def Angle (c : Hy Coeff) (u : Hy Fld) (s : Hy ℝ) (q : Hy Phase) (t : Hy ℝ) : Prop :=
  ∃ D : Hy ℝ, Std YY D ∧ Ev (Turnout D c u s q t)

namespace Angle
open scoped Ultra.Grow

variable {c : Hy Coeff} {u : Hy Fld} {s t : Hy ℝ} {q : Hy Phase}
variable (h : Angle c u s q t)
include h

lemma scalar :
    flux (u (tx s q.1)) / flux (u (tx t (ray (metric c) s q t).1)) ≐[limb] 1 := by
  obtain ⟨D, hD, h⟩ := h
  have l := h.mono fun h => h.sharp.flux_le
  have r := h.mono fun h => h.sharp.flux_ge
  have a := h.mono fun h => Reduced.flux_pos h.sharp.left.good
  have b := h.mono fun h => Reduced.flux_pos h.sharp.right.good
  ugrow [l, r, a, b, hD.level_bound]

variable (hst : Ev (s ≤ t))
include hst

lemma lim_spark : Lim ‖spark c s q t‖ := by
  obtain ⟨D, hD, h⟩ := h
  have le : Ev (‖spark c s q t‖ ≤ D) := by
    filter_upwards [h, hst] with _ h st
    exact h.sharp.bound (sub_nonneg.mpr st)
  unfold Lim
  ugrow [le, show Ev (0 ≤ ‖spark c s q t‖) from .of_forall (norm_nonneg _),
    hD.level_bound]

omit h hst in
private lemma decay {x : Hy (Mat 10 10)} {d D : Hy ℝ} (hD : Std YY D)
    (h : Ev (‖x‖ ≤ D * Real.exp (-39 * d))) :
    ‖x‖ ≲[limb] Real.exp (-39 * d) := by
  ugrow [hD.level_bound, h, show Ev (0 ≤ ‖x‖) from .of_forall (norm_nonneg _)]

lemma damp0 :
    ‖spark c s q t * proj0 (u (tx s q.1)) (cov (metric c) s q)‖ ≲[limb]
      Real.exp (-39 * (t - s)) := by
  obtain ⟨D, hD, h⟩ := h
  apply decay hD
  filter_upwards [h, hst] with _ h st
  exact h.sharp.damp0 (sub_nonneg.mpr st)

lemma damp2 :
    ‖proj2 (u (tx t (ray (metric c) s q t).1))
        (cov (metric c) t (ray (metric c) s q t)) * spark c s q t‖ ≲[limb]
      Real.exp (-39 * (t - s)) := by
  obtain ⟨D, hD, h⟩ := h
  apply decay hD
  filter_upwards [h, hst] with _ h st
  exact h.sharp.damp2 (sub_nonneg.mpr st)

end Angle

open Stab
variable [Bench] [Stock] [Scope] [Cal.Device] [Cal.Program]

class AngleAPI : Prop where
  angle {τ : Hy Trial} {s t : Hy ℝ} {q : Hy Phase} :
    IsTiny τ.req → Ev (Through (metric (clean τ)) strip s q t) →
    Ratio (metric (clean τ)) s q t → Angle (clean τ) (blank τ) s q t

export AngleAPI (angle)

lemma Story.lim_spark [Gait] [Master] [Scale] [AngleAPI] {τ : Hy Trial}
    {s t : Hy ℝ} {q : Hy Phase} (h : Story τ)
    (ht : Ev (Through (metric (clean τ)) strip s q t))
    (hr : Ratio (metric (clean τ)) s q t) (hst : Ev (s ≤ t)) :
    Lim ‖spark (clean τ) s q t‖ :=
  (angle h.tiny ht hr).lim_spark hst

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
