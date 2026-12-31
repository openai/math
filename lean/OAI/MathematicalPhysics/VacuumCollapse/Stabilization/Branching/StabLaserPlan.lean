module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeTaped
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Fixed wedge geometry for the laser

Once the base, ray layout, and album parameters (such as the page
box size) are specified, we choose a wedge for the duration of the
laser campaign. See Hh and Hl.

This file: data, geometric consequences.
See also `Laser.Venue` for application to the album columns.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching

open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

namespace Wedge.Mold
open SmoothBranching.Wedge SmoothBranching.Wedge.Mold

variable (M : Mold)

/-- Cone with margins, e.g., to contain page supports. -/
def cone (r : Frame.Rates) : Set (V 3) :=
  {y | 0 < r.rho (sp y) ∧
    (M.lo + 5) * r.rho (sp y) ≤ y 0 ∧ y 0 ≤ (M.hi - 5) * r.rho (sp y)}

/-- A field vanishes outside the cone (testing in the central cube). -/
def Hushed (c : View) (f : Ground (EAlg.Ten ℝ)) : Prop :=
  ∀ x : V 4, ‖sp x‖ ≤ 0.6 → c.coord x ∉ M.cone c.r → f.uncurry x = 0

lemma clears {r : Frame.Rates} {p : Page} (hp : tsupport p ⊆ M.cone r) :
    Clears r M.lo p :=
  fun _ hy => (hp hy).2.1

lemma scale_mem_cone {r : Frame.Rates} (hr : r.Weights) {d : ℝ} (hd : 0 < d) (y) :
    r.scale d * y ∈ M.cone r ↔ y ∈ M.cone r := by
  dsimp only [cone, Set.mem_ofPred_eq]
  rw [show r.rho (sp (r.scale d * y)) = _ from hr.rho_scale hd (sp y),
    Pi.mul_apply, Frame.Rates.scale_zero, mul_left_comm (M.lo + _) d,
    mul_left_comm (M.hi - _) d, mul_pos_iff_of_pos_left hd,
    mul_le_mul_iff_right₀ hd, mul_le_mul_iff_right₀ hd]

lemma dil_mem_cone {r : Frame.Rates} (hr : r.Weights) (t y) :
    r.dil t * y ∈ M.cone r ↔ y ∈ M.cone r := by
  rw [← hr.scale_exp]
  exact M.scale_mem_cone hr (Real.exp_pos _) y

lemma Hushed.above {M : Mold} {c : View} {f : Ground (EAlg.Ten ℝ)}
    (h : M.Hushed c f) {x : V 4} (hx : ‖sp x‖ ≤ 0.6)
    (hd : 0 ≤ M.δ) (hr : c.ρ x ≤ 1)
    (he : c.ρ x * (M.hi - 2 - c.ρ x ^ M.δ) ≤ c.v x) :
    f.uncurry x = 0 := by
  refine h x hx (fun hm => ?_)
  have hp : 0 < c.ρ x := hm.1
  have hh : c.v x ≤ (M.hi - 5) * c.ρ x := hm.2.2
  rw [mul_comm] at hh
  linarith only [(mul_le_mul_iff_right₀ hp).mp (he.trans hh), Real.rpow_le_one hp.le hr hd]

end Wedge.Mold

namespace Stab.Laser
open SmoothBranching.Stab SmoothBranching.Stab.Laser

open Port.Control Branching.Wedge SmoothBranching.Wedge Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Album.Base

class Plan where
  mold : Cal.Env → Mold

namespace Plan

open Port.Control.Base (show0)
variable [Keys] [Album.Base] [Base] [Layout]

structure Fits (e : Cal.Env) (M : Mold) : Prop where
  built : M.Built (show0 e).ref
  hi : Layout.cost e < M.hi
  lo : M.lo < -Layout.cost e
  rad : M.rad < Layout.ε e
  R : M.R < Layout.ε e
  cut : M.rad < (show0 e).cut / 2
  tight : M.Tight (show0 e).ref (Layout.ε e)
  cap (x) : M.f x ≤ 2 → SmoothBranching.rad (sp x) < 0.122
  venue_pos : 0 < venue e
  box : Page.box (venue e + 4) ⊆ M.cone (show0 e).rates
  tape : tsupport (show0 e).tape ⊆ Page.box (venue e)

abbrev Good [Plan] (e : Cal.Env) := Fits e (mold e)

class API [Plan] [Requested] : Prop where
  good {e} : Requested.valid e → Good e

export API (good)

variable {e : Cal.Env} {M : Mold}

lemma Fits.box_venue (h : Fits e M) : Page.box (venue e) ⊆ M.cone (show0 e).rates :=
  (Page.box_mono h.venue_pos (le_add_of_nonneg_right (by norm_num))).trans h.box

lemma Fits.tape_cone (h : Fits e M) : tsupport (show0 e).tape ⊆ M.cone (show0 e).rates :=
  h.tape.trans h.box_venue

lemma Fits.clears (h : Fits e M) : Clears (show0 e).rates M.lo (show0 e).tape :=
  M.clears h.tape_cone

end Plan

end Stab.Laser

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
