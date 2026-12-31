module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# The ray and its scaling

Basis for both curvature profile and beam decay.
Here `g` is the *periodic*, i.e., conformal metric.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo

set_option autoImplicit false

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.Ray

@[expose] public section

structure Optic where
  g : GField
  m : Mark
  L : ℝ
  dom : MarkDomain g L
  mark : IsMark g L m
  slow : m.v.κ < 1

namespace Optic
open StableAttractors
open scoped StableAttractors.Price

variable (o : Optic)

abbrev κ := o.m.v.κ
abbrev b := o.m.v.b
abbrev z := o.m.z
abbrev x := o.m.x
abbrev ray := o.m.ray

/-- Periodic part of the derivative of the affine parameter. -/
def pulse (t : ℝ) := clock (o.g (o.x t)) 0 (o.z t).2

/-- Physical metric. -/
def P : GField := fun x => exp (2 * (-x 0)) • o.g x

/-- Scaling law for remaining affine length. -/
structure Scale (d : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < d t
  continuous : Continuous d
  shift : ∀ t, d (t + o.L) = exp (-(2 - o.κ) * o.L) * d t

theorem κ_pos : 0 < o.κ := by
  obtain ⟨p, l, h⟩ := o.mark.ordered
  unfold κ
  price

theorem sol : Sol o.g 0 o.ray univ :=
  (o.mark.orbit o.dom).sol

theorem sol_P : Sol o.P 0 o.ray univ := by
  unfold P
  rw [sol_conf, mul_zero]
  · exact o.sol
  · exact fun _ _ => ⟨by unfold CAt; fun_prop, exp_pos _⟩

theorem flow_P : flow o.P 0 = flow o.g 0 :=
  flow_conf_null (fun _ => exp_pos _) _

theorem good (t : ℝ) : TemporalAt 3 o.g (o.x t) :=
  o.dom.good _ (o.mark.mem t)

theorem good_z (t : ℝ) : Ray.Good o.g 0 t (o.z t) :=
  good_null.mpr ⟨(o.good t).of_le (by decide), o.mark.ne t⟩

theorem smooth_z : ContDiff ℝ 1 o.z :=
  o.mark.smooth_z (k := 0) (fun t => (o.good t).of_le (by decide))

theorem smooth_x : ContDiff ℝ 1 o.x :=
  contDiff_iff_contDiffAt.mpr fun t =>
    ((event_reg t (o.z t)).of_le (by decide)).comp
      (f := fun u => (u, o.z u)) t (contDiffAt_id.prodMk o.smooth_z.contDiffAt)

theorem continuous_metric : Continuous (o.g ∘ o.x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (o.good t).smooth.continuousAt.comp o.smooth_x.continuous.continuousAt

theorem pulse_pos (t : ℝ) : 0 < o.pulse t :=
  (o.good_z t).tick_pos

theorem continuous_pulse : Continuous o.pulse :=
  continuous_iff_continuousAt.mpr fun t =>
    (o.good_z t).reg_tick.continuousAt.comp (f := fun u => (u, o.z u))
      (continuousAt_id.prodMk o.smooth_z.continuous.continuousAt)

theorem shift (t : ℝ) (n : ℕ) :
    o.x (t + n * o.L) = o.x t + X.cons (n * o.L) 0 := by
  unfold x Mark.x event
  rw [← X.cons_add, add_zero, o.mark.periodic_z.nat_mul n t]

theorem periodic_metric : Function.Periodic (o.g ∘ o.x) o.L := by
  intro t
  have eq := o.shift t 1
  rw [Nat.cast_one, one_mul] at eq
  rw [Function.comp_apply, eq, o.dom.periodic (o.x t)]
  rfl

theorem periodic_pulse : Function.Periodic o.pulse o.L := by
  intro t
  unfold pulse z
  rw [o.mark.periodic_z t]
  exact congrArg (fun a => clock a 0 (o.z t).2) (o.periodic_metric t)

theorem ray_clock (t : ℝ) :
    clock (o.g (o.x t)) 0 (o.ray t).2 = exp (o.κ * t) * o.pulse t := by
  change clock _ _ (exp (-o.κ * t) • (o.z t).2) = _
  rw [clock_dil_null _ (exp_pos _).le, neg_mul, exp_neg, inv_inv]
  rfl

theorem P_x (t : ℝ) :
    o.P (o.x t) = exp (-2 * t) • o.g (o.x t) := by
  have : o.x t 0 = t := X.cons_zero t (o.z t).1
  rw [P, this, mul_neg, neg_mul]

theorem P_clock (t : ℝ) :
    clock (o.P (o.x t)) 0 (o.ray t).2 = exp (-(2 - o.κ) * t) * o.pulse t := by
  rw [o.P_x, clock_conf _ _ (exp_pos _), mul_zero, o.ray_clock]
  price +logs

end Optic

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
