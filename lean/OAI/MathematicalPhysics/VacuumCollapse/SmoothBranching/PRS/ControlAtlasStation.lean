module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Basic regime for WKB

Compared with the leg number and prices set up by calibration (level 1), the
carrier `K` is still huge. The cutoff age is >> log K (in the ordinary sense).
This lets us trade exponential decay in age down to negligible errors. It is also
bounded above by a level-1 constant times log K. Pulse widths are small in
the ordinary sense, but both they and their reciprocals cost at most level-1,
making them essentially free in `K` estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Stab Ultra

/-- A hypersite with huge carrier. -/
structure Loc where
  site : Hy Site
  huge : Huge 1 site.K

namespace Loc

variable (l : Loc)

/-- Associated laser scale (already for `K` huge in the ordinary sense). -/
def scale : Laser.Scale where
  K := l.site.K
  huge := l.huge.of_level (Nat.zero_le _)

/-- Basic constraints: regularity and scales. -/
structure Fair : Prop where
  regular : Ev l.site.Regular
  ticks : Std 1 l.site.ticks
  height : Std 1 l.site.height
  w (i : Hy UnitID) : Ev (l.site.has i) →
    Ev (0 < l.site.w i) ∧ l.site.w i ≺ 1 ∧ l.site.w i ≐[Budget.level 1] 1
  width (i : Hy UnitID) : Ev (l.site.has i) →
    Ev (0 < l.site.width i) ∧ l.site.width i ≺ l.site.w i ^ 2 ∧ l.site.width i ≐[Budget.level 1] 1
  amplitude (i : Hy UnitID) : Ev (l.site.has i) → l.site.amplitude i ≲[Budget.level 1] 1
  age (i : Hy UnitID) : Ev (l.site.has i) →
    Real.log l.site.K ≺ l.site.H i ∧ l.site.H i ≲[Budget.level 1] Real.log l.site.K
  tent : Ev (∀ i j, l.site.has i → l.site.has j → l.site.H i ≤ 1.1 * l.site.H j)

theorem level_le_slim : Budget.level 1 ≤ l.scale.slim := by
  have h : Huge 1 l.scale.L :=
    (l.huge.log.rpow (.const (1 / 2)) (.of_forall (half_pos one_pos))).exp
  exact (Budget.level_le_subpow 1 _).trans (h.subpow_anti (Nat.zero_le _))

theorem level_le_sub : Budget.level 1 ≤ l.scale.sub := l.level_le_slim.trans l.scale.slim_le

theorem level_le_poly : Budget.level 1 ≤ l.scale.poly := l.level_le_sub.trans l.scale.sub_le

namespace Fair

variable {l}

theorem roster (h : l.Fair) : Std 1 l.site.roster :=
  h.ticks.map₂ h.height fun p N => (UnitID.roster (max (N false) (N true)) p).filter
    (fun i : UnitID => i.cycle < N i.sib)

theorem fund (h : l.Fair) (side : Bool) : Std 1 (l.site.fund side) :=
  h.roster.map fun r => r.filter (fun i : UnitID => side = i.origin)

variable (h : l.Fair) {i : Hy UnitID} (hi : Ev (l.site.has i))
include h hi

theorem H_huge : Huge 1 (l.site.H i) := by
  refine l.huge.log.mono ?_
  filter_upwards [(h.age i hi).1.lt] with _ he
  have nonneg : 0 ≤ l.site.H i :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  rw [abs_of_nonneg nonneg] at he
  exact (le_abs_self _).trans he.le

theorem H_slim : l.site.H i ≐[l.scale.slim] 1 :=
  ⟨((h.age i hi).2.mono l.level_le_slim).trans l.scale.log_slim.1,
    l.scale.log_slim.2.trans (l.scale.slim.of_bound (h.age i hi).1.bound)⟩

theorem H_negl {c : ℝ} (hc : 0 < c) : Real.exp (-(c * l.site.H i)) ≺[l.scale.poly] 1 := by
  refine l.scale.huge.strict_poly_iff.mpr fun d hd => ?_
  obtain ⟨r, hr⟩ := std_zero_iff.mp hd
  have e : Real.log l.site.K * r ≺ c * l.site.H i := by
    ugrow [(h.age i hi).1, hc]
  filter_upwards [hr, e.lt, l.scale.K_pos, (h.H_huge hi).pos] with _ hr he hp hq
  rw [abs_of_pos (mul_pos hc hq)] at he
  rw [hr, Real.rpow_def_of_pos hp, abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    abs_one, Real.exp_lt_one_iff, ← sub_eq_add_neg, sub_neg]
  exact (le_abs_self _).trans_lt he

end Fair
end Loc

/-! ## Nearby carrier frequencies -/

namespace RebaseKeys

variable {s t : Laser.Scale} (h : s.K - t.K ≺[s.poly] 1)
include h

theorem same : s.K ≐ t.K := by
  ugrow [s.huge.one_lt, h]

theorem budgets : s.poly = t.poly ∧ s.sub = t.sub :=
  (t.huge.scale_eq_of_same s.K_pos
    ⟨t.sub.of_bound (same h).1, t.sub.of_bound (same h).2⟩).2

omit h in
private theorem rpow_lip {p x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : |p| ≤ 1) :
    |x ^ p - y ^ p| ≤ |x - y| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← one_mul ‖x - y‖]
  refine (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (Real.hasDerivAt_rpow_const (.inl (lt_of_lt_of_le one_pos hz).ne')).hasDerivWithinAt)
    ?_ hy hx
  intro z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one hz) _)]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (le_trans zero_le_one hz) _) hp).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hz (sub_nonpos.mpr ((le_abs_self _).trans hp)))

theorem a_near : s.a - t.a ≺[s.poly] 1 := by
  refine fun he => h (he.trans (.of_abs_le ?_))
  filter_upwards [s.huge.one_lt, t.huge.one_lt] with _ hs ht
  exact rpow_lip hs.le ht.le (by norm_num)

theorem a_comparable : s.a ≐ t.a := by
  ugrow [s.a_poly, a_near h]

end RebaseKeys

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
