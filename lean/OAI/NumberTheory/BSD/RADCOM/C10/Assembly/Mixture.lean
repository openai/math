module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Call
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Profile
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Slope law of a painted interval

The whole horizontal slope law (at zero) is a mixture of the
joint laws, with probes permuted according to placement. This is
proved through the call formula and pin additivity in blends.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

open Ends Filter Topology

variable {C D R Λ : Type} [Fintype C] [Fintype D] [Fintype R] [Nonempty R] [Fintype Λ]
  {a : D ↪ C} {y : Φ.Link} {p : Λ → R × Bool ≃ D} {w : Λ → ℝ}
variable [s.Law] [s.CostLimit]

theorem jointSlope_mass (x : QCol (R × Bool)) :
    (g.jointSlope x).mass = (g.d.joint R).mass 0 :=
  ((g.hinge_joint R).slope_mass x).trans (g.mass_joint R)

theorem jointSlope_moment (x : QCol (R × Bool)) :
    (g.jointSlope x).moment = ((g.d.joint R).M 0).quad x :=
  (g.hinge_joint R).moment x

theorem jointSlope_lower (x : QCol (R × Bool)) : (g.jointSlope x).Lower 0 :=
  (g.hinge_joint R).lower x

theorem jointSlope_upper (x : QCol (R × Bool)) :
    (g.jointSlope x).Upper (s.a * ‖x‖ ^ 2) :=
  (g.hinge_joint R).upper x

omit [Fintype D] in
theorem quad_driver_zero (x : QCol D) :
    (g.d.driver p w 0).quad x =
      ∑ i, g.d.ratio R (w i) * (g.jointSlope (QMat.select (p i) * x)).moment := by
  simp only [Site.driver, HMat.zero_select, Assembly.sum_quad, HMat.smul_quad,
    HMat.pull_quad, g.jointSlope_moment]

theorem hinge_blend [s.EndpointLaw] {v : Λ → Ends (g.Tpl C y)}
    (hv : g.d.Blend a p w v) :
    g.Hinge a y (mix v) (g.d.driver p w 0) :=
  ⟨hv.le g.laws, (hv.profile g.laws).near.self_of_nhds⟩

namespace Paint
variable {g} {e} (h : g.Paint a y p w e)
include h

omit [s.CostLimit] in
theorem nonneg (i) : 0 ≤ w i := by
  obtain ⟨_, hv, rfl⟩ := h; exact hv.nonneg g.laws i

omit [s.CostLimit] in
theorem ratio_nonneg (i) : 0 ≤ g.d.ratio R (w i) := by
  obtain ⟨_, hv, rfl⟩ := h; exact (hv.lane i).ratio_nonneg g.laws

omit [s.Law] [s.CostLimit] in
theorem shows_lo : g.Shows C y e.lo := by
  obtain ⟨_, _, rfl⟩ := h; exact g.shows ..

omit [s.Law] [s.CostLimit] in
theorem shows_hi : g.Shows C y e.hi := by
  obtain ⟨_, _, rfl⟩ := h; exact g.shows ..

variable [Nonempty C]

omit [s.Law] [s.CostLimit] in
theorem valid : e.Valid (g.host C y).full := by
  obtain ⟨_, hv, rfl⟩ := h
  exact g.valid_ends y (hv.le g.laws)

variable [Nonempty D]
local notation "σ" => g.slope a y e

omit [s.CostLimit] in
theorem mass : e.mass = ∑ i, w i := by
  obtain ⟨_, hv, rfl⟩ := h
  exact (g.mass_ends a y _).trans (hv.mass g.laws)

variable [s.EndpointLaw]

theorem lower (x) : (σ x).Lower 0 := by
  obtain ⟨_, hv, rfl⟩ := h; exact (g.hinge_blend hv).lower x

theorem upper (x) : (σ x).Upper (s.a * ‖x‖ ^ 2) := by
  obtain ⟨_, hv, rfl⟩ := h; exact (g.hinge_blend hv).upper x

theorem slope_mass (x) : (σ x).mass = ∑ i, w i := by
  rw [← h.mass]
  obtain ⟨_, hv, rfl⟩ := h; exact (g.hinge_blend hv).slope_mass x

theorem moment_eq (x) : (σ x).moment = (g.d.driver p w 0).quad x := by
  obtain ⟨_, hv, rfl⟩ := h; exact (g.hinge_blend hv).moment x

theorem q_lo_eq : (g.S.read a y).q e.lo = -g.d.driver p w 0 := by
  obtain ⟨_, hv, rfl⟩ := h; exact (g.hinge_blend hv).q_lo

theorem q_hi : (g.S.read a y).q e.hi = 0 := by
  obtain ⟨_, hv, rfl⟩ := h; exact (g.hinge_blend hv).q_hi

private theorem moment_sub_call (x) (r) :
    (σ x).moment - (σ x).call r =
    ∑ i, g.d.ratio R (w i) *
      ((g.jointSlope (QMat.select (p i) * x)).moment -
        (g.jointSlope (QMat.select (p i) * x)).call r) := by
  rcases le_total r 0 with hr | hr
  · have aux {u : SLaw} (hu : u.Lower 0) :
        u.moment - u.call r = u.mass * r := by
      linear_combination -u.parity r - (hu.mono hr).put
    rw [aux (h.lower x), h.slope_mass, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux (g.jointSlope_lower _), ← mul_assoc, g.jointSlope_mass, g.laws.ratio_mul]
  rw [h.moment_eq]
  obtain ⟨v, hv, rfl⟩ := h
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    ((g.hinge_joint R).tendsto_call (QMat.select (p i) * x) hr).const_mul (g.d.ratio R (w i))
  simp only [g.jointSlope_moment]
  refine tendsto_nhds_unique_of_eventuallyEq ((g.hinge_blend hv).tendsto_call x hr) lim ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa only [HMat.zero_select] using! hv.fee_lo g.laws (Site.Blend.contact_zero g.laws a p) x ht hr

theorem slope_eq (x) :
    σ x = ∑ i, (g.jointSlope (QMat.select (p i) * x)).scale (g.d.ratio R (w i)) := by
  refine SLaw.call_ext fun r => ?_
  rw [SLaw.call_sum]
  simp_rw [SLaw.call_scale _ (h.ratio_nonneg _)]
  have hm := h.moment_sub_call x r
  simpa only [h.moment_eq, g.quad_driver_zero, mul_sub, Finset.sum_sub_distrib, sub_right_inj]
    using hm

end Paint

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
