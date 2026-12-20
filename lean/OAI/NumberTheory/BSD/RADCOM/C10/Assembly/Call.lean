module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Eval
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Slope formulas at zero

For hinge endpoints satisfying the horizontal degree and saturation
inputs at zero, compute the call functions from the template profile.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

section
-- One-sided pin limit under a maximal upper endpoint.

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L] [PseudoMetricSpace L] [DistRank L]
  {d : Deg L ℝ} {a b : L} (h : d.Segment a b)
include h

private theorem pin_le (t r : ℝ) :
    d.pinCost a t r ≤ -d.deg a - (d.seg a b).call r := by
  rw [h.call, Deg.score, le_sub_comm, sub_le_iff_le_add, h.H_le_iff]
  intro x hx
  have h1 := h.good.feasible.pinCost_le a t r hx.1

  rw [gap_of_le hx.2.1, gap_eq, inf_eq_right.mpr hx.2.1] at h1
  rw [Deg.score]
  linear_combination h1

variable (hb : ∀ x, d.Reg x → d.deg x ≤ d.deg b)
include hb

private theorem pin_ge {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    d.pinCost a t t - (d.seg a b).call r ≤ d.pinCost a t r := by
  rw [h.call, Deg.score, h.good.feasible.le_pinCost_iff]
  intro x hx
  have h1 := h.good.feasible.pinCost_le a t t (h.good.inf h.left hx)
  rw [gap_of_le inf_le_left, gap_eq, inf_eq_right.mpr inf_le_left] at h1
  have has := h.good.sup h.left hx
  have h2 := h.score_le ⟨h.good.inf has h.right, le_inf le_sup_left h.le, inf_le_right⟩ r
  rw [Deg.score] at h2
  rw [gap_eq, gap_eq, inf_comm x a]
  linear_combination
    h1 + h.good.supermod h.left hx + h2 +
    h.good.supermod has h.right + hb _ (h.good.sup has h.right) +
    r * len_mono (show (a ⊔ x) ⊓ b ≤ _ from inf_le_left) + r * len_val a x

private theorem pin_lim {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t => d.pinCost a t r) atTop (𝓝 (-d.deg a - (d.seg a b).call r)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((h.good.tendsto_pinCost_diag h.left).sub_const _)
    tendsto_const_nhds (pin_ge h hb hr) (pin_le h · r)

end

namespace Gallery
attribute [local instance_reducible] Scale.raw
variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

variable {C D : Type} [Fintype C] [Fintype D]

/-- Horizontal inputs of a varied endpoint near zero, at zero.
We retain all of `EndAt` for convenience. -/
public structure Hinge (a : D ↪ C) (y : Φ.Link) (e : Ends (g.Tpl C y)) (M : HMat D) :
    Prop where
  le : e.lo ≤ e.hi
  here : EndAt (g.stage a y) e.lo e.hi 0 M

public theorem hinge_pair : g.Hinge (.refl Bool) 1 g.d.pair.ends (g.d.m • g.d.P.q) where
  le := g.laws.pair.le
  here := g.laws.pair_zero ▸ g.laws.pair.near.self_of_nhds

public theorem hinge_joint (R : Type) [Fintype R] [Nonempty R] :
    g.Hinge (.refl _) 1 (g.d.joint R).ends ((g.d.joint R).M 0) :=
  ⟨(g.laws.joint R).le, (g.laws.joint R).near.self_of_nhds⟩

namespace Hinge
variable {g} {a : D ↪ C} {y : Φ.Link} {e : Ends (g.Tpl C y)} {M}
variable [Nonempty C] [Nonempty D] [s.Law] [s.CostLimit]
variable (h : g.Hinge a y e M)
local notation "K" => Ends.lo (g.ends y e)
local notation "T" => Ends.hi (g.ends y e)
local notation "d" => Reading.h (g.S.read a y)
local notation "q₀" => Reading.q (g.S.read a y)
local notation "σ" => g.slope a y (g.ends y e)
include h

private theorem seg (x) : ((g.S.read a y).h x).Segment K T :=
  ((g.read a y).full x).segment ((g.ok_eval ..).reg _) ((g.ok_eval ..).reg _)
    (g.eval_mono _ h.le)

theorem deg_lo (x) : (d x).deg K = -M.quad x :=
  (g.deg_eval ..).trans (h.here.hK x)

theorem deg_hi (x) : (d x).deg T = 0 :=
  (g.deg_eval ..).trans (h.here.hT x)

private theorem deg_le (x U) (hu : (d x).Reg U) :
    (d x).deg U ≤ (d x).deg T :=
  ((g.read a y).deg_nonpos hu).trans_eq (h.deg_hi x).symm

public section

theorem q_lo : q₀ K = -M := by
  refine HMat.eq_of_quad fun x => ?_
  rw [ends_lo, g.q_eval, h.here.hK, HMat.neg_quad]

theorem q_hi : q₀ T = 0 := by
  refine HMat.eq_of_quad fun x => ?_
  rw [ends_hi, g.q_eval, h.here.hT, HMat.zero_quad]

theorem slope_mass (x) : (σ x).mass = (g.ends y e).mass := (h.seg x).mass

theorem moment (x) : (σ x).moment = M.quad x :=
  (h.seg x).moment.trans (by rw [h.deg_hi, h.deg_lo, zero_sub, neg_neg])

theorem lower (x) : (σ x).Lower 0 := by
  refine (h.seg x).lower_iff.mpr fun U hu _ => ?_
  simpa only [Deg.score, zero_mul, sub_zero] using h.deg_le x U hu

theorem tendsto_call (x) {r} (hr : 0 ≤ r) :
    Tendsto (fun t => (g.stage a y).F 0 x e.lo t r) atTop
      (𝓝 (M.quad x - (σ x).call r)) := by
  have lim := pin_lim (h.seg x) (h.deg_le x) hr
  rw [h.deg_lo, neg_neg] at lim
  exact lim.congr' ((eventually_ge_atTop 0).mono fun t ht => g.pinCost_eval a y _ _ ht hr)

theorem upper (x) : (σ x).Upper (s.a * ‖x‖ ^ 2) := by
  rw [SLaw.upper_iff]
  refine le_antisymm ?_ ((σ x).call_nonneg _)
  have lim := (h.seg x).good.tendsto_pinCost_diag (h.seg x).left
  rw [h.deg_lo, neg_neg] at lim
  exact (le_sub_self_iff _).mp (le_of_tendsto_of_tendsto lim
    (h.tendsto_call x (show 0 ≤ (s.a : ℝ) * ‖x‖ ^ 2 by positivity))
    ((eventually_ge_atTop 0).mono fun t ht =>
      (g.pinCost_eval a y _ _ ht ht).trans_le (h.here.sat x ht ht)))

end
end Hinge

public section
variable [s.Law] [s.CostLimit]
variable (x : QCol Bool)

theorem pairSlope_mass : (g.pairSlope x).mass = g.d.m :=
  (g.hinge_pair.slope_mass x).trans g.mass_pair

theorem pairSlope_moment : (g.pairSlope x).moment = g.d.m * g.d.P.q.quad x :=
  (g.hinge_pair.moment x).trans (HMat.smul_quad ..)

theorem pairSlope_lower : (g.pairSlope x).Lower 0 := g.hinge_pair.lower x

theorem pairSlope_upper : (g.pairSlope x).Upper (s.a * ‖x‖ ^ 2) := g.hinge_pair.upper x

theorem pairSlope_call :
    (g.pairSlope x).call (g.d.P.q.quad x) ≤ 2 * g.d.m * (g.d.slack * ‖x‖ ^ 2) := by
  let A := g.d.P.q.quad x
  let b := g.d.slack * ‖x‖ ^ 2
  let top := (s.a : ℝ) * ‖x‖ ^ 2
  have hA : 0 ≤ A := by simpa using g.laws.q_nonneg x
  have hb : 0 ≤ b := by
    have := g.laws.laws.err_nonneg
    unfold b Site.slack; positivity
  have ht : 0 ≤ top := by unfold top; positivity
  have test : (g.pairSlope x).call (A + b) ≤ g.d.m * b := by
    have h := le_of_tendsto ((g.hinge_pair.tendsto_call x ht).sub
      (g.hinge_pair.tendsto_call x (add_nonneg hA hb)))
      ((eventually_ge_atTop 0).mono fun t h => g.laws.tight x t top h ht)

    rw [(g.hinge_pair.upper x).call, sub_zero, sub_sub_cancel] at h
    exact h
  have h := (abs_le.mp ((g.pairSlope x).call_lip A (A + b))).2
  rw [g.pairSlope_mass, abs_sub_comm, add_sub_cancel_left, abs_of_nonneg hb] at h
  exact (sub_le_iff_le_add.mp h).trans ((add_le_add le_rfl test).trans_eq (by unfold b; ring))

end
end Gallery

end OAI.NumberTheory.BSD.RADCOM.C10
