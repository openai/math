module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Radial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Uniform jets on radial annuli; calibration of slab solver

We give estimates for the radial change of variables in the
scaled-derivative norms of the slab criterion. In the infinitesimal
mass regime we justify the geometric setup (slopes positive etc.);
higher order estimates don't require the mass infinitesimal.

Applying the annulus estimates and constructing the pilot,
we get stability from low-order absolute metric bounds at fixed
sufficiently small tolerances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith Ultra.Auction

open Bill Ax Ultra _root_.Filter Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Affine annulus test, exactly as in `ann`. -/
def field (m : ℝ) (y v : X4) := y + tx (v 0 / m) (R (sp y) • sp v)

theorem field_zero (m : ℝ) (y : X4) : field m y 0 = y := by simp [field]

theorem field_cd (m : ℝ) (y : X4) {k : ℕ∞ω} : ContDiff ℝ k (field m y) :=
  contDiff_const.add (((contDiff_apply ℝ ℝ 0).div_const m).tx
    ((contDiff_const (c := R (sp y))).smul (spCLM 3).contDiff))

structure Probe where
  a : Hy Rim
  y : Hy X4
  k : ℕ
  setup : Ev a.Setup
  zone : Ev (srad y ∈ a.zone)

namespace Probe

variable (A : Probe)

/-- Hole radius and its product with the scale. -/
abbrev r : Hy ℝ := srad A.y
abbrev d : Hy ℝ := A.a.d A.r

section Jet

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Test (w : Hy ℝ) (f : Hy (X4 → E)) : Prop where
  jet : JetAt .base A.k w (f ∘ field A.a.m A.y) 0

namespace Test

variable {A} {w z : Hy ℝ} {f g : Hy (X4 → E)}

theorem mono (h : A.Test w f) (h' : w ≲ z) : A.Test z f :=
  ⟨h.jet.mono (Budget.bound_base.mpr h')⟩

theorem congr (h : A.Test w f) (e : Ev (g =ᶠ[𝓝 A.y] f)) : A.Test w g := by
  refine ⟨h.jet.congr ?_⟩
  filter_upwards [e] with i hi
  have ht := (field_cd A.a.m A.y (k := ∞)).continuous.tendsto 0
  rw [field_zero] at ht
  exact hi.comp_tendsto ht

theorem value_norm (h : A.Test w f) : ‖f A.y‖ ≲ w := by
  simpa only [Function.comp_apply, field_zero] using Budget.bound_base.mp h.jet.val

theorem value {f : Hy (X4 → ℝ)} (h : A.Test w f) : f A.y ≲ w := by
  have e : |f A.y| ≲ w := h.value_norm
  aprice [e]

theorem ann {f : Hy (X4 → M4)} (h : A.Test w f) :
    Bill.ann A.a.m A.k f A.y ≲ w :=
  Budget.bound_base.mp h.jet.bound

theorem const {v : Hy E} (h : ‖v‖ ≲ w) : A.Test w (fun _ => v) :=
  ⟨JetAt.const (Budget.bound_base.mpr h)⟩

theorem constR {v : Hy ℝ} (h : v ≲ w) : A.Test w (fun _ => v) :=
  const (show |v| ≲ w from by aprice [h])

theorem zero : A.Test w (fun _ => (0 : E)) := ⟨.zero⟩

theorem neg (h : A.Test w f) : A.Test w (fun y => -f y) := ⟨h.jet.neg⟩

theorem add (h : A.Test w f) (g' : A.Test w g) : A.Test w (fun y => f y + g y) :=
  ⟨h.jet.add g'.jet⟩

theorem sub (h : A.Test w f) (g' : A.Test w g) : A.Test w (fun y => f y - g y) :=
  ⟨h.jet.sub g'.jet⟩

theorem map (L : E →L[ℝ] F) (h : A.Test w f) : A.Test w (fun y => L (f y)) :=
  ⟨h.jet.map L⟩

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (X4 → F)}
    (hf : A.Test w f) (hg : A.Test z g) :
    A.Test (w*z) (fun y => L (f y) (g y)) :=
  ⟨hf.jet.bilinear L hg.jet (.const _)⟩

section
variable {f : Hy (X4 → ℝ)} {g : Hy (X4 → E)}

theorem smul (hf : A.Test w f) (hg : A.Test z g) :
    A.Test (w*z) (fun y => f y • g y) :=
  ⟨hf.jet.smul hg.jet (.const _)⟩

theorem smul_one (hf : A.Test w f) (hg : A.Test 1 g) :
    A.Test w (fun y => f y • g y) := by
  simpa only [mul_one] using hf.smul hg

theorem one_smul (hf : A.Test 1 f) (hg : A.Test w g) :
    A.Test w (fun y => f y • g y) := by
  simpa only [one_mul] using hf.smul hg

end

section
variable {f : Hy (X4 → ℝ)} {g : Hy (X4 → ℝ)}

theorem mul (hf : A.Test w f) (hg : A.Test z g) :
    A.Test (w*z) (fun y => f y * g y) :=
  hf.smul hg

theorem mul_unit (hf : A.Test w f) (hg : A.Test 1 g) :
    A.Test w (fun y => f y * g y) := by
  simpa only [mul_one] using hf.mul hg

theorem unit_mul (hf : A.Test 1 f) (hg : A.Test w g) :
    A.Test w (fun y => f y * g y) := by
  simpa only [one_mul] using hf.mul hg

end

section
variable {f : Hy (X4 → M4)} {g : Hy (X4 → M4)}

theorem mm (hf : A.Test w f) (hg : A.Test z g) :
    A.Test (w*z) (fun y => f y * g y) :=
  hf.bilinear matrixMulB hg

theorem mm_one (hf : A.Test w f) (hg : A.Test 1 g) :
    A.Test w (fun y => f y * g y) := by
  simpa only [mul_one] using hf.mm hg

theorem one_mm (hf : A.Test 1 f) (hg : A.Test w g) :
    A.Test w (fun y => f y * g y) := by
  simpa only [one_mul] using hf.mm hg

end

theorem comp {g : Hy (E → F)} (hf : A.Test 1 f)
    (hg : JetAt .base A.k w g (f A.y)) :
    A.Test w (fun y => g (f y)) :=
  ⟨hf.jet.comp_left (g := g) (by simpa only [Function.comp_apply, field_zero]) (.const _)⟩

theorem compact {g : E → F} {s : Set E} (hf : A.Test 1 f)
    (hs : IsCompact s) (hg : ∀ x ∈ s, ContDiffAt ℝ A.k g x)
    (he : Ev (f A.y ∈ s)) : A.Test 1 (fun y => g (f y)) :=
  hf.comp (JetAt.of_compact hs hg he)

theorem closed [ProperSpace E] {g : E → F} {s : Set E} (hf : A.Test 1 f)
    (hs : IsClosed s) (hg : ∀ x ∈ s, ContDiffAt ℝ A.k g x)
    (he : Ev (f A.y ∈ s)) : A.Test 1 (fun y => g (f y)) := by
  obtain ⟨C, _, hc⟩ := hf.value_norm
  refine hf.compact ((isCompact_closedBall (0 : E) C).inter_right hs)
    (fun x hx => hg x hx.2) ?_
  refine Ev.and ?_ he
  simpa [Metric.mem_closedBall] using hc

theorem smooth [ProperSpace E] {g : E → F} (hf : A.Test 1 f)
    (hg : ContDiff ℝ A.k g) : A.Test 1 (fun y => g (f y)) :=
  hf.closed isClosed_univ (fun _ _ => hg.contDiffAt) (.of_forall (Set.mem_univ _))

theorem tx {f : Hy (X4 → ℝ)} {g : Hy (X4 → X3)}
    (hf : A.Test w f) (hg : A.Test w g) :
    A.Test w (fun y => SmoothBranching.tx (f y) (g y)) :=
  ⟨(hf.jet.prodMk hg.jet).map (txCLE 3).toContinuousLinearMap⟩

variable {f : Hy (X4 → ℝ)}

theorem inv (hf : A.Test 1 f) {c : ℝ} (hc : 0 < c) (he : Ev (c ≤ f A.y)) :
    A.Test 1 (fun y => (f y)⁻¹) :=
  hf.closed isClosed_Ici (fun _ hx => contDiffAt_id.inv (hc.trans_le hx).ne') he

theorem square (hf : A.Test w f) :
    A.Test (w^2) (fun y => (f y)^2) := by
  simp only [sq]; exact hf.mul hf

theorem square_unit (hf : A.Test 1 f) :
    A.Test 1 (fun y => (f y)^2) := by
  simpa only [one_pow] using hf.square

theorem even {g : ℝ → ℝ} (hf : A.Test w f) (hw : w ≲ 1)
    (hg : ContDiff ℝ ω g) (he : ∀ x, g (-x) = g x) :
    A.Test (w^2) (fun y => g (f y) - g 0) := by
  obtain ⟨h, hh, e⟩ := even_factor hg he
  exact (hf.square.mul_unit ((hf.mono hw).smooth (hh.of_le le_top))).congr
    (.of_forall (.of_forall fun y => e _))

end Test

theorem fixed (v : E) : A.Test 1 (fun _ => v) := .const (by aprice [])

theorem one : A.Test 1 (fun _ => (1 : ℝ)) := A.fixed _

end Jet

/-! ## Elementary scales and radial jets -/

theorem radius_lower : Ev (1 ≤ A.r) :=
  A.zone.mono fun hr => (show 1 ≤ edge by rarith [edge_bounds.1]).trans hr.1

theorem radius_pos : Ev (0 < A.r) :=
  A.zone.mono fun hr => Rim.zone_pos hr

theorem inv_bound : A.r⁻¹ ≲ 1 := by aprice [A.radius_lower]

theorem m_pos : Ev (0 < A.a.m) := A.setup.mono fun h => h.pos

theorem d_mem : Ev (A.d ∈ Set.Ioc 0 2) := by
  filter_upwards [A.m_pos, A.zone] with i h u
  exact ⟨mul_pos h (Rim.zone_pos u), (le_div_iff₀' h).mp u.2⟩

theorem d_pos : Ev (0 < A.d) := A.d_mem.mono fun h => h.1

theorem d_bound : A.d ≲ 1 := by
  have hu : Ev (A.d ≤ 2) := A.d_mem.mono fun h => h.2
  aprice [A.d_pos, hu]

theorem d_eq : Ev (A.d = A.a.m * A.r) := .of_forall rfl

theorem d_sq : A.d^2 ≲ 1 := by aprice [A.d_bound]

theorem regular_size : R (sp A.y) ≐ A.r := by
  have e : Ev (R (sp A.y) = √(1 + A.r^2)) := by
    refine .of_forall ?_
    intro i
    rw [R, ← rad_sq]
  aprice [e, A.radius_lower]

theorem space : A.Test A.r sp := by
  have h : ‖sp A.y‖ ≲ A.r :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_rad _))
  have j : JetAt .base A.k 1 sp (0 : Hy X4) :=
    .of_compact isCompact_singleton (fun _ _ => (spCLM 3).contDiff.contDiffAt)
      (.of_forall (Set.mem_singleton _))
  have t := j.const_smul (Budget.bound_base.mpr A.regular_size.1)
  simp only [mul_one] at t
  refine ⟨((JetAt.const (Budget.bound_base.mpr h)).add t).congr ?_⟩
  exact .of_forall (.of_forall fun v => by simp only [Function.comp_apply, field, sp_add, sp_tx])

theorem time : A.Test 1 (fun y => A.a.m * (y 0 - A.y 0)) := by
  have j : JetAt .base A.k 1 (fun v : X4 => v 0) 0 :=
    .of_compact isCompact_singleton (fun _ _ => (contDiff_apply ℝ ℝ 0).contDiffAt)
      (.of_forall (Set.mem_singleton _))
  refine ⟨j.congr ?_⟩
  filter_upwards [A.m_pos] with i hm
  exact .of_forall fun v => by simp [field, mul_div_cancel₀ _ hm.ne']

private theorem normalized :
    A.Test 1 (fun y => A.r⁻¹ * srad y) := by
  have v : A.Test 1 (fun y => A.r⁻¹ • sp y) :=
    ((Test.constR (v := A.r⁻¹) .rfl).smul A.space).mono (by aprice [])
  have e : Ev (SmoothBranching.rad (A.r⁻¹ • sp A.y) = 1) := by
    filter_upwards [A.radius_pos] with i hp
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  refine (v.closed (isClosed_eq continuous_rad continuous_const)
    (fun x hx => contDiffAt_rad <| rad_pos_iff.mp (by rw [hx]; exact zero_lt_one)) e).congr ?_
  filter_upwards [A.radius_pos] with i hp
  exact .of_forall fun y => by dsimp only; rw [rad_smul, abs_of_pos (inv_pos.mpr hp)]

theorem radius : A.Test A.r srad := by
  refine ((Test.constR (v := A.r) .rfl).mul_unit A.normalized).congr ?_
  filter_upwards [A.radius_pos] with i hp
  exact .of_forall fun y => (mul_inv_cancel_left₀ hp.ne' _).symm

theorem inverse : A.Test A.r⁻¹ (fun y => (srad y)⁻¹) := by
  have e : Ev (1 ≤ A.r⁻¹ * srad A.y) :=
    A.radius_pos.mono fun hp => (inv_mul_cancel₀ hp.ne').ge
  refine ((Test.constR (v := A.r⁻¹) .rfl).mul_unit
    (A.normalized.inv zero_lt_one e)).congr ?_
  filter_upwards [A.radius_pos] with i hp
  exact .of_forall fun y => by dsimp only; rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hp.ne']

theorem rr : A.Test 1 Polar.rr := by
  have h : A.Test 1 dr :=
    Test.zero.tx ((A.inverse.smul A.space).mono (by aprice []))
  exact h.smooth cd_outer

theorem scaled : A.Test A.d (fun y => A.a.d (srad y)) :=
  (Test.constR (v := A.a.m) .rfl).mul A.radius

theorem μ : A.Test 1 (fun _ => A.a.μ) := by
  have h : Ev (0 ≤ A.a.μ ∧ A.a.μ ≤ 11/10) := A.setup.mono fun s => s.mass
  exact .constR (by aprice [h])

theorem second : A.Test 1 (fun _ => A.a.c) := by
  have h : Ev (0 ≤ A.a.c ∧ A.a.c ≤ 1/2) := A.setup.mono fun s => s.second
  exact .constR (by aprice [h])

/-! ## Straight and round factors -/

theorem second_term :
    A.Test (A.r⁻¹^2) (fun y => A.a.c * ((srad y)⁻¹)^2) :=
  A.second.unit_mul A.inverse.square

theorem first_correction :
    A.Test A.r⁻¹ (fun y => A.a.μ * (srad y)⁻¹ + A.a.c * ((srad y)⁻¹)^2) :=
  (A.μ.unit_mul A.inverse).add (A.second_term.mono (by aprice [A.inv_bound]))

theorem straight_dH :
    A.Test A.r⁻¹ (fun y => A.a.straight.H (srad y) - 1) :=
  A.first_correction.congr (by refine .of_forall ?_; simp [Rim.straight])

theorem straight_dV :
    A.Test (A.r⁻¹^2) (fun y => A.a.straight.V (srad y) - 1) :=
  A.second_term.neg.congr (by refine .of_forall ?_; simp [Rim.straight])

theorem straight_H : A.Test 1 (fun y => A.a.straight.H (srad y)) :=
  A.one.add (A.first_correction.mono A.inv_bound)

theorem straight_V : A.Test 1 (fun y => A.a.straight.V (srad y)) :=
  A.one.sub (A.second_term.mono (by aprice [A.inv_bound]))

theorem den_term :
    A.Test (A.d^2) (fun y => (A.a.d (srad y) / 2)^2) := by
  simp only [div_eq_mul_inv]
  exact (A.scaled.mul_unit (A.fixed _)).square

theorem den : A.Test 1 (fun y => Round.den (A.a.d (srad y))) :=
  A.one.add (A.den_term.mono A.d_sq)

theorem round_V : A.Test 1 (fun y => A.a.round.V (srad y)) :=
  A.den.inv zero_lt_one (.of_forall (Round.one_le _))

theorem round_dV : A.Test (A.d^2) (fun y => A.a.round.V (srad y) - 1) := by
  refine (A.den_term.neg.mul_unit A.round_V).congr ?_
  refine .of_forall (.of_forall ?_)
  intro y
  dsimp only [Rim.round]
  have h := inv_mul_cancel₀ (Round.pos (A.a.d (srad y))).ne'
  unfold Round.den at h ⊢
  rarith [h]

theorem round_dH : A.Test (A.d^2) (fun y => A.a.round.H (srad y) - 1) := by
  simpa only [Round.angular_zero, Rim.round] using
    A.scaled.even A.d_bound Round.smooth Round.even

namespace Test

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A} {w : Hy ℝ} {f g h : Hy (X4 → E)}

theorem chain (hf : A.Test w (fun x => f x - g x)) (hg : A.Test w (fun x => g x - h x)) :
    A.Test w (fun x => f x - h x) :=
  (hf.add hg).congr (.of_forall (.of_forall (fun _ => (sub_add_sub_cancel ..).symm)))

theorem symm (hf : A.Test w (fun x => f x - g x)) :
    A.Test w (fun x => g x - f x) :=
  hf.neg.congr (.of_forall (.of_forall (fun _ => (neg_sub ..).symm)))

theorem resolve (hf : A.Test w (fun x => f x - g x)) (hg : A.Test w g) : A.Test w f :=
  (hf.add hg).congr (.of_forall (.of_forall (fun _ => (sub_add_cancel ..).symm)))

end Test

/-! ## Splice estimates -/

abbrev s : Hy ℝ := A.a.splice A.r

theorem splice : A.Test A.s (fun y => A.a.splice (srad y)) :=
  A.scaled.square.mul A.radius

theorem s_eq : Ev (A.s = A.d^2 * A.r) := .of_forall rfl

theorem hi_germ (h : Ev (2 < A.s)) :
    Ev (∀ᶠ x in 𝓝 A.y, 2 < A.a.splice (srad x)) := by
  filter_upwards [h] with i hi
  exact (A.a.splice_cd.continuous.comp continuous_srad).continuousAt.eventually
    (eventually_gt_nhds hi)

theorem lo_germ (h : Ev (A.s < 1)) :
    Ev (∀ᶠ x in 𝓝 A.y, A.a.main.H (srad x) = A.a.straight.H (srad x) ∧
      A.a.main.V (srad x) = A.a.straight.V (srad x)) := by
  filter_upwards [h] with i hi
  filter_upwards [(A.a.splice_cd.continuous.comp continuous_srad).continuousAt.eventually
    (eventually_lt_nhds hi)] with x hx
  exact A.a.main_lo hx

theorem step :
    A.Test 1 (fun y => Rim.step (A.a.splice (srad y))) ∧
    A.Test 1 (fun y => Rim.slope (A.a.splice (srad y))) := by
  by_cases h : A.s ≲ 1
  · have k : (A.k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact ⟨(A.splice.mono h).smooth (Rim.cd_step.of_le k),
      (A.splice.mono h).smooth (Rim.cd_slope.of_le k)⟩
  have hg := A.hi_germ (by aprice [h, A.s_eq, A.radius_pos])
  exact ⟨A.one.congr (hg.mono fun h => h.mono fun _ hx => (Rim.step_hi hx).1),
    Test.zero.congr (hg.mono fun h => h.mono fun _ hx => (Rim.step_hi hx).2)⟩

theorem difference :
    A.Test (A.d^2) (fun y => A.a.main.H (srad y) - A.a.straight.H (srad y)) ∧
    A.Test (A.d^2) (fun y => A.a.main.V (srad y) - A.a.straight.V (srad y)) := by
  by_cases h : A.r⁻¹ ≲ A.d^2
  · have u := A.round_dH.chain (A.straight_dH.mono h).symm
    have v := A.round_dV.chain
      (A.straight_dV.mono (by aprice [h, A.inv_bound])).symm
    simp only [Rim.main, Profile.mix, add_sub_cancel_left,
      add_sub_right_comm (_ + _) _ _] -- V
    exact ⟨A.step.1.unit_mul u, (A.step.1.unit_mul v).add (A.step.2.unit_mul u)⟩
  · have hg := A.lo_germ (by aprice [h, A.s_eq])
    exact ⟨Test.zero.congr (hg.mono fun h => h.mono fun _ hx => sub_eq_zero.mpr hx.1),
      Test.zero.congr (hg.mono fun h => h.mono fun _ hx => sub_eq_zero.mpr hx.2)⟩

theorem main_H : A.Test 1 (fun y => A.a.main.H (srad y)) :=
  (A.difference.1.mono A.d_sq).resolve A.straight_H

theorem main_V : A.Test 1 (fun y => A.a.main.V (srad y)) :=
  (A.difference.2.mono A.d_sq).resolve A.straight_V

theorem angle : A.Test A.d (fun y => A.a.angle (srad y)) := by
  refine (A.scaled.mul_unit A.main_H).congr ?_
  simp only [Rim.d, Rim.angle, Profile.radius, mul_assoc]
  exact .of_forall .rfl

theorem dcos : A.Test (A.d^2) (fun y => Real.cos (A.a.angle (srad y)) - 1) := by
  simpa only [Real.cos_zero] using A.angle.even A.d_bound Real.contDiff_cos Real.cos_neg

theorem ratio_hi (h : Ev (2 < A.s)) :
    A.Test (A.d^2) (fun y => A.a.ratio (srad y) - 1) := by
  refine A.den_term.congr ?_
  filter_upwards [A.hi_germ h] with i hi
  filter_upwards [hi] with y hy
  rw [A.a.ratio_hi hy, Round.den, add_sub_cancel_left]

theorem ratio_lo (h : Ev (1/2 ≤ Real.cos (A.a.angle A.r))) :
    A.Test (A.d^2) (fun y => A.a.ratio (srad y) - 1) := by
  have inv := ((A.dcos.mono A.d_sq).resolve A.one).inv (by rarith) h
  refine (((A.den_term.add A.dcos).neg).mul_unit inv).congr ?_
  filter_upwards [h, A.radius_pos, A.m_pos] with i hi hr hm
  change 0 < srad A.y at hr
  have ct := (A.a.angle_deriv hr.ne' hm.ne').continuousAt.comp continuous_srad.continuousAt
  filter_upwards [(Real.continuous_cos.continuousAt.comp ct).eventually_ne
    (show Real.cos (A.a.angle A.r) ≠ 0 by rarith [hi])] with y hy
  change Real.cos (A.a.angle (srad y)) ≠ 0 at hy
  rw [Rim.ratio, ite_eq_right hy, div_eq_mul_inv]
  rarith [mul_inv_cancel₀ hy]

theorem ratio_diff (node : Ev (A.a.Node A.r)) :
    A.Test (A.d^2) (fun y => A.a.ratio (srad y) - 1) := by
  rcases ev_or.mp (node.mono fun h => h.cut) with h | h
  · exact A.ratio_hi h
  · exact A.ratio_lo h

theorem ratio (node : Ev (A.a.Node A.r)) :
    A.Test 1 (fun y => A.a.ratio (srad y)) :=
  ((A.ratio_diff node).mono A.d_sq).resolve A.one

/-! ## Valid geometry at small mass -/

theorem hi (tiny : A.a.m ≺ 1) (hd : 1 ≲ A.d) :
    Ev (2 < A.s) := by aprice [tiny, hd, A.d_eq, A.s_eq, A.radius_pos]

private theorem quarter (hd : A.d ≺ 1) {f : Hy (X4 → ℝ)} (hf : A.Test (A.d^2) f) :
    Ev (-(1/4) ≤ f A.y) := by aprice [hd, hf.value]

private theorem round_bounds (d : ℝ) (hd : d ∈ Set.Ioc 0 2) :
    1/4 ≤ Round.angular d ∧ 1/4 ≤ (Round.den d)⁻¹ := by
  have h : 1/4 ≤ (Round.den d)⁻¹ := by
    rw [← one_div]
    refine one_div_le_one_div_of_le (Round.pos d) ?_
    unfold Round.den
    rarith [hd.2 * hd.1, hd.2]
  exact ⟨h.trans (Round.angular_lower d hd.1), h⟩

theorem node (tiny : A.a.m ≺ 1) : Ev (A.a.Node A.r) := by
  by_cases h : 1 ≲ A.d
  · filter_upwards [A.hi tiny h, A.d_mem] with i hi hd
    have e := round_bounds _ hd
    refine ⟨?_, ?_, Or.inl hi, ?_⟩
    · rw [(A.a.main_hi hi).1]
      exact e.1
    · rw [(A.a.main_hi hi).2]
      exact e.2
    · rw [A.a.ratio_hi hi]
      rarith [Round.one_le (A.a.d A.r)]
  · have c : Ev (1/2 ≤ Real.cos (A.a.angle A.r)) := by
      filter_upwards [A.quarter h A.dcos] with i hc
      rarith [hc]
    filter_upwards [c, A.quarter h (A.ratio_lo c), A.quarter h A.difference.1,
      A.quarter h A.difference.2, A.zone, A.setup] with i hc hg hp hv hr hu
    obtain ⟨⟨hx, _⟩, hy⟩ := hu.sharp hr.1
    exact ⟨by rarith [hp, hx], by rarith [hv, hy], Or.inr hc, by rarith [hg]⟩

private def axis (r : ℝ) : X4 := tx 0 (Pi.single 0 r)

private theorem axis_radius {r : ℝ} (hr : 0 < r) : srad (axis r) = r := by
  rw [axis, srad, sp_tx, SmoothBranching.rad, single_dotProduct, Pi.single_eq_same,
    ← sq, Real.sqrt_sq hr.le]

theorem frame (a : Hy Rim) (ha : Ev a.Setup) (tiny : a.m ≺ 1) : Ev a.Frame := by
  suffices h : Ev (∀ r ∈ a.zone, a.Node r) from (ha.and h).mono fun h => ⟨h.1, h.2⟩
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
  have e : Ev (srad (axis r) = r) :=
    hr.mono fun h => axis_radius (Rim.zone_pos h)
  have u : Ev (srad (axis r) ∈ a.zone) := by
    filter_upwards [e, hr] with i he hc
    rw [he]; exact hc
  have v : Ev (a.Node (srad (axis r))) :=
    (Probe.mk a (axis r) 0 ha u).node tiny
  filter_upwards [e, v] with i he hv
  rw [← he]; exact hv

/-! ## Transfer annulus bounds through profile maps -/

private def stretch (x : X4) : X4 →L[ℝ] X4 :=
  (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (srad x • spCLM 3))

private theorem stretch_eq (x v : X4) :
    stretch x v = tx (v 0) (srad x • sp v) := rfl

private theorem stretch_single (x : X4) (i : Fin 4) :
    stretch x (Pi.single i 1) = probeR x i := by
  rw [stretch_eq, probeR]
  cases i using Fin.cases
  · simp [sp_single_zero, tx_single_zero]
  · rename_i i
    have e : srad x • Pi.single i (1 : ℝ) = Pi.single i (srad x) := by
      ext; simp [Pi.single_apply]
    have h : (i.succ == 0) = false := by simp
    simp [sp_single_succ, e, tx_single_succ, h, eq_comm (a := (0 : Fin 4))]

private theorem air_jet (k : ℕ) {x : Hy X4} {f : Hy (X4 → M4)} {w : Hy ℝ}
    (hf : Ev (AnnBoundR w k f x)) (hc : Ev (ContDiffAt ℝ k f x)) :
    JetAt .base k w (fun v => f (x + stretch x v)) 0 := by
  have ht : Ev (ContDiffAt ℝ k (fun v => f (x + v)) (stretch x 0)) := by
    filter_upwards [hc] with i hi
    exact (show ContDiffAt ℝ k f (x + stretch x 0) by simpa).comp _
      (contDiffAt_const.add contDiffAt_id)
  have hg : Ev (ContDiffAt ℝ k (fun v => f (x + stretch x v)) 0) :=
    ht.mono fun h => h.comp 0 (stretch _).contDiff.contDiffAt
  refine JetAt.of_pds hg ?_ (.const _)
  intro l hl
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [hl, hg, ht, hf] with i hi hy ha hb
  rw [pds_eq_iteratedFDeriv (hy.of_le (Nat.cast_le.mpr hi)),
      iteratedFDeriv_comp_clm _ (ha.of_le (Nat.cast_le.mpr hi)),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_left, map_zero, add_zero]
  simp only [stretch_single]
  have d := hb l.length hi l.get
  exact (Matrix.norm_le_iff ((abs_nonneg _).trans (d 0 0))).mpr d

structure Visits (φ : Hy (X4 → X4)) : Prop where
  ne : Ev (srad (φ A.y) ≠ 0)
  time : A.Test 1 (fun x => φ x 0 - φ A.y 0)
  space : A.Test (srad (φ A.y)) (fun x => sp (φ x))

theorem Visits.test {A : Probe} {φ : Hy (X4 → X4)} (h : A.Visits φ)
    {g : Hy (X4 → M4)} {w : Hy ℝ}
    (hf : Ev (AnnBoundR w A.k g (φ A.y))) (hc : Ev (ContDiffAt ℝ A.k g (φ A.y))) :
    A.Test w (fun x => g (φ x)) := by
  have e := h.space.sub (.const h.space.value_norm)
  have b := ((Test.constR (v := (srad (φ A.y))⁻¹) .rfl).smul e)
  have d := h.time.tx (b.mono (by aprice []))
  refine (d.comp (g := fun v => g (φ A.y + stretch (φ A.y) v))
    ((air_jet A.k hf hc).congr_point ?_)).congr ?_
  · exact .of_forall (by simp)
  · filter_upwards [h.ne] with i hi
    refine .of_forall fun x => ?_
    dsimp only
    rw [stretch_eq, tx_zero, sp_tx, smul_smul, mul_inv_cancel₀ hi, one_smul,
        tx_sub, tx_sp, tx_sp, add_sub_cancel]

/-! ## Profiles in good standing -/

structure Good (p : Hy Profile) : Prop where
  H : A.Test 1 (fun y => p.H (srad y))
  V : A.Test 1 (fun y => p.V (srad y))
  smooth : Ev (p.Smooth A.r)
  low : Ev (1/4 ≤ p.H A.r)
  reach : Ev (3 ≤ p.radius A.r)

theorem straight : A.Good A.a.straight where
  H := A.straight_H
  V := A.straight_V
  smooth := A.radius_pos.mono fun h => Rim.straight_smooth _ h.ne'
  low := (A.zone.and A.setup).mono fun h => (by rarith : (1:ℝ)/4 ≤ 1).trans
    (h.2.sharp h.1.1).1.1
  reach := (A.zone.and A.setup).mono fun h => h.2.reach h.1.1

theorem main (ha : Ev A.a.Frame) : A.Good A.a.main where
  H := A.main_H
  V := A.main_V
  smooth := (A.radius_pos.and A.m_pos).mono fun h => Rim.main_smooth _ h.1.ne' h.2.ne'
  low := (ha.and A.zone).mono fun h => (h.1.node _ h.2).angular
  reach := (ha.and A.zone).mono fun h => (h.1.reach h.2).1

theorem Test.diag {A : Probe} {t r a : Hy (X4 → ℝ)} {w : Hy ℝ}
    (ht : A.Test w t) (hr : A.Test w r) (ha : A.Test w a) :
    A.Test w (fun y => Polar.diag y (t y) (r y) (a y)) :=
  ((ht.smul_one (A.fixed _)).add (hr.smul_one A.rr)).add
    (ha.smul_one ((A.fixed _).sub A.rr))

namespace Good

variable {A} {p : Hy Profile} (h : A.Good p)
include h

theorem mat : A.Test 1 p.mat := A.one.diag h.V h.H

theorem cong {w : Hy ℝ} {f : Hy (X4 → M4)} (hf : A.Test w f) :
    A.Test w (fun y => p.cong y (f y)) := by
  have t : A.Test 1 (fun y => (p.mat y).transpose) :=
    h.mat.congr (.of_forall (.of_forall fun _ => Polar.transpose ..))
  exact (t.one_mm hf).mm_one h.mat

theorem pos : Ev (0 < p.H A.r) :=
  h.low.mono fun h => (by rarith : (0:ℝ) < 1/4).trans_le h

theorem germ : Ev (∀ᶠ x in 𝓝 A.y, 0 < p.H (srad x)) := by
  filter_upwards [h.pos, h.smooth] with i hi hs
  change Profile.Smooth _ (srad A.y) at hs
  exact (hs.cd.self_of_nhds.continuousAt.comp continuous_srad.continuousAt).eventually
    (eventually_gt_nhds hi)

theorem radius_eq : Ev (srad (p.act A.y) = p.radius A.r) :=
  h.pos.mono fun h => Profile.srad_act h.le

theorem size : srad (p.act A.y) ≐ A.r := by
  have e : Ev (srad (p.act A.y) = A.r * p.H (srad A.y)) := h.radius_eq
  have lo : Ev (1/4 ≤ p.H (srad A.y)) := h.low
  aprice [e, lo, h.H.value]

theorem space : A.Test A.r (fun y => sp (p.act y)) := by
  simp only [Profile.act, sp_tx]
  exact h.H.one_smul A.space

/-- Sample a stationary field. The large time scale doesn't cost anything. -/
theorem sample {f : Hy (X4 → M4)} {w : Hy ℝ}
    (stat : Ev (∀ x y, sp x = sp y → f x = f y))
    (hf : Ev (AnnBoundR w A.k f (p.act A.y)))
    (hc : Ev (ContDiffAt ℝ A.k f (p.act A.y))) :
    A.Test w (fun y => f (p.act y)) := by
  let φ : Hy (X4 → X4) := fun y => tx (p.act A.y 0) (sp (p.act y))
  have eq : Ev (φ A.y = p.act A.y) := .of_forall (tx_sp _)
  have hv : A.Visits φ := by
    have e : Ev (srad (φ A.y) = srad (p.act A.y)) :=
      eq.mono fun e => congrArg _ e
    refine ⟨by aprice [h.size, e, A.radius_pos], ?_, ?_⟩
    · simp only [φ, tx_zero, sub_self]; exact .zero
    · exact (h.space.mono (by aprice [e, h.size])).congr (.of_forall (.of_forall fun _ => sp_tx ..))
  have hu : Ev (AnnBoundR w A.k f (φ A.y)) := by
    filter_upwards [eq, hf] with i e hi; rw [e]; exact hi
  have ht : Ev (ContDiffAt ℝ A.k f (φ A.y)) := by
    filter_upwards [eq, hc] with i e hi; rw [e]; exact hi
  exact (hv.test hu ht).congr (stat.mono fun s => .of_forall fun _ => s _ _ (sp_tx ..).symm)

end Good

theorem place_size (ha : Ev A.a.Frame) :
    srad (A.a.place A.y) ≐ A.d := by
  have e : Ev (srad (A.a.place A.y) = A.a.m * srad (A.a.main.act A.y)) := by
    filter_upwards [A.m_pos] with i hm
    rw [Rim.place, srad, sp_smul, rad_smul, abs_of_pos hm]
  aprice [e, (A.main ha).size, A.d_eq]

theorem visits (ha : Ev A.a.Frame) : A.Visits A.a.place where
  ne := by aprice [A.place_size ha, A.d_pos]
  time := by
    simp only [Rim.place, Profile.act, Pi.smul_apply, tx_zero, smul_eq_mul, ← mul_sub]
    exact A.time
  space := by
    have d : A.Test A.d (fun y => sp (A.a.place y)) :=
      (Test.constR (v := A.a.m) .rfl).smul (A.main ha).space
    exact d.mono (A.place_size ha).2

/-! ## Comparison pairs -/

structure Pair (w : Hy ℝ) (f g : Hy (X4 → ℝ)) : Prop where
  left : A.Test 1 f
  right : A.Test 1 g
  diff : A.Test w (fun y => f y - g y)

namespace Pair

variable {A} {w : Hy ℝ} {f g u v : Hy (X4 → ℝ)}

theorem refl (h : A.Test 1 f) : A.Pair w f f :=
  ⟨h, h, by simp only [sub_self]; exact .zero⟩

theorem neg (h : A.Pair w f g) : A.Pair w (fun y => -f y) (fun y => -g y) :=
  ⟨h.left.neg, h.right.neg, h.diff.neg.congr (.of_forall (.of_forall fun _ => by dsimp only; rarith))⟩

theorem sub (h : A.Pair w f g) (j : A.Pair w u v) :
    A.Pair w (fun y => f y - u y) (fun y => g y - v y) :=
  ⟨h.left.sub j.left, h.right.sub j.right, (h.diff.sub j.diff).congr
    (.of_forall (.of_forall fun _ => by dsimp only; rarith))⟩

theorem mul (h : A.Pair w f g) (j : A.Pair w u v) :
    A.Pair w (fun y => f y * u y) (fun y => g y * v y) :=
  ⟨h.left.mul_unit j.left, h.right.mul_unit j.right,
    ((h.diff.mul_unit j.left).add (h.right.unit_mul j.diff)).congr
      (.of_forall (.of_forall fun _ => by dsimp only; rarith))⟩

theorem square (h : A.Pair w f g) :
    A.Pair w (fun y => (f y)^2) (fun y => (g y)^2) := by
  simp only [sq]
  exact h.mul h

theorem inv (h : A.Pair w f g) {c : ℝ} (hc : 0 < c)
    (hf : Ev (c ≤ f A.y)) (hg : Ev (c ≤ g A.y)) :
    A.Pair w (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) := by
  have l := h.left.inv hc hf
  have r := h.right.inv hc hg
  refine ⟨l, r, ⟨((h.diff.symm.mul_unit l).mul_unit r).jet.congr ?_⟩⟩
  filter_upwards [hf, hg, h.left.jet.cd, h.right.jet.cd] with i x y a b
  have a₀ := a.continuousAt.eventually_ne (y := 0) (by
    rw [Function.comp_apply, field_zero]; exact (hc.trans_le x).ne')
  have b₀ := b.continuousAt.eventually_ne (y := 0) (by
    rw [Function.comp_apply, field_zero]; exact (hc.trans_le y).ne')
  filter_upwards [a₀, b₀] with z hz hw
  simp only [Function.comp_apply] at hz hw ⊢
  field_simp

theorem diag {t u : Hy (X4 → ℝ)} {r s : Hy (X4 → ℝ)}
    (h : A.Pair w t u) (k : A.Pair w r s) (m : A.Pair w f g) :
    A.Test w (fun y => Polar.diag y (t y) (r y) (f y) -
      Polar.diag y (u y) (s y) (g y)) := by
  simp only [Polar.sub]
  exact h.diff.diag k.diff m.diff

end Pair

theorem lapse_eq (p : Profile) (μ r : ℝ) :
    p.lapse μ r = 1 - (2*μ*r⁻¹)*(p.H r)⁻¹ := by
  rw [Profile.lapse, Profile.radius, div_eq_mul_inv, mul_inv, ← mul_assoc]

def Allowed (μ : ℝ) := μ ∈ Set.Icc 0 (11/10)

theorem allowed : Ev (Allowed A.a.μ) := A.setup.mono fun h => h.mass

theorem allowed_one : Ev (Allowed 1) :=
  .of_forall ⟨by rarith, by rarith⟩

theorem mass {m : Hy ℝ} (hm : Ev (Allowed m)) :
    A.Test 1 (fun _ => m) := by
  change Ev (0 ≤ m ∧ m ≤ 11/10) at hm
  exact .constR (by aprice [hm])

theorem lapse_low {μ r : ℝ} (hm : Allowed μ) (hr : 3 ≤ r) :
    1/4 ≤ 1 - 2*μ/r := by
  rw [le_sub_comm, div_le_iff₀ (by rarith [hr] : 0 < r)]
  rarith [hr, hm.2]

namespace Good

variable {A} {p q : Hy Profile} {μ ν : Hy ℝ}

theorem lapse (h : A.Good p) (hm : Ev (Allowed μ)) :
    Ev (1/4 ≤ p.lapse μ A.r) :=
  (hm.and h.reach).mono fun h => lapse_low h.1 h.2

theorem lapse_pair (h : A.Good p) (hm : Ev (Allowed μ)) :
    A.Pair A.r⁻¹ (fun y => p.lapse μ (srad y)) (fun _ => 1) := by
  have e := (((A.fixed (2:ℝ)).mul_unit (A.mass hm)).unit_mul A.inverse).mul_unit
    (h.H.inv (by rarith) h.low)
  simp only [lapse_eq]
  exact ⟨A.one.sub (e.mono A.inv_bound), A.one,
    e.neg.congr (.of_forall (.of_forall fun _ => by dsimp only; rarith))⟩

theorem inv_pair (h : A.Good p) (hm : Ev (Allowed μ)) :
    A.Pair A.r⁻¹ (fun y => (p.lapse μ (srad y))⁻¹) (fun _ => 1) := by
  simpa only [inv_one] using
    (h.lapse_pair hm).inv (by rarith) (h.lapse hm) (.of_forall (by intro;  rarith))

theorem schwarz (h : A.Good p) (hm : Ev (Allowed μ)) :
    A.Test 1 (p.schwarz μ) :=
  (h.lapse_pair hm).left.neg.diag
    (h.V.square_unit.mul_unit (h.inv_pair hm).left) h.H.square_unit

theorem compare (hp : A.Good p) (hq : A.Good q) (hm : Ev (Allowed μ)) (hn : Ev (Allowed ν))
    {w : Hy ℝ} (dμ : μ-ν ≲ w)
    (dH : A.Test w (fun y => p.H (srad y) - q.H (srad y)))
    (dV : A.Test w (fun y => p.V (srad y) - q.V (srad y))) :
    A.Test w (fun y => p.schwarz μ y - q.schwarz ν y) := by
  have ang := Pair.mk hp.H hq.H dH
  have mass := Pair.mk (A.mass hm) (A.mass hn) (Test.constR dμ)
  have lp : A.Pair w (fun y => p.lapse μ (srad y)) (fun y => q.lapse ν (srad y)) := by
    simp only [lapse_eq]
    exact (Pair.refl A.one).sub
      ((((Pair.refl (A.fixed _)).mul mass).mul
        (Pair.refl (A.inverse.mono A.inv_bound))).mul
        (ang.inv (by rarith) hp.low hq.low))
  exact lp.neg.diag
    ((Pair.mk hp.V hq.V dV).square.mul
      (lp.inv (by rarith) (hp.lapse hm) (hq.lapse hn))) ang.square

end Good

/-! ## First radial correction -/

def tail (μ : ℝ) (y : X4) := 2*μ*(srad y)⁻¹

def mink (y : X4) := Polar.diag y (-1) 1 1

theorem leading_sub (μ : ℝ) (y : X4) :
    leading μ y - mink y = tail μ y • (1 : M4) := by
  have e : hyper 0 y = mink y := by
    rw [hyper, mink, Polar.scalar, z]
    norm_num
  rw [leading, e, add_sub_cancel_left, tail, div_eq_mul_inv]
  rfl

theorem leading_diag (μ : ℝ) (y : X4) :
    leading μ y = Polar.diag y (-1 + tail μ y) (1 + tail μ y) (1 + tail μ y) := by
  rw [← sub_left_inj (a := mink y), leading_sub, mink, Polar.sub]
  simp [Polar.unit]

theorem tail_test : A.Test A.r⁻¹ (tail A.a.μ) :=
  ((A.fixed _).mul_unit A.μ).unit_mul A.inverse

theorem leading_small :
    A.Test A.r⁻¹ (fun y => leading A.a.μ y - mink y) := by
  simp only [leading_sub]
  exact A.tail_test.smul_one (A.fixed _)

private theorem inv_second {w : Hy ℝ} {l : Hy (X4 → ℝ)}
    (hl : A.Pair w l (fun _ => 1)) (hi : A.Pair w (fun y => (l y)⁻¹) (fun _ => 1))
    (he : Ev (l A.y ≠ 0)) :
    A.Test (w^2) (fun y => (l y)⁻¹ - 1 + (l y - 1)) := by
  simp only [sq]
  refine ⟨((hi.diff.mul hl.diff).neg).jet.congr ?_⟩
  filter_upwards [he, hl.left.jet.cd] with i e h
  filter_upwards [h.continuousAt.eventually_ne (y := 0)
    (by rwa [Function.comp_apply, field_zero])] with y hy
  simp only [Function.comp_apply] at hy ⊢
  rarith [inv_mul_cancel₀ hy]

theorem expansion :
    A.Test (A.r⁻¹^2) (fun y => A.a.straight.schwarz A.a.μ y - leading A.a.μ y) := by
  let l : Hy (X4 → ℝ) := fun y => A.a.straight.lapse A.a.μ (srad y)
  let v : Hy (X4 → ℝ) := fun y => A.a.straight.V (srad y)
  have hp := (Pair.mk A.straight_H A.one A.straight_dH).inv
    (by rarith) A.straight.low (.of_forall (by intro; rarith))
  simp only [inv_one] at hp
  have hl : A.Test (A.r⁻¹^2) (fun y => -(l y) - (-1 + tail A.a.μ y)) := by
    simp only [sq]
    refine (A.tail_test.mul hp.diff).congr ?_
    simp only [l, lapse_eq, tail]
    exact .of_forall (.of_forall fun _ => by dsimp only; rarith)
  have hi := A.straight.inv_pair A.allowed
  have hs := A.inv_second (A.straight.lapse_pair A.allowed) hi
    ((A.straight.lapse A.allowed).mono fun h => by rarith [h])
  have hv := (Pair.mk A.straight_V A.one A.straight_dV).square
  simp only [one_pow] at hv
  have hd : A.Test (A.r⁻¹^2) (fun y => (v y)^2*(l y)⁻¹ - (1 + tail A.a.μ y)) :=
    (((hv.diff.mul_unit hi.left).add hs).add hl).congr
      (.of_forall (.of_forall fun _ => by dsimp only [l, v]; rarith))
  have ha : A.Test (A.r⁻¹^2) (fun y => (A.a.straight.H (srad y))^2 - (1 + tail A.a.μ y)) := by
    refine ((A.straight_dH.square.add A.second_term).add A.second_term).congr ?_
    simp only [Rim.straight, tail]
    exact .of_forall (.of_forall fun _ => by dsimp only; rarith)
  simp only [Profile.schwarz, leading_diag, Polar.sub]
  exact hl.diag hd ha

theorem good_iso : A.Good isotropic := by
  let b : Hy Rim := ⟨A.a.m, 1, 1/4⟩
  have hb : Ev b.Setup := by
    filter_upwards [A.setup] with i h
    refine ⟨h.pos, h.small, ?_, ?_, ?_⟩
    · change (1:ℝ) ∈ Set.Icc _ _
      exact ⟨by rarith, by rarith⟩
    · change (1/4:ℝ) ∈ Set.Icc _ _
      exact ⟨by rarith, by rarith⟩
    · rw [Rim.straight_eq _ edge_pos.ne']
      change 3 ≤ edge + 1 + 1/4*edge⁻¹
      rw [← edge_eq, mul_assoc, mul_inv_cancel₀ edge_pos.ne']
      rarith
  let B := Probe.mk b A.y A.k hb A.zone
  have H := B.straight
  exact ⟨⟨H.H.jet⟩, ⟨H.V.jet⟩, H.smooth, H.low, H.reach⟩

theorem inner_compare {η : Hy ℝ} (dm : A.a.μ-1 ≲ η) (dc : A.a.c-1/4 ≲ η) :
    A.Test η (fun y => A.a.straight.schwarz A.a.μ y - schwarz y) := by
  have inv := A.inverse.mono A.inv_bound
  have e := (Test.constR dc).mul_unit inv.square_unit
  refine (A.straight.compare A.good_iso A.allowed allowed_one dm
    ((((Test.constR dm).mul_unit inv).add e).congr ?_)
    (e.neg.congr ?_)).congr ?_
  · simp only [isotropic, Rim.straight]
    exact .of_forall (.of_forall fun _ => by dsimp only; rarith)
  · simp only [isotropic, Rim.straight]
    exact .of_forall (.of_forall fun _ => by dsimp only; rarith)
  · filter_upwards [A.zone] with i hi
    have h : 3/2 < srad A.y := by
      have h := hi.1
      rarith [h, edge_bounds.1]
    filter_upwards [continuous_srad.continuousAt.eventually (eventually_gt_nhds h)] with y hy
    rw [isotropic_schwarz hy.le]

theorem hyper_diag (a : Rim) (y : X4) :
    hyper a.m y = Polar.diag y (-(Round.den (a.d (srad y)))^2) 1 1 := by
  have e : 2 - z a.m (sp y) = Round.den (a.d (srad y)) := by
    rw [z_eq, Round.den, Rim.d, srad]; rarith
  rw [hyper, e, Polar.scalar]

theorem hyper_small : A.Test (A.d^2) (fun y => hyper A.a.m y - mink y) := by
  have g := Pair.mk A.den A.one (w := A.d^2) (A.den_term.congr (by
    simp only [Round.den, add_sub_cancel_left]; exact .of_forall .rfl))
  simp only [hyper_diag, mink]
  simpa only [one_pow] using g.square.neg.diag (Pair.refl A.one) (Pair.refl A.one)

theorem outer_compare (ha : Ev A.a.Frame) (h : Ev (2 < A.s))
    (b : Hy (Ticks ℝ)) (hb : Ev (b.m = A.a.m)) :
    A.Test A.r⁻¹ (fun y => A.a.metric b.schR y - hyper A.a.m y) := by
  have p := A.main ha
  have g := p.lapse_pair allowed_one
  have t := ((Pair.refl A.den.square_unit.neg).mul g).diag (p.inv_pair allowed_one)
    (Pair.refl A.one)
  simp only [mul_one] at t
  refine t.congr ?_
  filter_upwards [A.hi_germ h, p.germ, A.radius_pos, A.m_pos, hb]
    with i hi hp hr hm he
  filter_upwards [hi, hp, continuous_srad.continuousAt.eventually_ne
    (show srad A.y ≠ 0 from hr.ne')] with y h₁ h₂ h₃
  rw [Rim.metric_hi h₃ hm h₂ h₁ b he, hyper_diag]

end Probe

open Cal EE.Spot
open scoped Matrix

/-! ## Transporting the pilot -/

namespace Profile

def carry (p : Profile) (v : X4 → M4) (y : X4) := p.cong y (v (p.act y))

variable {p : Profile} {y : X4} {v : X4 → M4}

theorem carry_sp (p : Profile) (h : ∀ x, StationaryAt v x) {x y : X4} (e : sp x = sp y) :
    p.carry v x = p.carry v y := by
  have a : srad x = srad y := congrArg SmoothBranching.rad e
  have j : p.mat x = p.mat y := by rw [mat, mat, a, Polar.congr _ _ _ (dr_eq e)]
  rw [carry, carry, cong, cong, j,
    of_sp h (show sp (p.act x) = sp (p.act y) by rw [act, act, sp_tx, sp_tx, a, e])]

def Here (p : Profile) (y : X4) :=
  ∀ᶠ x in 𝓝 y, srad x ≠ 0 ∧ p.Smooth (srad x)

theorem straight_here (a : Rim) (hy : srad y ≠ 0) : a.straight.Here y :=
  (continuous_srad.continuousAt.eventually_ne hy).mono fun _ h => ⟨h, a.straight_smooth h⟩

theorem Here.carry_germ (h : p.Here y) (v : X4 → M4) :
    EE.Spot.pull p.act v =ᶠ[𝓝 y] p.carry v := by
  filter_upwards [h] with x hx
  rw [EE.Spot.pull, jac_self, hx.2.jac hx.1]
  rfl

theorem Here.nice (h : p.Here y) : niceV p.act y :=
  let e := h.self_of_nhds
  niceV_real.mpr (e.2.act e.1)

theorem Here.regular (h : p.Here y)
    (hv : ContDiff ℝ ∞ v) (hs : ∀ x, (v x).IsSymm) :
    SmoothNear (p.carry v) y ∧ ∀ᶠ z in 𝓝 y, (p.carry v z).IsSymm := by
  have n := nice_pull h.nice (niceM_real.mpr (.of_contDiff hv))
  exact ⟨(niceM_real.mp n).congr (h.carry_germ v),
    (h.carry_germ v).mono fun z hz => hz ▸ pull_isSymm (hs _)⟩

theorem Here.metric (h : p.Here y)
    (hd : (p.carry v y).det ≠ 0) (hv : ContDiff ℝ ∞ v) (hs : ∀ x, (v x).IsSymm) :
    IsChartAt p.act y ∧ IsMetricAt v (p.act y) := by
  rw [← (h.carry_germ v).self_of_nhds, pull_det, jac_self] at hd
  exact ⟨⟨h.nice, fun e => hd (by rw [e]; simp)⟩,
    ⟨niceM_real.mpr (.of_contDiff hv), .of_forall hs, right_ne_zero_of_mul hd⟩⟩

theorem Here.ricci_germ [EE.Theory] (h : p.Here y)
    (hp : IsChartAt p.act y) (hv : IsMetricAt v (p.act y)) :
    ricci (p.carry v) =ᶠ[𝓝 y] p.carry (ricci v) := by
  have ep : ∀ᶠ z in 𝓝 y, IsChartAt p.act z := hp.eventually
  have ev : ∀ᶠ z in 𝓝 y, IsMetricAt v (p.act z) :=
    (niceV_real.mp h.nice).continuousAt.eventually hv.eventually
  filter_upwards [ep, ev, (h.carry_germ v).eventually_nhds, h.carry_germ (ricci v)]
    with z he hg eq er
  rw [← er, ← he.ricci_pull hg]
  have n := nice_pull he.nice hg.nice
  rw [ricci, ricci, dm_congr n eq, ddm_congr n eq, eq.self_of_nhds]

end Profile

/-! ## Low calibration geometry -/

structure Site where
  seed : Hy (Seed ℝ)
  e : Hy ℝ
  C : ℝ
  η : Hy ℝ
  u : Hy (X4 → M4)
  tiny : η ≺ 1
  nominal : Ev (Nominal C η seed e)
  air : Ev (seed.Air C η u)
  y : Hy X4
  zone : Ev (srad y ∈ (rim seed.toTicks e).zone)

namespace Site
open Probe

variable (s : Site)

abbrev a : Hy Rim := rim s.seed.toTicks s.e

abbrev m : Hy ℝ := s.seed.m

abbrev r : Hy ℝ := srad s.y

abbrev d : Hy ℝ := s.a.d s.r

abbrev atOrder (k : ℕ) : Probe :=
  ⟨s.a, s.y, k, s.nominal.mono (fun h => rim_setup h.ticks h.span), s.zone⟩

abbrev A := s.atOrder 2

theorem m_pos : Ev (0 < s.m) := s.A.m_pos

theorem small : s.m ≺ 1 := by
  have e : Ev (s.m ≤ s.η) := s.nominal.mono fun h => h.scale
  aprice [s.tiny, s.m_pos, e]

theorem frame : Ev s.a.Frame := Probe.frame _ s.A.setup s.small

theorem node : Ev (s.a.Node s.r) := s.A.node s.small

theorem dom : Ev (s.a.place s.y ∈ s.seed.DomR (-1/4)) := by
  filter_upwards [s.nominal, s.frame, s.zone] with i h hf hz
  exact (place_lane h.ticks h.span.1 hf hz).2

def Range (p : Hy Profile) : Prop :=
  Ev (srad (p.act s.y) ∈ Set.Icc 3 (2/s.m))

theorem range_main : s.Range s.a.main := by
  filter_upwards [(s.A.main s.frame).radius_eq, s.frame, s.zone] with i h hf hz
  rw [h]
  exact hf.reach hz

theorem range_eye (hd : Ev (s.d ≤ 1/2)) : s.Range s.a.straight := by
  have ang : Ev (s.a.straight.H s.r ≤ 3) := by
    filter_upwards [s.zone, s.A.setup] with i hz h
    exact (h.sharp hz.1).1.2
  filter_upwards [ang, hd, s.A.d_pos, s.A.straight.radius_eq, s.A.straight.reach, s.m_pos]
    with i hi h hp he hl hm
  rw [he]
  refine ⟨hl, (le_div_iff₀' hm).mpr ?_⟩
  change s.m * (s.r * s.a.straight.H s.r) ≤ 2
  rw [← mul_assoc]
  change s.d * _ ≤ 2
  change 0 < s.d at hp
  rarith [h, hi*hp]

theorem stationary : Ev (∀ x, StationaryAt s.u x) :=
  s.air.mono fun h => h.stationary

theorem pilot_close {p : Hy Profile} (g : s.A.Good p) (h : s.Range p) :
    s.A.Test (s.η * s.r⁻¹^2)
      (fun y => p.carry s.u y - p.schwarz s.a.μ y) := by
  let f : Hy (X4 → M4) := s.u - schwarzR s.a.μ
  have stat : Ev (∀ x y, sp x = sp y → f x = f y) := by
    filter_upwards [s.stationary] with i hi x y e
    simp only [f, Pi.sub_apply]
    rw [of_sp hi e, schwarzR_eq _ e]
  have v : Ev (AnnBoundR (s.η / srad (p.act s.y)^2) 2 f (p.act s.y)) :=
    (s.air.and h).mono fun h => h.1.close _ h.2
  have cd : Ev (ContDiffAt ℝ s.A.k f (p.act s.y)) := by
    filter_upwards [s.air, h, s.A.allowed] with i hu hr hm
    have hr' := hr.1
    have hl := lapse_low hm hr'
    exact (hu.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).sub
      (cd_schwarzR _ (by rarith [hr']) (by rarith [hl]))
  have b : srad (p.act s.y) ≐ s.r := g.size
  refine ((g.cong (g.sample stat v cd)).mono (by aprice [b])).congr ?_
  filter_upwards [g.germ, s.A.radius_pos] with i hp hr
  filter_upwards [hp, continuous_srad.continuousAt.eventually_ne
    (show srad s.y ≠ 0 from hr.ne')] with y hy hr'
  rw [← Profile.cong_schwarzR hr' hy]
  simp only [f, Profile.carry, Profile.cong, Pi.sub_apply, mul_sub, sub_mul]

private theorem factor :
    s.A.Pair (s.d^2) (fun y => (s.a.ratio (srad y))^2) (fun _ => 1) := by
  simpa only [one_pow] using
    (Pair.mk (s.A.ratio s.node) s.A.one (s.A.ratio_diff s.node)).square

theorem base_gap :
    s.A.Test (s.d^2) (fun y =>
      s.a.metric s.seed.g y - (s.a.ratio (srad y))^2 • s.a.main.carry s.u y) := by
  let f : Hy (X4 → M4) := fun x => s.seed.g x - s.u (s.m⁻¹ • x)
  have ann : Ev (AnnBoundR (s.C * srad (s.a.place s.y)^2) 2 f (s.a.place s.y)) :=
    (s.air.and s.dom).mono fun h => h.1.gap _ h.2
  have cd : Ev (ContDiffAt ℝ s.A.k f (s.a.place s.y)) := by
    filter_upwards [s.air, s.nominal] with i h hn
    exact (hn.smooth.sub (h.smooth.comp ((contDiff_const (c := s.m⁻¹)).smul contDiff_id))).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have b := s.factor.left.one_smul
    ((s.A.main s.frame).cong ((s.A.visits s.frame).test ann cd))
  have e : srad (s.a.place s.y) ≐ s.d := s.A.place_size s.frame
  refine (b.mono (by aprice [e])).congr ?_
  filter_upwards [s.m_pos] with i hm
  refine .of_forall fun y => ?_
  simp only [Rim.metric, f, Rim.place, Profile.carry, Profile.cong]
  rw [show s.a.m = s.m from rfl, inv_smul_smul₀ hm.ne', mul_sub, sub_mul, smul_sub]

abbrev temp : Hy (X4 → M4) := s.a.metric s.seed.g

abbrev pilot : Hy (X4 → M4) := s.a.straight.carry s.u

theorem near_eye (h : s.Range s.a.straight) :
    s.A.Test (s.d^2) (fun y => s.temp y - s.pilot y) := by
  have gm := s.A.main s.frame
  have pg := s.pilot_close gm s.range_main
  have u : s.A.Test 1 (s.a.main.carry s.u) :=
    (pg.mono (by aprice [s.tiny, s.A.inv_bound])).resolve (gm.schwarz s.A.allowed)
  have d : s.A.Test (s.d^2)
      (fun y => (s.a.ratio (srad y))^2 • s.a.main.carry s.u y - s.a.main.carry s.u y) :=
    (s.factor.diff.smul_one u).congr (.of_forall (.of_forall fun _ => by
      dsimp only; rw [sub_smul, one_smul]))
  refine (s.base_gap.chain d).chain ?_
  by_cases hd : s.r⁻¹ ≲ s.d^2
  · have b : s.η * s.r⁻¹^2 ≲ s.d^2 := by aprice [s.tiny, hd, s.A.inv_bound]
    have hs := gm.compare s.A.straight s.A.allowed s.A.allowed (by simp only [sub_self]; aprice [])
      s.A.difference.1 s.A.difference.2
    exact ((pg.mono b).chain hs).chain ((s.pilot_close s.A.straight h).mono b).symm
  · refine Test.zero.congr ?_
    filter_upwards [s.A.lo_germ (by aprice [hd, s.A.s_eq])] with i hi
    filter_upwards [hi] with y hy
    simp only [pilot, Profile.carry, Profile.act, Profile.cong, Profile.mat]
    rw [hy.1, hy.2, sub_self]

theorem decay (h : s.Range s.a.straight) :
    s.A.Test (s.r⁻¹^2) (fun y => s.pilot y - leading s.a.μ y) :=
  ((s.pilot_close s.A.straight h).mono (by aprice [s.tiny])).chain s.A.expansion

theorem far :
    s.A.Test s.η (fun y => s.temp y - s.a.metric s.seed.schR y) := by
  have ann : Ev (AnnBoundR s.η 2 (s.seed.g - s.seed.schR) (s.a.place s.y)) :=
    (s.air.and s.dom).mono fun h => h.1.ann _ h.2
  have cd : Ev (ContDiffAt ℝ s.A.k (s.seed.g - s.seed.schR) (s.a.place s.y)) := by
    filter_upwards [s.nominal, s.m_pos, s.frame, s.zone, s.node] with i hn hm hf hz hu
    refine (hn.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).sub
      (cd_schR _ ?_ ?_)
    · rw [Rim.srad_place hf.pos hu.hpos, Rim.angle]
      exact mul_ne_zero hf.pos.ne' (by rarith [(hf.reach hz).1])
    · rw [Rim.srad_place hf.pos hu.hpos, Rim.angle, show s.a.m = s.seed.m from rfl,
          mul_comm 2, mul_div_mul_left _ _ hm.ne']
      have hp := lapse_low (μ := 1) ⟨by rarith, by rarith⟩ (hf.reach hz).1
      rw [mul_one] at hp
      rarith [hp]
  refine (s.factor.left.one_smul ((s.A.main s.frame).cong
    ((s.A.visits s.frame).test ann cd))).congr ?_
  simp only [temp, Rim.metric, Profile.cong, Pi.sub_apply, mul_sub, sub_mul, smul_sub]
  exact .of_forall .rfl

def Matches (f g : Hy (X4 → M4)) : Prop :=
  ∃ w : Hy ℝ, w ≺ 1 ∧ s.A.Test w (fun y => f y - g y)

theorem Matches.chain {s : Site} {f g h : Hy (X4 → M4)}
    (hf : s.Matches f g) (hg : s.Matches g h) : s.Matches f h := by
  obtain ⟨u, hu, hf⟩ := hf
  obtain ⟨v, hv, hg⟩ := hg
  exact ⟨|u|+|v|, by aprice [hu, hv], (hf.mono (by aprice [])).chain (hg.mono (by aprice []))⟩

theorem near (hd : s.d ≺ 1) : s.Matches s.temp s.pilot :=
  ⟨_, by aprice [hd], s.near_eye (s.range_eye (by aprice [hd]))⟩

theorem outer (h : 1 ≺ s.r) : s.Matches s.temp (hyper s.m) := by
  by_cases hd : 1 ≲ s.d
  · exact Matches.chain ⟨_, s.tiny, s.far⟩ ⟨_, by aprice [h],
      s.A.outer_compare s.frame (s.A.hi s.small hd) s.seed.toTicks (.of_forall rfl)⟩
  · refine (s.near hd).chain (Matches.chain ⟨_, by aprice [h],
      s.decay (s.range_eye (by aprice [hd]))⟩ ?_)
    exact Matches.chain ⟨_, by aprice [h], s.A.leading_small⟩
      ⟨_, by aprice [hd], s.A.hyper_small.symm⟩

theorem inner (h : s.r ≲ 1) : s.Matches s.temp schwarz := by
  have dm : s.a.μ - 1 ≲ s.η := by
    have e : Ev (|s.a.μ - 1| ≤ s.η) := s.air.mono fun h => h.mass
    aprice [e]
  have dc : s.a.c - 1/4 ≲ s.η := by
    have e : Ev (s.a.c - 1/4 = ((10+s.e)*s.seed.gap - (s.a.μ-1))*edge) :=
      .of_forall (by intro; unfold a; rw [c_eq, add_sub_cancel_left]; rfl)
    have b : Ev (0 ≤ s.e ∧ s.e ≤ 1) := s.nominal.mono fun h => h.span
    have g : Ev (0 < s.seed.gap ∧ s.seed.gap ≤ s.η) :=
      s.nominal.mono fun h => ⟨h.ticks.gap_pos, h.gap⟩
    aprice [e, b, g, dm]
  have eq : Ev (s.d = s.m * s.r) := s.A.d_eq
  have hd : s.d ≺ 1 := by aprice [s.small, eq, h]
  exact ((s.near hd).chain
    ⟨_, by aprice [s.tiny, s.A.inv_bound],
      s.pilot_close s.A.straight (s.range_eye (by aprice [hd]))⟩).chain
    ⟨_, s.tiny, s.A.inner_compare dm dc⟩

/-! ## Pilot Ricci -/

private theorem det_open {g p : Hy M4} (hg : ‖g‖ ≲ 1)
    (hd : 1 ≲ g.det) (hp : ‖p-g‖ ≺ 1) :
    Ev (p.det ≠ 0) := by
  obtain ⟨C, _, hg⟩ := hg
  obtain ⟨D, _, hd⟩ := hd
  have det : Continuous (fun x : M4 => x.det) := continuous_id.matrix_det
  have hs := (isCompact_closedBall (0 : M4) C).inter_right
    (isClosed_le (continuous_const (y := |(1:ℝ)|))
      ((continuous_const (y := D)).mul det.abs))
  obtain ⟨δ, hδ, h⟩ := hs.exists_thickening_subset_open
    (isOpen_ne_fun det (continuous_const (y := 0))) (by
      rintro x ⟨_, hx⟩ e
      change |(1:ℝ)| ≤ D * |x.det| at hx
      norm_num [e] at hx)
  have e : Ev (‖p-g‖ < δ) := by aprice [hδ, hp]
  filter_upwards [hg, hd, e] with i hi he hp
  exact h (Metric.mem_thickening_iff.mpr ⟨g,
    ⟨by simpa [Metric.mem_closedBall] using hi, he⟩, by rwa [dist_eq_norm]⟩)

theorem pilot_det (h : s.Range s.a.straight) :
    Ev ((s.pilot s.y).det ≠ 0) := by
  refine det_open (s.A.straight.schwarz s.A.allowed).value_norm ?_
    ((s.pilot_close s.A.straight h).value_norm.trans_strict (by aprice [s.tiny, s.A.inv_bound]))
  have hh := s.A.straight.low
  have hl := s.A.straight.lapse s.A.allowed
  have hv : Ev (1/2 ≤ s.A.a.straight.V s.A.r) :=
    (s.A.setup.and s.A.zone).mono fun h => (h.1.sharp h.2.1).2
  have e := (s.A.radius_pos.mono fun h =>
    Polar.det (-(s.A.a.straight.lapse s.A.a.μ s.A.r))
      ((s.A.a.straight.V s.A.r)^2 * (s.A.a.straight.lapse s.A.a.μ s.A.r)⁻¹)
      ((s.A.a.straight.H s.A.r)^2) h.ne')
  unfold Profile.schwarz
  aprice [hh, hl, hv, e]

theorem pilot_ricci [EE.Theory] (h : s.Range s.a.straight) :
    (s.atOrder 1).Test (s.m ^ 50) (ricci s.pilot) := by
  have here : Ev (s.a.straight.Here s.y) :=
    s.A.radius_pos.mono fun h => Profile.straight_here _ h.ne'
  have met : Ev (IsChartAt s.a.straight.act s.y ∧ IsMetricAt s.u (s.a.straight.act s.y)) := by
    filter_upwards [s.pilot_det h, here, s.air] with i hd hh hu
    exact hh.metric hd hu.smooth hu.symm
  have p := (s.atOrder 1).straight
  have u : (s.atOrder 1).Test (s.m ^ 100)
      (fun y => ricci s.u (s.a.straight.act y)) := by
    apply p.sample
    · filter_upwards [s.stationary] with i hi
      exact fun _ _ => ricci_sp hi
    · filter_upwards [s.air, h] with i hu hr
      exact hu.ricci _ hr
    · filter_upwards [met] with i hm
      exact ((niceM_real.mp hm.2.nice_ricci).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  refine ((p.cong u).mono (by aprice [s.small])).congr ?_
  filter_upwards [here, met] with i hi hm
  exact hi.ricci_germ hm.1 hm.2

end Site

/-! ## Applying the shape criterion -/

structure Specimen where
  s : Seed ℝ
  e : ℝ
  data : Data
  p : Params

namespace Specimen

variable (w : Specimen)

/-- Force the mass of the internal sample to be the geometric one. -/
def d : Data := { w.data with m := w.s.m }

def Ok (C η : ℝ) : Prop :=
  Nominal C η w.s w.e ∧ Close w.s w.e w.d w.p

end Specimen

structure Scan where
  C : ℝ
  η : Hy ℝ
  tiny : η ≺ 1
  w : Hy Specimen
  ok : Ev (w.Ok C η)
  u : Hy (X4 → M4)
  air : Ev (w.s.Air C η u)

namespace Scan

variable (b : Scan)

abbrev d : Hy Data := b.w.d
abbrev m : Hy ℝ := b.d.m
abbrev a : Hy Rim := rim b.w.s.toTicks b.w.e

theorem pos : Ev (0 < b.m) := b.ok.mono fun h => h.1.ticks.m_pos

theorem small : b.m ≺ 1 := by
  have h : Ev (b.m ≤ b.η) := b.ok.mono fun h => h.1.scale
  aprice [b.pos, h, b.tiny]

variable {x : Hy X3}

abbrev view (h : Ev (x ∈ shell b.m)) : Site where
  seed := b.w.s
  e := b.w.e
  C := b.C
  η := b.η
  u := b.u
  tiny := b.tiny
  nominal := b.ok.mono fun h => h.1
  air := b.air
  y := b.d.pt b.w.p x
  zone := by
    filter_upwards [h, b.pos] with i hi hm
    rw [Data.pt, srad, sp_tx]
    exact (shell_iff hm x).mp hi

abbrev g : Hy (X4 → M4) := b.d.atAngle b.d.gBar b.w.p.2

variable (h : Ev (x ∈ shell b.m))

theorem size : R x ≐ (b.view h).r := by
  have u := (b.view h).A.regular_size
  change R (sp (b.d.pt b.w.p x)) ≐ (b.view h).r at u
  simpa only [Data.pt, sp_tx] using u

theorem tolerance :
    (b.view h).A.Test (b.m^4) (fun y => b.g y - (b.view h).temp y) := by
  refine ⟨JetAt.of_bound (.refl _) ?_⟩
  filter_upwards [b.ok, h] with i hi hx
  have t := hi.2.tolerance x hx
  refine ⟨?_, t.2⟩
  apply ContDiffAt.comp _ _ (field_cd ..).contDiffAt
  rw [field_zero]
  exact t.1.of_le (WithTop.coe_le_coe.mpr le_top)

theorem model (f : Hy (X4 → M4))
    (hf : (b.view h).Matches (b.view h).temp f) :
    ann b.m 2 (b.g - f) (b.d.pt b.w.p x) ≺ 1 := by
  have t : (b.view h).Matches b.g (b.view h).temp :=
    ⟨_, by aprice [b.small], b.tolerance h⟩
  obtain ⟨w, hw, a⟩ := t.chain hf
  exact a.ann.trans_strict hw

theorem compare (he : Ev (x ∈ eye b.m)) :
    (b.view h).Range b.a.straight := by
  apply (b.view h).range_eye
  filter_upwards [he] with i hi
  change b.m * srad (b.d.pt b.w.p x) ≤ 1/2
  rw [Data.pt, srad, sp_tx]
  exact hi.2

theorem ash (he : Ev (x ∈ eye b.m)) : Ev (x ∈ shell b.m) :=
  (b.pos.and he).mono fun h => eye_shell h.1 h.2

abbrev pilot : Hy (X4 → M4) := b.a.straight.carry b.u

include h in
theorem near (he : Ev (x ∈ eye b.m)) :
    ann b.m 2 (b.g - b.pilot) (b.d.pt b.w.p x) ≲ (b.m * R x)^2 := by
  have d := (b.view h).near_eye (b.compare h he)
  have eq : Ev ((b.view h).d = b.m * (b.view h).r) := .of_forall rfl
  have e : b.m^4 ≲ (b.view h).d^2 := by
    have t : Ev (1 ≤ (b.view h).r) := (b.view h).A.radius_lower
    aprice [eq, t, b.small]
  exact (((b.tolerance h).mono e).chain d).ann.trans (by aprice [eq, b.size h])

theorem pilot_ok [EE.Theory] : Pilot b.d b.w.p b.pilot b.a.μ where
  mass := by
    have g : Ev (0.999 ≤ b.a.μ ∧ b.a.μ ≤ 1.001) :=
      b.ok.mono fun h => h.1.ticks.mass_mem
    aprice [g]
  stationary := b.air.mono fun h y => Profile.carry_sp _ h.stationary (sp_tx ..).symm
  regular := b.air.mono fun h _ hy =>
    (Profile.straight_here _ (edge_pos.trans_le hy.1).ne').regular h.smooth h.symm
  decay _ he := by
    have h := b.ash he
    exact ((b.view h).decay (b.compare h he)).ann.trans (by aprice [b.size h])
  near _ he := b.near (b.ash he) he
  ricci _ he := ((b.view (b.ash he)).pilot_ricci (b.compare _ he)).ann

theorem shape [EE.Theory] : Shape b.d b.w.p where
  mass := b.pos
  time := b.ok.mono fun h => h.2.time
  tiny := b.small
  regular := b.ok.mono fun h => h.2.regular
  inner _ hx h := b.model hx _ ((b.view hx).inner ((b.size hx).2.trans h))
  outer _ hx h := b.model hx _ ((b.view hx).outer (h.trans_bound (b.size hx).1))
  pilot := ⟨_, _, b.pilot_ok⟩

end Scan

/-! ## Sample semantics

Soundness is invariant under eventual equality of the real data.
The quantifiers of `Fast` and `Columns` are over fixed types, so it suffices
to prove invariance at the leaves (scalar comparisons and internal predicates).
-/

section

private theorem bound_eq {x y z w : Hy ℝ} (h : Ev (x=z ∧ y=w)) :
    (x ≲ y) ↔ (z ≲ w) :=
  ⟨fun g => g.congr h.left h.right,
   fun g => g.congr (h.mono fun h => h.1.symm) (h.mono fun h => h.2.symm)⟩

private theorem strict_eq {x y z w : Hy ℝ} (h : Ev (x=z ∧ y=w)) :
    (x ≺ y) ↔ (z ≺ w) :=
  not_congr (bound_eq (h.mono fun h => ⟨h.2, h.1⟩))

private theorem ev_eq {p q : Hy Prop} (h : Ev (p ↔ q)) :
    Ev p ↔ Ev q :=
  ⟨fun g => (h.and g).mono fun h => h.1.mp h.2, fun g => (h.and g).mono fun h => h.1.mpr h.2⟩

local macro "slide_eq " h:ident : tactic => `(tactic|
  (repeat' with_reducible
     first | apply bound_eq | apply strict_eq | apply ev_eq
           | apply and_congr | apply imp_congr
           | (apply exists_congr; intro)
           | (apply forall_congr'; intro)
   all_goals
     refine $h:ident |>.mono ?_
     intro _ e
     dsimp +instances -failIfUnchanged only
     try rw [e]
     all_goals first | exact ⟨rfl, rfl⟩ | exact Iff.rfl))

variable {s t : Hy Sample}

private theorem fast_eq (e : Ev (s=t)) :
    Fast s.a ↔ Fast t.a := by
  unfold Fast
  slide_eq e

-- Keep the adjoint term bundled pointwise under the binder (also in instances).

private def restTerm {m : ℝ} (a : Forms m) (v : Y m) (h : H m) := ‖a.1 v + adj a.2 h‖

open scoped InnerProductSpace in
private theorem rest_eq {m : Hy ℝ} (a : Family (Forms m)) (v : Family (Y m)) (h : Family (H m)) :
    AtRest a v h ↔
    (restTerm a v h ≲ m) ∧ (‖a.2 v‖ ≲ m) ∧ (⟪a.1 v, v⟫_ℝ + 2 * ⟪a.2 v, h⟫_ℝ ≲ m^2) :=
  Iff.rfl

private theorem columns_eq (e : Ev (s=t)) :
    Columns s.a s.velocity s.gaugeMap ↔ Columns t.a t.velocity t.gaugeMap := by
  simp only [Columns, rest_eq]
  slide_eq e

theorem sound_congr (e : Ev (s=t))
    (h : SoundSlice s.a s.velocity s.gaugeMap) :
    SoundSlice t.a t.velocity t.gaugeMap := by
  refine ⟨Iff.mp ?_ h.norm_a, Iff.mp ?_ h.norm_a',
    Iff.mp ?_ h.symm, Iff.mp ?_ h.symm',
    Iff.mp ?_ h.weak, Iff.mp ?_ h.test, Iff.mp ?_ h.linear, Iff.mp ?_ h.strong,
    (fast_eq e).mp h.fast, (columns_eq e).mp h.columns⟩
  all_goals slide_eq e

end

/-! ## Calibration -/

variable [EE.Theory] {C : ℝ} {η : Hy ℝ} {o : Ops}

theorem specimen_shape (tiny : η ≺ 1) (w : Hy Specimen)
    (hw : Ev (w.Ok C η)) :
    Shape w.d w.p := by
  obtain ⟨u, hu⟩ := ev_exists.mp (show Ev (w.s.air C η) from hw.mono fun h => h.1.air)
  exact (Scan.mk C η tiny w hw u hu).shape

theorem uniform [Seal] (ho : Valid o) (C : ℝ) (tiny : η ≺ 1) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ Ev (Calibrated o C η D K) := by
  have frame : Ev (∀ s e, Nominal C η s e → (rim s.toTicks e).Frame) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun e => ev_imp.mpr fun h => ?_
    have t : Ev (0 < s.m ∧ s.m ≤ η) := h.mono fun h => ⟨h.ticks.m_pos, h.scale⟩
    exact Probe.frame _ (h.mono fun h => rim_setup h.ticks h.span)
      (show s.m ≺ 1 by aprice [tiny, t])
  have neat : Ev (∀ w : Specimen, w.Ok C η → o.neat w.d w.p) :=
    ev_forall.mpr fun w => ev_imp.mpr fun h => (ho.sound (specimen_shape tiny w h)).1
  obtain ⟨D, K, hD, hK, stable⟩ := Seal.uniform
    (fun s => ∃ w : Specimen, w.Ok C η ∧ o.sample w.d w.p = s) (by
      intro s hs
      obtain ⟨w, h⟩ := ev_exists.mp hs
      have hw := specimen_shape tiny w h.left
      have e : Ev (w.d.m = s.m) := h.right.mono fun h => congrArg Sample.m h
      exact ⟨by aprice [e, hw.mass], by aprice [e, hw.tiny],
        sound_congr h.right (ho.sound hw).2⟩)
  refine ⟨D, K, hD, hK, ?_⟩
  filter_upwards [frame, neat, stable] with i f g h s e hs
  refine ⟨f _ _ hs, fun d p hd => ?_⟩
  let w : Specimen := ⟨s, e, d, p⟩
  have eq : w.d = d := by simp [w, Specimen.d, ← hd.mass]
  have hw : w.Ok C η := ⟨hs, by rw [eq]; exact hd⟩
  rw [← eq]
  exact ⟨g w hw, h _ ⟨w, hw, rfl⟩⟩

theorem exists_calibrated [Seal] (ho : Valid o) (C : ℝ) :
    ∃ η D K : ℝ, 0 < η ∧ 0 < D ∧ 0 < K ∧ Calibrated o C η D K := by
  obtain ⟨n, hn, hu⟩ := Budget.base.proper'
  rw [← Budget.base.bound_one, Budget.bound_base] at hu
  obtain ⟨D, K, hD, hK, h⟩ := uniform ho C (η := n⁻¹) (by aprice [hu])
  obtain ⟨i, hi, he⟩ := Eventually.exists (hn.and h)
  exact ⟨(@n i)⁻¹, D, K, inv_pos.mpr hi, hD, hK, he⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
