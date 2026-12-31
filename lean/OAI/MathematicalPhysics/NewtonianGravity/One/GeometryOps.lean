module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Query
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
public import OAI.MathematicalPhysics.NewtonianGravity.One.Outer
public import OAI.MathematicalPhysics.NewtonianGravity.BasisLeg
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.Mismatch

/-!
# Using the geometry interface

Shape pivot criterion (`fit`), convenient bounds from `Layouts`,
and identities for group transforms.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter Set
open scoped RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

namespace Layout

variable {α β : Type*} {u : Ultrafilter α}

lemma limit_finite [Finite β] (u : Ultrafilter α) (x : α → β) :
    ∃ b, ∀ᶠ a in u, x a = b := by
  have e : ∀ᶠ a in u, ∃ b, x a = b := Eventually.of_forall fun _ => ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp e.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩

lemma limit_in [TopologicalSpace β] {K : Set β} {x : α → β}
    (k : IsCompact K) (h : ∀ᶠ a in u, x a ∈ K) :
    ∃ b ∈ K, Tendsto x u (𝓝 b) :=
  (isCompact_iff_ultrafilter_le_nhds.mp k) (u.map x)
    (le_principal_iff.mpr h)

end Layout

lemma finrank_shape {p d : ℕ} (hp : 2 ≤ p) (hd : d = 2 ∨ d = 3) :
    Module.finrank ℝ (Shape p d) = shapeDim p d := by
  rw [shapeDim, ← Gauge.shape_balance hp hd]
  omega

namespace Problem
variable {P : Problem}

lemma Query.relief_pos (q : P.Query) : 0 < q.relief :=
  inv_pos.mpr (Real.sqrt_pos.mpr q.u_pos)

lemma Query.relief_le (q : P.Query) : q.relief ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr q.one_le_u)

lemma Query.Exact.cap {q : P.Query} (h : q.Exact) (s : Side) :
    Layout.Capped P.t P.m (P.layoutCap q.k) q.site q.y (q.vel s) (q.ownTime s) (q.ownWind s) := by
  simpa only [Gr.gb_act, Gr.gb_sigma, Gr.gb_Q, one_apply_eq_self, one_smul,
    Gr.gb_timeFactor, Gr.gb_zeta, one_mul] using h.capped s _ (Gr.gb_mem_box _)

variable (P)

lemma relief_unit : ModUnit P.queries Query.u Query.relief := by
  constructor
  · refine ModLe.of_bound (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg q.relief_pos.le, norm_one]
    exact q.relief_le
  · refine ⟨1, Eventually.of_forall fun q => ?_⟩
    rw [norm_one, Real.norm_of_nonneg q.relief_pos.le, pow_one, Query.relief, ← div_eq_mul_inv]
    apply (one_le_div (Real.sqrt_pos.mpr q.u_pos)).mpr
    exact (Real.sqrt_le_left q.u_pos.le |>.mpr
        (le_self_pow₀ q.one_le_u (by decide))).trans
      ((le_abs_self _).trans (abs_le_scaleBar _))

lemma gain_compact : InCompact P.queries Query.o Query.gain {g | Gain.Pos g} := by
  refine ⟨fun o => Set.range (P.stepGain o.k), fun o => ⟨(Set.finite_range _).isCompact, ?_⟩,
    Eventually.of_forall fun q => ⟨_, (q.step_eq (edge q.i)).symm⟩⟩
  rintro _ ⟨⟨(_ | _), i⟩, rfl⟩
  · exact (P.theme o.k).gain_pos i
  · exact ⟨inv_pos.mpr ((P.theme o.k).gain_pos i).1, inv_pos.mpr ((P.theme o.k).gain_pos i).2⟩

variable {P}

private lemma unit_of_interval {C : ℝ} (hC : 0 < C) {x : ℝ} (hx : x ∈ Icc C⁻¹ C) :
    ‖x‖ ≤ C ∧ 1 ≤ C * ‖x‖ := by
  rw [Real.norm_of_nonneg ((inv_pos.mpr hC).le.trans hx.1)]
  exact ⟨hx.2, (inv_le_iff_one_le_mul₀' hC).mp hx.1⟩

namespace Layouts
variable (h : P.Layouts)
include h

lemma y_bound : OuterBound P.queries Query.o Query.y :=
  ⟨fun o => P.layoutCap o.k, h.exact.mono fun _ he => (he.cap .future).norm⟩

lemma ownTime_unit (s : Side) : OuterUnit P.queries Query.o (fun q => q.ownTime s) :=
  ⟨fun o => P.layoutCap o.k, h.exact.mono fun _ he =>
    unit_of_interval (P.layoutCap_pos _) (he.cap s).time⟩

lemma ownWind_unit (s : Side) : OuterUnit P.queries Query.o (fun q => q.ownWind s) :=
  ⟨fun o => P.layoutCap o.k, h.exact.mono fun _ he =>
    unit_of_interval (P.layoutCap_pos _) (he.cap s).wind⟩

lemma time_unit : OuterUnit P.queries Query.o Query.time := h.ownTime_unit .future

lemma ω_unit : OuterUnit P.queries Query.o Query.ω := h.ownWind_unit .future

lemma vel_unit (s : Side) : OuterUnit P.queries Query.o (fun q => q.vel s) :=
  ⟨fun o => P.layoutCap o.k, h.exact.mono fun _ he =>
    ⟨(he.cap s).vel.2,
      (inv_le_iff_one_le_mul₀' (P.layoutCap_pos _)).mp (he.cap s).vel.1⟩⟩

open Gauge

/-- Shape chart criterion, even at the row-spread scale. -/
lemma fit_u : Fit P.queries Query.u Query.y := by
  obtain ⟨C, hc⟩ := h.clear
  have hu := h.y_bound.moderate P.above_u
  have hg (i) : Moderate P.queries Query.u (fun q => gapL i q.y) :=
    (Moderate.const _).clm_apply hu
  refine ⟨P.hp, P.D.hd, ⟨hu, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h.exact.mono fun _ he => he.angular⟩
  · exact (((Moderate.const wedge).clm_apply (hg 0)).clm_apply (hg 1)).norm
  · refine P.relief_unit.2.trans (.of_bound (hc.mono ?_))
    intro q hq
    rw [Real.norm_of_nonneg q.relief_pos.le]
    exact hq.rank.trans (le_abs_self _)
  · refine ((hg 0).norm.mul ((Moderate.const (momL 0)).clm_apply hu).norm).of_le ?_
    exact Eventually.of_forall fun q => norm_inner_le_norm ..
  · refine ⟨1, ?_⟩
    filter_upwards [hc, P.above_u (fun o => C o.k)] with q hq hC
    have hp : 0 < P.D.p := Nat.lt_trans (by decide) P.hp
    rw [pow_one, norm_one, pivot, gapL, dite_eq_left hp, momL, dite_eq_left hp, Real.norm_eq_abs]
    refine le_trans ((inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hq.one)).mp
      (hq.pivot ⟨0, hp⟩)) ?_
    exact mul_le_mul_of_nonneg_right
      (hC.le.trans ((le_abs_self _).trans (abs_le_scaleBar _))) (abs_nonneg _)

lemma fit : Fit P.queries Query.a Query.y := h.fit_u.scale P.sep_u_a.subscale

lemma regular_pointwise :
    ∀ᶠ q in P.queries, ∀ g ∈ Gr.box P.D.d,
      q.leg.Regular P.sep 0 (g.timeFactor * q.time) (g.act q.y) :=
  let ⟨_, _, hk, hr⟩ := h.regular
  hr.mono fun _ hq _ hg => hk _ _ _ (hq _ hg)

/-- Thus we get regularity at limits along fibers.
This supports the use of analytic operations (such as the winding
solve) on the transformed data. -/
lemma regular_limit {α : Type*} {l : Filter α} {q : α → P.Query}
    (hq : Tendsto q l P.queries) {g : α → Gr P.D.d}
    (hg : ∀ᶠ i in l, g i ∈ Gr.box P.D.d) :
    ∀ᶠ p in fibers l (fun i => (q i).o), ∃ (e : Leg P.D.p) (t : ℝ) (y : Y P.D.Ext P.D.d),
      (∀ᶠ i in p.2, (q i).leg = e) ∧
      Tendsto (fun i => (g i).timeFactor * (q i).time) p.2 (𝓝 t) ∧
      Tendsto (fun i => (g i).act (q i).y) p.2 (𝓝 y) ∧
      e.Regular P.sep 0 t y := by
  obtain ⟨K, hk, hr, hs⟩ := h.regular
  let z (i) := ((g i).timeFactor * (q i).time, (g i).act (q i).y)
  have he : ∀ᶠ p in fibers l (fun i => (q i).o),
      ∀ᶠ i in p.2, z i ∈ K p.1.k (q i).leg :=
    (transfer_design (o := fun i => (q i).o) (P := fun o i => z i ∈ K o.k (q i).leg)).mpr
      (((hq.eventually hs).and hg).mono fun _ hi => hi.1 _ hi.2)
  filter_upwards [he] with p hp
  obtain ⟨e, he'⟩ := Layout.limit_finite p.2 fun i => (q i).leg
  have hK : ∀ᶠ i in p.2, z i ∈ K p.1.k e := (hp.and he').mono fun _ hi => hi.2 ▸ hi.1
  obtain ⟨x, hx, hz⟩ := Layout.limit_in (hk _ _) hK
  exact ⟨e, x.1, x.2, he', hz.fst_nhds, hz.snd_nhds, hr _ _ _ hx⟩

end Layouts
end Problem

/-! ### Group-transformed transfers -/

lemma Gr.Positive.rescale {d} {g : Gr d} (hg : g.Positive) (t : ℝ) :
    Gain.Rescale g.lengthFactor g.sigma t (g.timeFactor * t) := by
  refine ⟨hg.lengthFactor, hg.sigma, ?_⟩
  rw [mul_right_comm, Gr.timeFactor, Gr.lengthFactor, pow_succ, ← div_div,
    div_mul_cancel₀ _ hg.sigma.ne']

namespace Leg

variable {p d : ℕ} (l : Leg p)
variable {g : Gr d}

lemma endV_gr (hg : g.Positive) (t : ℝ) (y : Y (Fin p) d) :
    l.endV (g.timeFactor * t) (g.act y) = g.sigma • g.Q (l.endV t y) := by
  rw [Gr.act_apply, endV_act, endV_scale _ (hg.rescale t), map_smul]

lemma splitV_gr (m : Mass (SplitIx p)) (hg : g.Positive) (t : ℝ) (y : Y (Fin p) d) :
    l.splitV m (g.timeFactor * t) (g.act y) = g.sigma • g.Q (l.splitV m t y) := by
  rw [Gr.act_apply, splitV_act, splitV_scale _ _ (hg.rescale t), map_smul]

variable {m : Mass (SplitIx p)}

lemma step_gr (hm : m.Pos) (hg : g.Positive) (k : Gain) (t : ℝ) (y : Y (Fin p) d) :
    l.step m k (g.timeFactor * t) (g.act y) = g.act (l.step m k t y) := by
  rw [Gr.act_apply, step_act _ hm, step_scale _ hm (hg.rescale t), Gr.act_apply]

lemma winding_gr (hd : d = 2 ∨ d = 3) (hm : m.Pos) (hg : g.Positive)
    (k : ℝ) (t : ℝ) (y : Y (Fin p) d) :
    l.winding m k 0 (g.timeFactor * t) (g.act y) = g.zeta * l.winding m k 0 t y := by
  rw [Gr.act_apply, winding_act _ hm (g.isRot_Q hd).isOrth.norm_map]
  have h := l.winding_scale hm (k := k) (e := 0) (hg.rescale t) y
  rwa [mul_zero, Gr.lengthFactor, div_mul_cancel₀ _ (pow_ne_zero _ hg.sigma.ne')] at h

end Leg

namespace Problem

lemma sepMass_pos (P : Problem) : P.sep.Pos := P.t.sep_pos P.m_pos

namespace Query

variable {P : Problem} (q : P.Query) {g : Gr P.D.d}

lemma splitV_gr (hg : g.Positive) :
    q.leg.splitV P.sep (g.timeFactor * q.time) (g.act q.y) =
      g.sigma • g.Q (q.vel .future) :=
  q.leg.splitV_gr P.sep hg q.time q.y

lemma winding_gr (hg : g.Positive) :
    q.leg.winding P.sep P.κ 0 (g.timeFactor * q.time) (g.act q.y) =
      g.zeta * q.ω :=
  q.leg.winding_gr P.D.hd P.sepMass_pos hg P.κ q.time q.y

namespace Exact

variable {q} (h : q.Exact)
include h

lemma endV :
    q.leg.endV q.time q.y = q.gain.2 • q.next.vel .past := by
  rw [vel, next_prev, smul_smul, mul_inv_cancel₀ h.gain_pos.2.ne', one_smul]

lemma endV_gr (hg : g.Positive) :
    q.leg.endV (g.timeFactor * q.time) (g.act q.y) =
      (q.gain.2 * g.sigma) • g.Q (q.next.vel .past) := by
  rw [q.leg.endV_gr hg, h.endV, map_smul, smul_smul, mul_comm]

lemma step_gr (hg : g.Positive) :
    q.leg.step P.sep q.gain (g.timeFactor * q.time) (g.act q.y) =
      g.act q.next.y := by
  rw [q.leg.step_gr P.sepMass_pos hg, h.step]

lemma transfer_gr (hg : g.Positive) :
    q.leg.transfer P.sep (g.timeFactor * q.time) (g.act q.y) =
      Y.scale q.gain.1 q.gain.2 (g.act q.next.y) := by
  rw [← h.step_gr hg, Leg.step_apply, Y.scale_scale,
      mul_inv_cancel₀ h.gain_pos.1.ne', mul_inv_cancel₀ h.gain_pos.2.ne',
      Y.scale_same, one_smul]

end Exact
end Query
end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
