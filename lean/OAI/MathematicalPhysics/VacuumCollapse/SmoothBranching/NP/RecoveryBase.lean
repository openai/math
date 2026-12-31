module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.TailCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalBarrier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc

/-!
# The cap used for recovery

Geometry of the cap K with wall and slice controlled by levels of F;
point testing in the bulk and in the tail; and stability of temporal
conditions and energy cutoffs.

Recovery-in estimates verify the guard through spatial infinity.
Once we further know parallelism, we obtain:
* `close_I`, `close_tailI`: estimates for the parallel section. For
  the tail we integrate from scri in boosted variables; equality on
  scri is important here to preserve decay.
* `positive_K`: the conformal factor sign throughout the interior.
* `end_barrier`: a temporal barrier in the end, to prevent the escape
  of causal curves there.
All arguments use estimates of absolute order with infinitesimal perturbation.
The unperturbed geometry is fixed, so ordinary limited-loss constants suffice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open Cone.Extensions SmoothBranching.Extensions Ultra.Extensions

open _root_.Set _root_.Filter _root_.Matrix Cartan Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Cap geometry -/

namespace Rig.Good

variable {r : Rig} (hr : r.Good) {z : V 4}
include hr

lemma time_K (hz : z ∈ r.K) : z 0 < topTime := hr.time_lt _ (hr.sub hz)

lemma scri_or_inside (hz : z ∈ r.K) : z ∈ scri ∨ z ∈ inside :=
  (eq_or_lt_of_le (hr.upper hz)).imp (fun h => ⟨h, hr.time_K hz⟩) (fun h => ⟨h, hr.time_K hz⟩)

lemma le_F (hz : z ∈ r.K) : -r.wall ≤ r.F z :=
  ((hr.local_iff z hz).self_of_nhds.mp hz).2

lemma cone_in_K (hz : z ∈ r.K) (hf : -r.wall < r.F z) : ∀ᶠ x in 𝓝 z, x ∈ cone → x ∈ r.K := by
  filter_upwards [hr.local_iff z hz,
    (hr.cd_F z (hr.sub hz)).continuousAt.eventually (lt_mem_nhds hf)]
    with x hx hf hc using hx.mpr ⟨hc, hf.le⟩

private lemma df_wall (hz : z ∈ r.K) (hf : -r.wall = r.F z) :
    fderiv ℝ r.F z ≠ 0 := by
  have hp := hr.temporal z hz (hf ▸ (neg_nonpos.mpr hr.wall_pos.le))
  intro he
  apply (hr.sliced z (hr.sub hz)).good.temporal_ne_zero hp
  ext i
  simp [pd, he]

omit hr in
private lemma vertical (z : V 4) :
    Tendsto (fun t => tx t (sp z)) (𝓝 (z 0)) (𝓝 z) := by
  simpa only [tx_sp] using (continuous_id'.tx (continuous_const (y := sp z))).tendsto (z 0)

lemma interior_iff :
    z ∈ interior r.K ↔ z ∈ r.K ∧ z ∈ inside ∧ -r.wall < r.F z := by
  constructor
  · intro hz
    have hm := interior_subset hz
    refine ⟨hm, ⟨?_, hr.time_K hm⟩, (hr.le_F hm).lt_of_ne fun he => hr.df_wall hm he ?_⟩
    · have hk := ((vertical z).mono_left (nhdsWithin_le_nhds (s := Iio (z 0))))
        (mem_interior_iff_mem_nhds.mp hz)
      obtain ⟨t, ht, hk⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin hk)
      rw [← sp_tx t (sp z)]
      exact lt_of_le_of_lt (hr.upper hk) ht
    · apply IsLocalMin.fderiv_eq_zero
      filter_upwards [mem_interior_iff_mem_nhds.mp hz] with x hx using he ▸ hr.le_F hx
  · rintro ⟨hm, hi, hp⟩
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hr.cone_in_K hm hp, (isOpen_lt (continuous_rad.comp continuous_sp)
      (continuous_apply 0)).mem_nhds hi.1] with x hx hi using hx hi.le

lemma scri_lt (hz : z ∈ scri) : -r.wall < r.F z :=
  (neg_neg_of_pos hr.wall_pos).trans (hr.F_pos z hz)

lemma scri_interior (hz : z ∈ scri) :
    ∀ᶠ x in 𝓝 z, x ∈ inside → x ∈ interior r.K := by
  have hm := hr.lower hz
  filter_upwards [hr.cone_in_K hm (hr.scri_lt hz),
    (hr.cd_F z (hr.sub hm)).continuousAt.eventually (lt_mem_nhds (hr.scri_lt hz))]
    with x hx hp hi using hr.interior_iff.mpr ⟨hx hi.1.le, hi, hp⟩

lemma σ_interior (x : V 3) : r.σ x ∈ interior r.K :=
  hr.interior_iff.mpr ⟨(hr.σ_mem x).1, hr.σ_inside _, by
    rw [(hr.σ_mem x).2]
    exact neg_neg_of_pos hr.wall_pos⟩

lemma dense_interior : r.K ⊆ closure (interior r.K) := by
  intro z hz
  rcases hr.scri_or_inside hz with hs | hi
  · rw [mem_closure_iff_frequently]
    apply (vertical z).mono_left (nhdsWithin_le_nhds (s := Ioi (z 0))) |>.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2),
      mem_nhdsWithin_of_mem_nhds ((vertical z).eventually (hr.scri_interior hs))]
      with t ht hb hi
    exact hi ⟨by rw [sp_tx, hs.1]; exact ht, hb⟩
  rcases (hr.le_F hz).lt_or_eq with hp | hp
  · exact subset_closure (hr.interior_iff.mpr ⟨hz, hi, hp⟩)
  rw [mem_closure_iff_frequently]
  intro he
  apply hr.df_wall hz hp
  apply IsLocalMax.fderiv_eq_zero
  filter_upwards [he, hr.local_iff z hz, (isOpen_lt (continuous_rad.comp continuous_sp)
    (continuous_apply 0)).mem_nhds hi.1] with x hn hx hi
  rw [← hp]
  by_contra! hf
  have hm := hx.mpr ⟨hi.le, hf.le⟩
  exact hn (hr.interior_iff.mpr ⟨hm, ⟨hi, hr.time_K hm⟩, hf⟩)

lemma pd_pos (hz : z ∈ scri) (hne : z ≠ 0) : 0 < pd 0 r.Ω0 z :=
  NP.pd_pos hz hne hr.zero
    ((hr.scri_interior hz).mono fun _ h hi => hr.positive _ ⟨interior_subset (h hi), hi⟩)
    ((cd_omegaOf (hr.cd_I0 z (hr.sub (hr.lower hz)))).differentiableAt (by simp))
    (hr.dΩ z hz hne)

lemma wall_small : r.wall < 0.4 := hr.wall_lt.trans (hr.a_lt.trans (by norm_num))

/-- Wall and time cutoffs give the guard cutoffs. -/
lemma cut {g : V 4 → Mat 4 4}
    (hs : ∀ x ∈ r.K, Sliced (g x))
    (ht : ∀ x ∈ r.K, r.F x ≤ 0 → (Cone.ofSlice (g x)).temporal (-grad r.F x)) :
    r.K ⊆ closure {z ∈ interior r.K | ∃ c, Cut r.K g c ∧ 0 < c z} := by
  refine hr.dense_interior.trans (closure_mono ?_)
  intro z hz
  refine ⟨hz, ?_⟩
  obtain ⟨hz, -, hp⟩ := hr.interior_iff.mp hz
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hr.wall_pos (neg_lt.mp hp))
  obtain ⟨hb, hz'⟩ := max_lt_iff.mp hb
  obtain ⟨T, hzT, hT⟩ := exists_between (hr.time_K hz)
  let W x := -1 - b⁻¹ * r.F x
  have hw {x} (hx : x ∈ r.K) : ContDiffAt ℝ 1 W x :=
    contDiffAt_const.sub (contDiffAt_const.mul ((hr.cd_F x (hr.sub hx)).of_le (by simp)))
  refine Cut.exists_level W T hr.upper ?_ ?_ hz hzT ?_
  · simp only [← and_assoc]
    have hc := hr.compact T hT
    exact hc.of_isClosed_subset (hc.isClosed.isClosed_le
      (fun _ hx => (hw hx.1).continuousAt.continuousWithinAt) continuousOn_const)
      (fun _ hx => hx.1)
  · intro x hx _ hxw
    have hf : -b ≤ r.F x := by
      simpa using (le_inv_mul_iff₀ hb).mp (sub_nonpos.mp hxw)
    refine ⟨hr.cone_in_K hx ((neg_lt_neg hb').trans_le hf), hw hx, ?_⟩
    intro hw' v hv hc
    have hf' : r.F x ≤ 0 := by
      simpa using (inv_mul_le_iff₀ hb).mp (show b⁻¹ * r.F x ≤ 0 by simpa [W] using hw')
    rw [fderiv_const_sub, fderiv_const_mul ((hr.cd_F x (hr.sub hx)).differentiableAt (by simp))]
    apply neg_nonneg.mpr
    apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hb).le
    rcases hc with hc | rfl
    · simpa [grad_dot] using (ht x hx hf').mono v ((hs x hx).causal_iff.mpr ⟨hc, hv⟩)
    · exact hr.slope _ hx hf'
  · simpa [W, lt_inv_mul_iff₀ hb] using neg_lt.mp hz'

end Rig.Good

/-! ## Testing at hyperpoints -/

variable {r : Rig}

/-- Return from scaled coordinates. -/
def Rig.ζ (r : Rig) (d : ℝ) (y : V 4) : V 4 := r.YZ (d • y)

lemma Rig.ζ_time (r : Rig) {d : ℝ} (hd : 0 < d) (y : V 4) :
    topTime - r.ζ d y 0 = d * gap y := by
  simp [ζ, late, gap_smul hd.le]

def Rig.tailI (r : Rig) (I : V 4 → V 6) (d : ℝ) (y : V 4) : V 6 :=
  boostI d (I (r.ζ d y))

variable {d : Hy ℝ} {y z : Hy (V 4)} {y₀ z₀ : V 4}

namespace Rig.Good

variable (hr : r.Good)
include hr

lemma exists_tailPoint (hz : Ev (z ∈ r.K)) (ht : Near (𝓝 topTime) (z 0)) :
    ∃ (d : Hy ℝ) (y : Hy (V 4)) (y₀ : V 4),
      TailPoint r d y y₀ ∧ Ev (gap y = 1) ∧ Ev (z = r.ζ d y) := by
  let d : Hy ℝ := topTime - z 0
  have hd : Ev (0 < d) := hz.mono fun h => sub_pos.mpr (hr.time_K h)
  have hn : Near (𝓝 0) d := by simpa only [sub_self] using (Near.const topTime).sub ht
  have : Ev (∃ y ∈ zone r.wall, gap y = 1 ∧ z = r.ζ d y) := by
    filter_upwards [hz, hd, hn.ev_lt (Near.const _) hr.cap_pos] with i h dpos dlt
    have hm : z ∈ r.YZ '' sector r.wall r.cap := by
      rw [← hr.K_tail]
      exact ⟨h, sub_le_comm.mp dlt.le⟩
    obtain ⟨u, hu, e⟩ := hm
    have he : gap u = d := by simp [d, ← e, late]
    refine ⟨d⁻¹ • u, smul_mem_zone (inv_pos.mpr dpos) hu.1, ?_, ?_⟩
    · rw [gap_smul (inv_pos.mpr dpos).le, he, inv_mul_cancel₀ dpos.ne']
    · rw [ζ, smul_inv_smul₀ dpos.ne', e]
  obtain ⟨y, hy⟩ := ev_exists.mp this
  rw [ev_and, ev_and] at hy
  obtain ⟨y₀, hy₀, near⟩ := exists_near_zone hr.wall_small hy.1
    (sameOrder_one_of_near_pos ((Near.const 1).congr (hy.2.1.mono fun h => h.symm)) one_pos)
  exact ⟨d, y, y₀, ⟨hd, near_zero_iff.mp hn, hy.1, hy₀, near⟩, hy.2⟩

/-- To test a condition anywhere on the cap, it suffices to test bulk and tail points. -/
lemma ev_K {P : Hy (V 4 → Prop)}
    (bulk : ∀ (z : Hy (V 4)) (z₀ : V 4), CapPoint r z z₀ → Ev (P z))
    (tail : ∀ (d : Hy ℝ) (y : Hy (V 4)) (y₀ : V 4), TailPoint r d y y₀ → Ev (P (r.ζ d y))) :
    Ev (∀ z ∈ r.K, P z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have hm : Ev (z 0 ∈ Icc 0 topTime) := hz.mono fun h =>
    ⟨(rad_nonneg _).trans (hr.upper h), (hr.time_K h).le⟩
  obtain ⟨t, ht, near⟩ := isCompact_Icc.exists_near hm
  rcases ht.2.lt_or_eq with h | rfl
  · obtain ⟨u, hu, hu'⟩ := exists_between h
    have : Ev (z ∈ r.K ∩ {z | z 0 ≤ u}) := by
      filter_upwards [hz, near.ev_lt (Near.const _) hu] with _ hz ht using ⟨hz, ht.le⟩
    obtain ⟨z₀, hz₀, hn⟩ := (hr.compact u hu').exists_near this
    exact bulk z z₀ ⟨hz, hz₀.1, hn⟩
  · obtain ⟨d, y, y₀, hy, -, he⟩ := hr.exists_tailPoint hz near
    filter_upwards [tail _ _ _ hy, he] with _ h e using e.symm ▸ h

end Rig.Good
namespace TailPoint

variable (p : TailPoint r d y y₀)
include p

lemma ne_sp : Ev (sp y ≠ 0) :=
  p.mem.mono fun h => mt rad_eq_zero.mpr h.1.ne'

lemma ne_sp₀ : sp y₀ ≠ 0 := mt rad_eq_zero.mpr p.shadow.1.ne'

variable (hr : r.Good)
include hr

lemma order_gap : gap y ≐ 1 :=
  sameOrder_gap_of_near_zone hr.wall_small p.shadow p.near

lemma zonePlus : Ev (y ∈ r.zonePlus) :=
  p.mem.mono fun h => hr.zone_subset (zone_mono hr.wall_lt.le h)

lemma in_sector : Ev (d • y ∈ sector r.wall r.cap) := by
  have hn := (near_zero_iff.mpr p.tiny).mul (p.near.map_nhds continuous_gap.continuousAt)
  rw [zero_mul] at hn
  filter_upwards [p.mem, p.pos, hn.ev_lt (Near.const _) hr.cap_pos] with _ hy hd hc
  exact ⟨smul_mem_zone hd hy, by simpa only [mem_ofPred, gap_smul hd.le] using hc.le⟩

lemma buffer : Ev (d • y ∈ r.buffer) :=
  (p.in_sector hr).mono fun h => hr.sector_subset (hr.sector_wall h)

lemma K : Ev (r.ζ d y ∈ r.K) :=
  (p.in_sector hr).mono fun h => hr.YZ_K h

lemma cd_YZ : Ev (ContDiffAt ℝ ∞ r.YZ (d • y)) :=
  (p.buffer hr).mono fun h => hr.cd_YZ _ h

lemma cd_ζ : Ev (ContDiffAt ℝ ∞ (r.ζ d) y) :=
  (p.cd_YZ hr).mono fun h => h.comp y (contDiffAt_id.const_smul _)

lemma scri_iff : Ev (r.ζ d y ∈ scri ↔ -rad (sp y) = y 0) := by
  filter_upwards [p.pos, p.buffer hr] with _ hd hy
  rw [Rig.ζ, hr.scri_YZ _ hy, sp_smul, rad_smul, abs_of_pos hd, ← mul_neg,
    Pi.smul_apply, smul_eq_mul, mul_right_inj' hd.ne']

lemma F : Ev ((fun w => r.F (r.ζ d w)) =ᶠ[𝓝 y] fun w => -ratioY w) := by
  filter_upwards [p.pos, p.buffer hr] with _ hd hy
  filter_upwards [(continuous_id'.const_smul (d : ℝ)).continuousAt
    (r.isOpen_buffer.mem_nhds hy)] with w hw
  rw [Rig.ζ, hr.F_YZ (d • w) hw, neg_div, ← ratioY_smul hd w]
  rfl

lemma inside_iff : Ev (r.ζ d y ∈ inside ↔ -rad (sp y) < y 0) := by
  filter_upwards [p.mem, p.K hr, p.scri_iff hr] with _ hy hz he
  constructor
  · intro hi
    exact hy.2.1.lt_of_ne fun e => hi.1.ne (he.mpr e).1
  · intro ht
    exact (hr.scri_or_inside hz).resolve_left (mt he.mp ht.ne)

/-- Off the cone and wall. -/
lemma interior (hm : -rad (sp y₀) < y₀ 0) (hp : y₀ 0 < r.wall * rad (sp y₀)) :
    Ev (r.ζ d y ∈ interior r.K) := by
  have hR := p.near.map_nhds (continuous_rad.comp continuous_sp).continuousAt
  filter_upwards [p.mem, p.K hr, p.inside_iff hr, p.F hr, hR.neg.ev_lt (p.near.apply 0) hm,
    (p.near.apply 0).ev_lt ((Near.const _).mul hR) hp] with _ hy hz hi hf hm hp
  refine hr.interior_iff.mpr ⟨hz, hi.mpr hm, ?_⟩
  rw [hf.eq_of_nhds, neg_lt_neg_iff]
  exact (div_lt_iff₀ hy.1).mpr hp

end TailPoint

/-! ## Stable perturbations -/

variable {ε : Hy ℝ}

section

variable {E H L : Type} [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup L]

lemma near_pert {v w : Hy H} {v₀ : H} (he : ε ≺ 1)
    (h : Near (𝓝 v₀) w) (hvw : ‖v - w‖ ≲ ε) : Near (𝓝 v₀) v :=
  h.trans_dist ((near_zero_iff.mpr (hvw.trans_strict he)).congr (.of_forall (dist_eq_norm' ..).symm))

variable [NormedSpace ℝ E] [NormedSpace ℝ H] [NormedSpace ℝ L]

/-- The hyperfunction limits to a given value, and has bounded jets at x. -/
structure JetShadow (f : Hy (E → H)) (x : Hy E) (v : H) : Prop where
  near : Near (𝓝 v) (f x)
  jet : AllJetAt .base 1 f x

/-- Stability under smooth operations: compare always to the (possibly
varying) reference, with the same infinitesimal error budget. -/
structure CloseJet (ε : Hy ℝ) (f f₀ : Hy (E → H)) (x : Hy E) (v : H) : Prop where
  tiny : ε ≺ 1
  refJet : JetShadow f₀ x v
  diff : AllJetAt .base ε (f - f₀) x

variable {f f₀ : Hy (E → H)} {x : Hy E} {v : H}

lemma JetShadow.of_std {f : E → H} {a : E}
    (hx : Near (𝓝 a) x) (hf : ContDiffAt ℝ ∞ f a) : JetShadow f x (f a) :=
  ⟨hx.map_nhds hf.continuousAt, AllJetAt.of_near hf hx⟩

namespace CloseJet

lemma refl (he : ε ≺ 1) (hf : JetShadow f x v) : CloseJet ε f f x v := by
  refine ⟨he, hf, ?_⟩
  simp only [sub_self]
  exact AllJetAt.zero

lemma close (h : CloseJet ε f f₀ x v) : ‖f x - f₀ x‖ ≲ ε :=
  Budget.bound_base.mp h.diff.val

lemma near (h : CloseJet ε f f₀ x v) : Near (𝓝 v) (f x) :=
  near_pert h.tiny h.refJet.near h.close

lemma shadow (h : CloseJet ε f f₀ x v) : JetShadow f x v :=
  ⟨h.near, ((h.diff.mono (Budget.bound_base.mpr h.tiny.bound)).add h.refJet.jet).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))⟩

lemma prodMk {g g₀ : Hy (E → L)} {w : L}
    (h : CloseJet ε f f₀ x v) (k : CloseJet ε g g₀ x w) :
    CloseJet ε (fun z => (f z, g z)) (fun z => (f₀ z, g₀ z)) x (v, w) :=
  ⟨h.tiny, ⟨h.refJet.near.prodMk k.refJet.near, h.refJet.jet.prodMk k.refJet.jet⟩,
    h.diff.prodMk k.diff⟩

lemma precomp {u : Hy L} {j : Hy (L → E)}
    (h : CloseJet ε f f₀ (j u) v) (hj : AllJetAt .base 1 j u) :
    CloseJet ε (f ∘ j) (f₀ ∘ j) u v :=
  ⟨h.tiny, ⟨h.refJet.near, hj.comp_left h.refJet.jet⟩, hj.comp_left h.diff⟩

lemma map [CompleteSpace L] {g : H → L}
    (h : CloseJet ε f f₀ x v) (hg : ContDiffAt ℝ ∞ g v) :
    CloseJet ε (fun z => g (f z)) (fun z => g (f₀ z)) x (g v) :=
  ⟨h.tiny, ⟨h.refJet.near.map_nhds hg.continuousAt,
    h.refJet.jet.comp_left (.of_near hg h.refJet.near)⟩,
    h.diff.comp_sub_of_near h.shadow.jet h.refJet.jet hg h.near h.refJet.near⟩

lemma congr {g g₀ : Hy (E → H)} (h : CloseJet ε f f₀ x v)
    (hg : Ev (g =ᶠ[𝓝 x] f)) (hg₀ : Ev (g₀ =ᶠ[𝓝 x] f₀)) :
    CloseJet ε g g₀ x v := by
  refine ⟨h.tiny, ⟨h.refJet.near.congr (hg₀.mono fun e => e.eq_of_nhds.symm),
    h.refJet.jet.congr hg₀⟩, h.diff.congr ?_⟩
  filter_upwards [hg, hg₀] with _ e e₀ using e.sub e₀

lemma with_fderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    (h : CloseJet ε f f₀ x v) :
    ∃ w, CloseJet ε (fderiv ℝ f) (fderiv ℝ f₀) x w := by
  have hr := h.refJet.jet.fderiv
  obtain ⟨C, -, hC⟩ := Budget.bound_base.mp hr.val
  simp only [abs_norm, abs_one, mul_one] at hC
  obtain ⟨w, hw⟩ := exists_near_of_norm_le hC
  refine ⟨w, h.tiny, ⟨hw, hr⟩, h.diff.fderiv.congr ?_⟩
  filter_upwards [(h.shadow.jet 1).cd, (h.refJet.jet 1).cd] with _ hf hf₀
  filter_upwards [hf.eventually (by simp), hf₀.eventually (by simp)] with _ hf hf₀
  exact (fderiv_sub (hf.differentiableAt (by simp)) (hf₀.differentiableAt (by simp))).symm

end CloseJet

end

/-! ## Reference fields and limits -/

lemma Rig.cd_flatI (r : Rig) (u : V 4) : ContDiffAt ℝ ∞ r.flatI u :=
  ((contDiffAt_const.bil contDiffAt_id contDiffAt_id).div_const 2).tx
    (contDiffAt_const.tx (contDiffAt_const.matrix_mulVec contDiffAt_id))

lemma Rig.flatI_top (r : Rig) (u : V 4) :
    r.flatI u 0 = (rad (sp u) ^ 2 - u 0 ^ 2) / 2 := by
  rw [flatI, tx_zero, bil_eta, rad_sq]
  ring

namespace Rig.Good

variable (hr : r.Good)
include hr

lemma flatI_Y (u : V 4) : pair (r.flatI u) (Y r.flat) = -1 := by
  rw [hr.flat_dual, pair_Y₀_right]
  rfl

lemma flatI_e (u : V 4) (i : Fin 4) :
    pair (r.flatI u) (e r.flat i) = (eta 4 *ᵥ u) i := by
  have hb := hr.flat_good.basis
  rw [hr.flat_dual] at hb
  have h₁ := hb.orth_y i
  have h₀ := hb.orth i
  rw [pair_Y₀_left] at h₁
  rw [pair_X_left] at h₀
  have hm : middle (r.flatI u) = coframe r.flat *ᵥ u :=
    by rw [flatI, middle, sp_tx, sp_tx]
  rw [Cartan.pair_comm, pair_slots, h₁, h₀, zero_mul, zero_mul, add_zero, zero_add, hm]
  conv => rhs; rw [← bil_single_left, ← hr.flat_metric, metric_eq hr.flat_good.sk, bil_pull,
    mulVec_single_one]
  rfl

lemma shadow_A0 (p : CapPoint r z z₀) : JetShadow r.A0 z (r.A0 z₀) :=
  .of_std p.near (hr.regular _ (hr.sub p.shadow)).cd

lemma shadow_I0 (p : CapPoint r z z₀) : JetShadow r.I0 z (r.I0 z₀) :=
  .of_std p.near (hr.cd_I0 _ (hr.sub p.shadow))

omit hr in
private lemma tiny_pow {b : ℝ} (hb : 0 < b) (hd : d ≺ 1) : d ^ b ≺ 1 :=
  near_zero_iff.mp ((near_zero_iff.mpr hd).tendsto.rpow_const_nhds_zero hb)

lemma shadow_tailA (p : TailPoint r d y y₀) :
    JetShadow (r.tailA r.A0 d) y r.flat := by
  have h : CloseJet (d ^ (0.8 : ℝ)) (r.tailA r.A0 d) (fun _ => r.flat) y r.flat :=
    ⟨tiny_pow (by norm_num) p.tiny, .of_std p.near contDiffAt_const,
      (hr.estimates _ _ p.pos p.tiny (p.zonePlus hr) (p.order_gap hr)).1⟩
  exact h.shadow

lemma shadow_tailI (p : TailPoint r d y y₀) :
    JetShadow (r.tailI r.I0 d) y (r.flatI y₀) := by
  have h : CloseJet (d ^ (0.8 : ℝ)) (r.tailI r.I0 d) r.flatI y (r.flatI y₀) :=
    ⟨tiny_pow (by norm_num) p.tiny, .of_std p.near (r.cd_flatI y₀),
      (hr.estimates _ _ p.pos p.tiny (p.zonePlus hr) (p.order_gap hr)).2⟩
  exact h.shadow

end Rig.Good

variable {A : Hy Conn}

/-- Late estimates unbundled from the realization problem, with a
general budget ε for the fixed relative scale d. Also used on a single
solution in the model-at-spatial-infinity upgrade. -/
structure LateBand (r : Rig) (A : Hy Conn) (d ε : Hy ℝ) : Prop extends r.Good where
  tiny : ε ≺ 1
  lateA {y : Hy (V 4)} {y₀ : V 4} : TailPoint r d y y₀ →
    ‖r.tailA A d y - r.tailA r.A0 d y‖ ≲ ε ∧
    (-rad (sp y₀) < y₀ 0 → y₀ 0 < r.wall * rad (sp y₀) →
      AllJetAt .base ε (r.tailA A d - r.tailA r.A0 d) y)

namespace LateBand

variable (h : LateBand r A d ε)
include h

lemma near_tailA (p : TailPoint r d y y₀) :
    Near (𝓝 r.flat) (r.tailA A d y) :=
  near_pert h.tiny (h.shadow_tailA p).near (h.lateA p).1

lemma close_tailA (p : TailPoint r d y y₀)
    (hm : -rad (sp y₀) < y₀ 0) (hp : y₀ 0 < r.wall * rad (sp y₀)) :
    CloseJet ε (r.tailA A d) (r.tailA r.A0 d) y r.flat :=
  ⟨h.tiny, h.shadow_tailA p, (h.lateA p).2 hm hp⟩

end LateBand

namespace RecoveryIn

variable (h : RecoveryIn r A ε)
include h

lemma tiny_tail (hd : d ≺ 1) : ε * d ^ (0.62 : ℝ) ≺ 1 := by
  rw [← near_zero_iff]
  simpa only [mul_zero] using (near_zero_iff.mpr h.tiny).mul
    (near_zero_iff.mpr (Rig.Good.tiny_pow (b := 0.62) (by norm_num) hd))

lemma lateBand (hd : d ≺ 1) : LateBand r A d (ε * d ^ (0.62 : ℝ)) :=
  ⟨h.toGood, h.tiny_tail hd, h.lateA⟩

lemma near_A (p : CapPoint r z z₀) : Near (𝓝 (r.A0 z₀)) (A z) :=
  near_pert h.tiny (h.shadow_A0 p).near (h.bulkA p).1

lemma near_tailA (p : TailPoint r d y y₀) :
    Near (𝓝 r.flat) (r.tailA A d y) :=
  (h.lateBand p.tiny).near_tailA p

lemma close_A (p : CapPoint r z z₀) (hi : z₀ ∈ interior r.K) :
    CloseJet ε A r.A0 z (r.A0 z₀) :=
  ⟨h.tiny, h.shadow_A0 p, (h.bulkA p).2 hi⟩

lemma close_tailA (p : TailPoint r d y y₀)
    (hm : -rad (sp y₀) < y₀ 0) (hp : y₀ 0 < r.wall * rad (sp y₀)) :
    CloseJet (ε * d ^ (0.62 : ℝ)) (r.tailA A d) (r.tailA r.A0 d) y r.flat :=
  (h.lateBand p.tiny).close_tailA p hm hp

end RecoveryIn

/-! ## Return from scaled coordinates -/

/-- Pointwise null parallel-tractor equations. -/
structure SectionAt (A : Conn) (I : V 4 → V 6) (x : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ I x
  par : D A I x = 0
  pair_zero : pair (I x) (I x) = 0
  sk : ∀ i, skew (A x i)

section
open NP.Extensions

variable {A : Conn} {I : V 4 → V 6} {x : V 4}

lemma SectionAt.diff (h : SectionAt A I x) : DifferentiableAt ℝ I x :=
  h.cd.differentiableAt (by simp)

lemma SectionAt.diff_Ω (h : SectionAt A I x) : DifferentiableAt ℝ (omegaOf I) x :=
  (cd_omegaOf h.cd).differentiableAt (by simp)

lemma SectionAt.pd_eq (h : SectionAt A I x) (i : Fin 4) :
    pd i (omegaOf I) x = pair (I x) (e (A x) i) :=
  pd_omegaOf h.sk h.diff h.par i

variable {d : ℝ} {y : V 4}

lemma pd_smul_arg {ι G : Type} [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : ι → ℝ} {g : (ι → ℝ) → G}
    (hg : DifferentiableAt ℝ g (d • x)) (j : ι) :
    pd j (fun z => g (d • z)) x = d • pd j g (d • x) := by
  change pd j (g ∘ fun z => d • id z) x = _
  rw [pd_comp (f := fun z => d • id z) hg (differentiableAt_id.const_smul d),
    pd_fun_const_smul, pd_id, map_smul]
  rfl

lemma Rig.metric_tailA (A : Conn) (hd : 0 < d)
    (hc : ContDiffAt ℝ ∞ r.YZ (d • y)) :
    metric (r.tailA A d y) = d⁻¹ ^ 2 • pull (metric (A (r.ζ d y))) (jacmat (r.ζ d) y) := by
  have ej : jacmat (r.ζ d) y = d • jacmat r.YZ (d • y) := by
    ext i j
    unfold ζ
    rw [Matrix.smul_apply, jacmat_apply, jacmat_apply,
      pd_smul_arg (hc.differentiableAt (by simp))]
    rfl
  rw [tailA, metric_boostA hd.ne', metric_pullback, ej, pull_smul, smul_smul, ← mul_pow,
    inv_mul_cancel₀ hd.ne', one_pow, one_smul]
  rfl

lemma Rig.omega_tailI (I : V 4 → V 6) (hd : 0 < d) (y : V 4) :
    omegaOf I (r.ζ d y) = d ^ 2 * omegaOf (r.tailI I d) y := by
  rw [omegaOf, omegaOf, tailI, boostI_top, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd.ne',
    one_pow, one_mul]

lemma SectionAt.tail (h : SectionAt A I (r.ζ d y))
    (hd : 0 < d) (hc : ContDiffAt ℝ ∞ r.YZ (d • y)) :
    SectionAt (r.tailA A d) (r.tailI I d) y := by
  let y' := d • y
  let i' := I ∘ r.YZ
  have cd' : ContDiffAt ℝ ∞ i' y' := h.cd.comp y' (f := r.YZ) hc
  have cd : ContDiffAt ℝ ∞ (fun z => i' (d • z)) y :=
    cd'.comp y (f := fun z => d • z) (contDiffAt_id.const_smul _)
  refine ⟨cd_boostI contDiffAt_const hd.ne' cd, ?_, ?_,
    skew_boostA hd.ne' (skew_pullback h.sk)⟩
  · funext j
    have hp : D (pullback A r.YZ) i' y' j = 0 := by
      rw [D_pullback (hc.differentiableAt (by simp)) h.diff j, show D A I (r.YZ y') = 0 from h.par]
      simp [evalOne]
    have hq : pd j (r.tailI I d) y = boostI d (d • pd j i' y') := by
      rw [show pd j (r.tailI I d) y = boostI d (pd j (fun z => i' (d • z)) y)
          from pd_clm_comp (lin_boostI d).realCLM (cd.differentiableAt (by simp))]
      rw [pd_smul_arg (cd'.differentiableAt (by simp))]
    rw [D, hq, Rig.tailA, Rig.tailI, boostA_mulVec hd.ne', (lin_boostI d).map_smul,
      ← smul_add, ← (lin_boostI d).map_add]
    change d • boostI d (D _ i' y' j) = 0
    rw [hp, (lin_boostI d).map_zero, smul_zero]
  · rw [Rig.tailI, pair_boostI hd.ne', h.pair_zero, mul_zero]

end

lemma near_metric {a : Hy Fiber} {a₀ : Fiber} (hn : Near (𝓝 a₀) a) :
    Near (𝓝 (metric a₀)) (metric a) :=
  hn.map_nhds (cd_metric (k := ∞) contDiffAt_id).continuousAt

lemma near_cone {a : Hy Fiber} {a₀ : Fiber} (hn : Near (𝓝 a₀) a)
    (hs : Sliced (metric a₀)) :
    Near (𝓝 (Cone.ofSlice (metric a₀))) (Cone.ofSlice (metric a)) :=
  (near_metric hn).tendsto.cone_ofSlice hs (.of_forall fun _ => isSymm_metric _)

lemma TailPoint.transfer_of_near (p : TailPoint r d y y₀) (hr : r.Good)
    (hn : Near (𝓝 r.flat) (r.tailA A d y)) :
    Ev (SliceTransfer (metric (A (r.ζ d y))) (metric (r.tailA A d y))
      (jacmat (r.ζ d) y) (d⁻¹ ^ 2)) := by
  have hs : Sliced (metric r.flat) := hr.flat_metric.symm ▸ sliced_eta _
  have hs' := (near_metric hn).tendsto.eventually_sliced hs (.of_forall fun _ => isSymm_metric _)
  have ht : (Cone.ofSlice (metric r.flat)).temporal (slant 0.4 y₀) := by
    rw [hr.flat_metric]
    exact slant_temporal (by norm_num) p.ne_sp₀
  have ht' := (near_cone hn hs).tendsto.eventually_temporal
    (p.near.map_nhds (contDiffAt_slant (k := ∞) 0.4 p.ne_sp₀).continuousAt).tendsto ht
  filter_upwards [p.pos, p.cd_YZ hr, p.cd_ζ hr, p.ne_sp, hs', ht'] with _ hd hc hc' hy hs ht
  refine SliceTransfer.of_pull_grad hs (hc'.differentiableAt (by simp)) (Rig.metric_tailA _ hd hc)
    (by positivity) ?_
  simp only [Rig.ζ, Rig.YZ_time, grad_late_smul hy hd.le]
  exact ht.smul hd

/-! ## Guard and subsidiary solution -/

namespace RecoveryIn

variable (h : RecoveryIn r A ε)
include h

lemma near_tailCone (p : TailPoint r d y y₀) :
    Near (𝓝 (Cone.minkowski 4)) (Cone.ofSlice (metric (r.tailA A d y))) := by
  have hs : Sliced (metric r.flat) := h.flat_metric.symm ▸ sliced_eta _
  simpa only [h.flat_metric, Cone.minkowski] using near_cone (h.near_tailA p) hs

lemma transfer (p : TailPoint r d y y₀) :
    Ev (SliceTransfer (metric (A (r.ζ d y))) (metric (r.tailA A d y))
      (jacmat (r.ζ d) y) (d⁻¹ ^ 2)) :=
  p.transfer_of_near h.toGood (h.near_tailA p)

private lemma stable_sliced : Ev (∀ z ∈ r.K, Sliced (metric (A z))) := by
  apply h.ev_K
  · intro z z₀ p
    exact (near_metric (h.near_A p)).tendsto.eventually_sliced
      (h.sliced z₀ (h.sub p.shadow)) (.of_forall fun _ => isSymm_metric _)
  · exact fun _ _ _ p => (h.transfer p).mono fun s => s.sliced

private lemma stable_temporal :
    Ev (∀ z ∈ r.K, r.F z ≤ 0 → (Cone.ofSlice (metric (A z))).temporal (-grad r.F z)) := by
  apply h.ev_K
  · intro z z₀ p
    refine ev_imp.mpr fun hz => ?_
    have hc := h.cd_F z₀ (h.sub p.shadow)
    have hf := (p.near.map_nhds hc.continuousAt).le (.const _) hz
    exact (near_cone (h.near_A p) (h.sliced _ (h.sub p.shadow))).tendsto.eventually_temporal
      (p.near.map_nhds (hc.grad (k := ∞) (by simp)).continuousAt).neg.tendsto
      (h.temporal _ p.shadow hf)
  · intro d y y₀ p
    refine ev_imp.mpr fun hf => ?_
    have hc := contDiffAt_ratioY (k := ∞) p.ne_sp₀
    have hlo : 0 ≤ ratioY y₀ := by
      apply (Near.const 0).le (p.near.map_nhds hc.continuousAt)
      filter_upwards [hf, p.F h.toGood] with _ hf e
      rwa [e.eq_of_nhds, neg_nonpos] at hf
    have hlt : |ratioY y₀| < 1 := by
      rw [abs_of_nonneg hlo]
      exact ((ratioY_le_iff p.ne_sp₀).mpr p.shadow.2.2).trans_lt
        (h.wall_small.trans (by norm_num))
    have ht := (h.near_tailCone p).tendsto.eventually_temporal
      (p.near.map_nhds (hc.grad (k := ∞) (by simp)).continuousAt).tendsto
      (temporal_grad_ratioY p.ne_sp₀ hlt)
    filter_upwards [h.transfer p, p.K h.toGood, p.cd_ζ h.toGood, p.F h.toGood, ht]
      with _ s hz hc he ht
    have dg : grad (fun w => -r.F (r.ζ d w)) y = grad ratioY y := by
      apply eq_of_dot
      intro v
      have e : (fun w => -r.F (r.ζ d w)) =ᶠ[𝓝 y] ratioY := he.mono fun _ h => neg_eq_iff_eq_neg.mpr h
      rw [grad_dot, grad_dot, e.fderiv_eq]
    rw [← grad_neg, ← s.temporal_grad_iff (f := fun z => -r.F z)
      ((h.cd_F _ (h.sub hz)).differentiableAt (by simp)).neg (hc.differentiableAt (by simp)), dg]
    exact ht

lemma ready : Ev (Guard r A) := by
  filter_upwards [h.stable_sliced, h.stable_temporal, h.fields] with _ hs ht hc
  refine ⟨h.toGood, ?_, ht⟩
  intro z hz
  have hm := (cd_metric (hc z hz).self_of_nhds.1).continuousAt
  have hs' := hm.tendsto.eventually_sliced (hs z hz) (.of_forall fun _ => isSymm_metric _)
  filter_upwards [eventually_eventually_nhds.mpr ((hc z hz).and hs')] with x hx
  have hv := hx.self_of_nhds
  exact ⟨⟨hv.1.1, hx.mono fun _ h => ⟨h.1.2, h.2.det_ne⟩⟩, hv.2⟩

end RecoveryIn

/-! ## Stability of parallel transport -/

-- Prefer the normed structure path when combining multicurried maps.

@[reducible] local instance (priority := 1001) topFast (E : Type*) [NormedAddCommGroup E] :
    TopologicalSpace E := by infer_instance

/-- Right-hand side for the section derivative. -/
def sectionRate : Fiber →L[ℝ] V 6 →L[ℝ] V 4 →L[ℝ] V 6 :=
  ((-(matCL 6 6).toContinuousLinearMap).precompL (V 4)).comp
    (ContinuousLinearEquiv.piRing (Fin 4)).symm.toContinuousLinearMap

lemma sectionRate_apply (a : Fiber) (w : V 6) (v : V 4) :
    sectionRate a w v = -(evalOne a v *ᵥ w) := rfl

lemma SectionAt.hasFDerivAt {A : Conn} {I : V 4 → V 6} {x : V 4} (h : SectionAt A I x) :
    HasFDerivAt I (sectionRate (A x) (I x)) x := by
  suffices fderiv ℝ I x = sectionRate (A x) (I x) from this ▸ h.diff.hasFDerivAt
  have eq (i : Fin 4) : pd i I x = -(A x i *ᵥ I x) :=
    eq_neg_of_add_eq_zero_left (congrFun h.par i)
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_apply_eq_sum_pd, sectionRate_apply, evalOne_mulVec]
  simp only [eq, smul_neg, Finset.sum_neg_distrib, evalOne]

private lemma SectionAt.sub_rate {A B : Conn} {I J : V 4 → V 6} {x : V 4}
    (h : SectionAt A I x) (k : SectionAt B J x) :
    HasFDerivAt (I - J)
      (sectionRate (A x) (I x - J x) + sectionRate (A x - B x) (J x)) x := by
  rw [map_sub, map_sub, _root_.sub_apply, sub_add_sub_cancel]
  exact h.hasFDerivAt.sub k.hasFDerivAt

variable {B : Hy Conn} {I J : Hy (V 4 → V 6)}

/-- Bootstrap value error to all orders in the interior. -/
private lemma close_section
    {a : Fiber} (ha : CloseJet ε A B z a)
    {v : V 6} (hj : JetShadow J z v)
    (hs : Ev (∀ᶠ x in 𝓝 z, SectionAt A I x ∧ SectionAt B J x))
    (hij : ‖I z - J z‖ ≲ ε) : CloseJet ε I J z v := by
  refine ⟨ha.tiny, hj, ?_⟩
  intro k
  induction k with
  | zero =>
    refine JetAt.of_order_zero ?_ (Budget.bound_base.mpr hij)
    filter_upwards [hs] with _ h
    obtain ⟨hi, hj⟩ := h.self_of_nhds
    exact (hi.cd.sub hj.cd).of_le (by simp)
  | succ k ih =>
    refine JetAt.of_hasFDerivAt (g := fun x =>
      sectionRate (A x) (I x - J x) + sectionRate (A x - B x) (J x))
      (JetAt.add ?_ ?_) (Budget.bound_base.mpr hij) ?_
    · simpa only [one_mul, Pi.sub_apply] using
        (ha.shadow.jet k).bilinear sectionRate ih (.const k)
    · simpa only [mul_one, Pi.sub_apply] using
        (ha.diff k).bilinear sectionRate (hj.jet k) (.const k)
    · exact hs.mono fun h => h.mono fun _ hh => hh.1.sub_rate hh.2

/-- Grönwall with bounds at hyperpoints (unit interval). -/
private lemma gronwall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Hy (ℝ → E)) (hu : Ev (u 0 = 0))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) →
      Ev (DifferentiableAt ℝ u t) ∧ ‖deriv u t‖ ≲ ‖u t‖ + |ε|) :
    ‖u 1‖ ≲ ε := by
  obtain ⟨C, hC, hb⟩ := uniformizeBound (· ∈ Icc (0 : ℝ) 1)
    (fun t => ‖deriv u t‖) (fun t => ‖u t‖ + |ε|) (fun t ht => (h t ht).2)
  have hd : Ev (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ u t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h t ht).1
  refine .of_at (Real.exp C - 1) ?_
  filter_upwards [hu, hd, hb] with _ hu hd hb
  have b : ‖u 1‖ ≤ gronwallBound 0 C (C * |ε|) (1 - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt)
      (by simp [hu]) ?_ _ (right_mem_Icc.mpr zero_le_one)
    intro t ht
    rw [← mul_add]
    simpa [abs_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))]
      using hb t (Ico_subset_Icc_self ht)
  rw [abs_norm, mul_comm]
  simpa [gronwallBound_of_K_ne_0 hC.ne', mul_div_cancel_left₀ _ hC.ne'] using b

private lemma app_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {L : Hy (E →L[ℝ] F)} {x : Hy E} {a b : Hy ℝ}
    (h : ‖L‖ ≲ a) (k : ‖x‖ ≲ b) : ‖L x‖ ≲ a * b :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm x))).trans (h.mul k)

private lemma const_app_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) {x : Hy E} {b : Hy ℝ}
    (k : ‖x‖ ≲ b) : ‖L x‖ ≲ b := by
  simpa only [one_mul] using app_bound (Bound.const ‖L‖) k

private lemma transport {p : Hy (ℝ → V 4)} {v : Hy (V 4)}
    (init : Ev (I (p 0) = J (p 0))) (hp : Ev (∀ t, HasDerivAt p v t)) (hv : ‖v‖ ≲ 1)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) →
      Ev (SectionAt A I (p t)) ∧ Ev (SectionAt B J (p t)) ∧
      ‖A (p t)‖ ≲ 1 ∧ ‖J (p t)‖ ≲ 1 ∧ ‖A (p t) - B (p t)‖ ≲ ε) :
    ‖I (p 1) - J (p 1)‖ ≲ ε := by
  let u : Hy (ℝ → V 6) := (I - J) ∘ p
  apply gronwall u (init.mono fun e => sub_eq_zero.mpr e)
  intro t ht
  obtain ⟨hi, hj, ha, hj', hd⟩ := h t ht
  let q : Hy (V 6) := sectionRate (A (p t)) (u t) v
  let s : Hy (V 6) := sectionRate (A (p t) - B (p t)) (J (p t)) v
  have du : Ev (HasDerivAt u (q + s) t) := by
    filter_upwards [hi, hj, hp] with _ hi hj hp using (hi.sub_rate hj).comp_hasDerivAt t (hp t)
  refine ⟨du.mono fun h => h.differentiableAt, ?_⟩
  have hq : ‖q‖ ≲ ‖u t‖ := by
    simpa only [one_mul, mul_one] using
      app_bound (app_bound (const_app_bound sectionRate ha) (Bound.refl ‖u t‖)) hv
  have hs : ‖s‖ ≲ ε := by
    simpa only [one_mul, mul_one] using app_bound (app_bound (const_app_bound sectionRate hd) hj') hv
  calc
    ‖deriv u t‖ ≲ ‖q‖ + ‖s‖ := .of_le (.of_forall (norm_nonneg _)) (du.mono fun h =>
      by rw [h.deriv]; exact norm_add_le ..)
    _ ≲ ‖u t‖ + |ε| := (hq.trans ?_).add (hs.trans ?_)
  · exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (le_add_of_nonneg_right (abs_nonneg _)))
  · exact .of_abs_le (.of_forall ((le_add_of_nonneg_left (norm_nonneg _)).trans (le_abs_self _)))

/-! ## The perturbed section -/

section

variable {A : Conn} {I : V 4 → V 6} {z : V 4}

lemma Rig.Good.cap0 (hr : r.Good) : CapSolution r r.A0 r.I0 where
  rig := hr
  regular _ hz := (hr.isOpen.eventually_mem (hr.sub hz)).mono fun _ hm =>
    ⟨hr.regular _ hm, hr.sliced _ hm⟩
  temporal := hr.temporal
  cd _ hz := (hr.isOpen.eventually_mem (hr.sub hz)).mono (fun z => hr.cd_I0 z)
  normal z hz := hr.normal z (hr.sub hz)
  parallel z hz := hr.parallel z (hr.sub hz)
  null z hz := hr.null z (hr.sub hz)
  trace _ _ := rfl
  e_eq _ _ := rfl

lemma Guard.reg (h : Guard r A) (hz : z ∈ r.K) : Cartan.Regular A ∞ z :=
  (h.regular z hz).self_of_nhds.1

lemma Guard.sliced (h : Guard r A) (hz : z ∈ r.K) : Sliced (metric (A z)) :=
  (h.regular z hz).self_of_nhds.2

namespace CapSolution

variable (h : CapSolution r A I)
include h

lemma cdI (hz : z ∈ r.K) : ContDiffAt ℝ ∞ I z := (h.cd z hz).self_of_nhds

lemma sectionAt (hz : z ∈ r.K) : SectionAt A I z :=
  ⟨h.cdI hz, h.parallel z hz, h.null z hz, (h.reg hz).eventually_good.self_of_nhds.sk⟩

lemma zero (hz : z ∈ scri) : omegaOf I z = 0 := by
  rw [omegaOf, h.trace hz]
  exact h.rig.zero z hz

lemma vac (hz : z ∈ r.K) : Vac A I 0 z :=
  ⟨h.normal z hz, h.parallel z hz, h.null z hz⟩

lemma metric_eq (hz : z ∈ scri) : metric (A z) = r.g0 z := congrArg gram (h.e_eq _ hz)

end CapSolution

end

lemma CapPoint.smul (p : CapPoint r z z₀) (hr : r.Good) {t : Hy ℝ} {b : ℝ}
    (ht : Ev (t ∈ Icc (0 : ℝ) 1)) (hn : Near (𝓝 b) t) :
    CapPoint r (t • z) (b • z₀) where
  mem := by
    filter_upwards [ht, p.mem] with _ ht hz using hr.radial z hz t ht
  shadow := hr.radial z₀ p.shadow b (hn.closed isClosed_Icc ht)
  near := hn.smul p.near

lemma origin_scri : (0 : V 4) ∈ scri := by
  norm_num [scri, topTime]

private lemma bounded {E : Type} [NormedAddCommGroup E] {x : Hy E} {x₀ : E}
    (hx : Near (𝓝 x₀) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hC, h⟩ := hx.bounded
  exact ⟨C, hC, h.mono fun hx => by simpa using hx.le⟩

/-- Transport the connection estimate in value to the parallel section,
on segments from the vertex. -/
lemma CapSolution.track {B J} (h₀ : CapSolution r B J) (h : Ev (CapSolution r A I))
    (ht : ε ≺ 1)
    (hc : ∀ {z : Hy (V 4)} {z₀}, CapPoint r z z₀ → ‖A z - B z‖ ≲ ε)
    (p : CapPoint r z z₀) :
    ‖I z - J z‖ ≲ ε ∧ Near (𝓝 (J z₀)) (I z) := by
  have n {w w₀} (q : CapPoint r w w₀) := q.near.map_nhds (h₀.cdI q.shadow).continuousAt
  refine (fun a => ⟨a, near_pert ht (n p) a⟩) ?_
  suffices ‖I ((1 : ℝ) • z) - J ((1 : ℝ) • z)‖ ≲ ε by simpa
  refine transport (A := A) (B := B) (p := fun t : ℝ => t • z) ?_ ?_ (bounded p.near) ?_
  · exact h.mono fun hs => by rw [zero_smul, hs.trace origin_scri, h₀.trace origin_scri]
  · exact .of_forall (fun t => by simpa using (hasDerivAt_id' t).smul_const z)
  · intro t ht'
    obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_near ht'
    have q := p.smul h₀.rig ht' hb
    have a := near_pert ht (q.near.map_nhds (h₀.reg q.shadow).cd.continuousAt) (hc q)
    exact ⟨(h.and q.mem).mono fun h => h.1.sectionAt h.2, q.mem.mono h₀.sectionAt,
      bounded a, bounded (n q), hc q⟩

namespace Perturb

variable (h : Perturb r A ε I)
include h

lemma sectionAt (hz : Ev (z ∈ r.K)) : Ev (SectionAt A I z) := by
  filter_upwards [hz, h.sol] with _ hz hs using hs.sectionAt hz

private lemma tracks (p : CapPoint r z z₀) :
    ‖I z - r.I0 z‖ ≲ ε ∧ Near (𝓝 (r.I0 z₀)) (I z) :=
  h.toGood.cap0.track h.sol h.tiny (fun q => (h.bulkA q).1) p

lemma near_I (p : CapPoint r z z₀) : Near (𝓝 (r.I0 z₀)) (I z) := (h.tracks p).2

lemma close_I (p : CapPoint r z z₀) (hi : z₀ ∈ interior r.K) :
    CloseJet ε I r.I0 z (r.I0 z₀) := by
  refine close_section (h.close_A p hi) (h.shadow_I0 p) ?_ (h.tracks p).1
  filter_upwards [h.sol, p.near.open isOpen_interior hi] with _ hs hz
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with x hx using
    ⟨hs.sectionAt hx, h.toGood.cap0.sectionAt hx⟩

end Perturb

lemma near_tx {n : ℕ} {t : Hy ℝ} {b : ℝ} {v : Hy (V n)} {w : V n}
    (ht : Near (𝓝 b) t) (hv : Near (𝓝 w) v) : Near (𝓝 (tx b w)) (tx t v) :=
  (ht.prodMk hv).map_nhds (continuous_fst.tx continuous_snd).continuousAt

namespace TailPoint

lemma near_rad (p : TailPoint r d y y₀) :
    Near (𝓝 (rad (sp y₀))) (rad (sp y)) :=
  p.near.map_nhds (continuous_rad.comp continuous_sp).continuousAt

lemma vertical (p : TailPoint r d y y₀) {t : Hy ℝ} {b : ℝ}
    (ht : Ev (t ∈ Icc (-rad (sp y)) (y 0))) (hn : Near (𝓝 b) t) :
    TailPoint r d (tx t (sp y)) (tx b (sp y₀)) := by
  have hb : b ∈ Icc (-rad (sp y₀)) (y₀ 0) :=
    ⟨p.near_rad.neg.le hn (ht.mono fun h => h.1), hn.le (p.near.apply 0) (ht.mono fun h => h.2)⟩
  have aux {t : ℝ} {w : V 4} (hw : w ∈ zone r.wall)
      (ht : t ∈ Icc (-rad (sp w)) (w 0)) : tx t (sp w) ∈ zone r.wall := by
    simp only [zone, mem_ofPred, sp_tx, tx_zero]
    exact ⟨hw.1, ht.1, ht.2.trans hw.2.2⟩
  refine ⟨p.pos, p.tiny, ?_, aux p.shadow hb,
    near_tx hn (p.near.map_nhds continuous_sp.continuousAt)⟩
  filter_upwards [p.mem, ht] with _ hw ht using aux hw ht

end TailPoint

/-- Late estimates in presence of a parallel section and trace. -/
structure LateSection (r : Rig) (A : Hy Conn) (I : Hy (V 4 → V 6)) (d ε : Hy ℝ) :
    Prop extends LateBand r A d ε where
  par : Ev (∀ z ∈ r.K, SectionAt A I z)
  trace : Ev (EqOn I r.I0 scri)

namespace LateSection

open AffineMap Perturb

variable (h : LateSection r A I d ε)
include h

lemma tailSection (p : TailPoint r d y y₀) :
    Ev (SectionAt (r.tailA A d) (r.tailI I d) y) := by
  filter_upwards [h.par, p.K h.toGood, p.pos, p.cd_YZ h.toGood] with _ hs hz hd hc
    using (hs _ hz).tail hd hc

private lemma tailTrace (p : TailPoint r d y y₀) (he : Ev (-rad (sp y) = y 0)) :
    Ev (r.tailI I d y = r.tailI r.I0 d y) := by
  filter_upwards [h.trace, p.scri_iff h.toGood, he] with _ hs hm he
  exact congrArg _ (hs (hm.mpr he))

private lemma sub_tailI (p : TailPoint r d y y₀) :
    ‖r.tailI I d y - r.tailI r.I0 d y‖ ≲ ε := by
  let u : Hy (ℝ → V 4) := fun t => tx (lineMap (-rad (sp y)) (y 0) t) (sp y)
  let v : Hy (V 4) := tx (y 0 - -rad (sp y)) 0
  have q (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
      ∃ w : V 4, TailPoint r d (u t) w := by
    obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_near ht
    refine ⟨_, p.vertical ?_ (p.near_rad.neg.tendsto.lineMap (p.near.apply 0).tendsto hb.tendsto)⟩
    filter_upwards [p.mem, ht] with _ hy ht using (convex_Icc _ _).lineMap_mem
      (left_mem_Icc.mpr hy.2.1) (right_mem_Icc.mpr hy.2.1) ht
  suffices ‖r.tailI I d (u 1) - r.tailI r.I0 d (u 1)‖ ≲ ε by
    simpa only [u, lineMap_apply_one, tx_sp]
  refine transport (A := r.tailA A d) (B := r.tailA r.A0 d) (p := u) (v := v) ?_ ?_ ?_ ?_
  · obtain ⟨w, qw⟩ := q 0 (.of_forall (left_mem_Icc.mpr zero_le_one))
    exact h.tailTrace qw (.of_forall (by simp [u]))
  · exact .of_forall (fun _ => hasDerivAt_lineMap.tx (hasDerivAt_const _ _))
  · exact bounded (near_tx ((p.near.apply 0).sub p.near_rad.neg) (.const _))
  · intro t ht
    obtain ⟨w, qw⟩ := q t ht
    refine ⟨h.tailSection qw, ?_, bounded (h.near_tailA qw), bounded (h.shadow_tailI qw).near,
      (h.lateA qw).1⟩
    filter_upwards [qw.K h.toGood, p.pos, qw.cd_YZ h.toGood] with _ hz hd hc
      using (h.toGood.cap0.sectionAt hz).tail hd hc

lemma near_tailI (p : TailPoint r d y y₀) :
    Near (𝓝 (r.flatI y₀)) (r.tailI I d y) :=
  near_pert h.tiny (h.shadow_tailI p).near (h.sub_tailI p)

lemma close_tailI (p : TailPoint r d y y₀)
    (hm : -rad (sp y₀) < y₀ 0) (hp : y₀ 0 < r.wall * rad (sp y₀)) :
    CloseJet ε (r.tailI I d) (r.tailI r.I0 d) y (r.flatI y₀) := by
  refine close_section (h.close_tailA p hm hp) (h.shadow_tailI p) ?_ (h.sub_tailI p)
  filter_upwards [h.par, p.pos, p.interior h.toGood hm hp, p.cd_ζ h.toGood, p.buffer h.toGood]
    with _ hs hd hz hc hb
  have hm : ∀ᶠ w in 𝓝 y, d • w ∈ r.buffer :=
    (continuous_id'.const_smul (d : ℝ)).continuousAt (r.isOpen_buffer.mem_nhds hb)
  filter_upwards [hc.continuousAt (mem_interior_iff_mem_nhds.mp hz), hm] with w hz hb
  exact ⟨(hs _ hz).tail hd (h.cd_YZ _ hb),
    (h.toGood.cap0.sectionAt hz).tail hd (h.cd_YZ _ hb)⟩

end LateSection

namespace Perturb

variable (h : Perturb r A ε I)
include h

lemma lateSection (hd : d ≺ 1) : LateSection r A I d (ε * d ^ (0.62 : ℝ)) :=
  ⟨h.lateBand hd, h.sol.mono (fun hs _ => hs.sectionAt), h.sol.mono (fun hs => hs.trace)⟩

lemma tailSection (p : TailPoint r d y y₀) :
    Ev (SectionAt (r.tailA A d) (r.tailI I d) y) :=
  (h.lateSection p.tiny).tailSection p

lemma near_tailI (p : TailPoint r d y y₀) :
    Near (𝓝 (r.flatI y₀)) (r.tailI I d y) :=
  (h.lateSection p.tiny).near_tailI p

lemma close_tailI (p : TailPoint r d y y₀)
    (hm : -rad (sp y₀) < y₀ 0) (hp : y₀ 0 < r.wall * rad (sp y₀)) :
    CloseJet (ε * d ^ (0.62 : ℝ)) (r.tailI I d) (r.tailI r.I0 d) y (r.flatI y₀) :=
  (h.lateSection p.tiny).close_tailI p hm hp

end Perturb

/-! ## The sign of the conformal factor

The bulk estimates give the positive sign of Ω away from the boundary;
at regular cone points we integrate from the cone using the sign of dΩ.
This also applies in the tail. The vertex is critical and needs a different
argument: again integrate the section from the tip before pairing to get
the dΩ sign. This uses no derivatives of the connection.
-/

private lemma near_pair {v w : Hy (V 6)} {v₀ w₀ : V 6}
    (hv : Near (𝓝 v₀) v) (hw : Near (𝓝 w₀) w) :
    Near (𝓝 (pair v₀ w₀)) (pair v w) :=
  (hv.prodMk hw).map_nhds
    (cd_pair (k := ∞) contDiffAt_fst contDiffAt_snd).continuousAt

private lemma near_e {a : Hy Fiber} {a₀ : Fiber}
    (ha : Near (𝓝 a₀) a) (i : Fin 4) : Near (𝓝 (e a₀ i)) (e a i) :=
  (ha.map_nhds (cd_e (k := ∞) contDiffAt_id).continuousAt).apply i

private lemma vertical_pos {a : Hy ℝ} {Ω : Hy (V 4 → ℝ)}
    (lt : Ev (a < z 0))
    (zero : Ev (Ω (tx a (sp z)) = 0))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc a (z 0)) →
      Ev (DifferentiableAt ℝ Ω (tx t (sp z)) ∧ (a < t → 0 < pd 0 Ω (tx t (sp z))))) :
    Ev (0 < Ω z) := by
  have : Ev (∀ t ∈ Icc a (z 0), DifferentiableAt ℝ Ω (tx t (sp z)) ∧
      (a < t → 0 < pd 0 Ω (tx t (sp z)))) :=
    ev_forall.mpr fun t => ev_imp.mpr (h t)
  filter_upwards [lt, zero, this] with _ lt he h
  obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope
    (fun t => Ω (tx t (sp z))) (fun t => pd 0 Ω (tx t (sp z))) lt
    (fun t ht => (hasDerivAt_tx_left (h t ht).1).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_tx_left (h t (Ioo_subset_Icc_self ht)).1)
  rw [he, tx_sp, sub_zero] at eq
  exact (div_pos_iff_of_pos_right (sub_pos.mpr lt)).mp
    (eq ▸ (h c (Ioo_subset_Icc_self hc)).2 hc.1)

/-- Testing the transported section against the endpoint frame gives a
mean value formula for the gradient, even if we lack derivative estimates
up to the vertex. -/
private lemma CapSolution.mean {A : Conn} {I : V 4 → V 6}
    (h : CapSolution r A I) (hr : r.Good) {z : V 4} (hz : z ∈ r.K) :
    ∃ b ∈ Ioo (0 : ℝ) 1, pd 0 (omegaOf I) z =
      pair (sectionRate (A (b • z)) (I (b • z)) z) (e (A z) 0) := by
  let w := e (A z) 0
  have hd (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => pair (I (t • z)) w)
        (pair (sectionRate (A (b • z)) (I (b • z)) z) w) b := by
    have dz : HasDerivAt (fun t : ℝ => t • z) z b := by
      simpa using (hasDerivAt_id' b).smul_const z
    have hi := (h.sectionAt (hr.radial z hz b hb)).hasFDerivAt.comp_hasDerivAt b dz
    simpa [pair, bil] using (hasDerivAt_const b tau).bil hi (hasDerivAt_const b w)
  obtain ⟨b, hb, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun b hb => (hd b hb).continuousAt.continuousWithinAt)
    (fun b hb => hd b (Ioo_subset_Icc_self hb))
  refine ⟨b, hb, ?_⟩
  have h₀ : pair (I 0) w = 0 := by
    obtain ⟨c, -, he⟩ := hr.I_tip
    rw [h.trace origin_scri, he, pair_smul_left]
    exact mul_eq_zero_of_right _ (((h.sectionAt hz).sk 0).pair_self_right X)
  rw [zero_smul, one_smul, h₀, sub_zero, sub_zero, div_one] at he
  exact ((h.sectionAt hz).pd_eq 0).trans he.symm

namespace Perturb

variable (h : Perturb r A ε I)
include h

private lemma pd_tip (p : CapPoint r z 0) (hp : Ev (0 < z 0)) :
    Ev (0 < pd 0 (omegaOf I) z) := by
  let v : Hy (V 4) := (z 0)⁻¹ • z
  have hv : Ev (v 0 = 1) :=
    hp.mono fun hp => inv_mul_cancel₀ hp.ne'
  obtain ⟨v₀, -, nv⟩ := (compact_cap 1).exists_near (x := v) (by
    filter_upwards [p.mem, hp, hv] with _ hz hp hv
    refine ⟨?_, hv.le⟩
    simp only [v, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr hp), Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h.upper hz) (inv_pos.mpr hp).le)
  have hv₀ : v₀ 0 = 1 := (nv.apply 0).eq_of_const hv
  have : Ev (∃ b ∈ Ioo (0 : ℝ) 1, pd 0 (omegaOf I) z =
      pair (sectionRate (A (b • z)) (I (b • z)) z) (e (A z) 0)) := by
    filter_upwards [h.sol, p.mem] with _ hs hz using hs.mean h.toGood hz
  obtain ⟨b, hb⟩ := ev_exists.mp this
  have bi : Ev (b ∈ Icc (0 : ℝ) 1) := hb.mono fun h => Ioo_subset_Icc_self h.1
  obtain ⟨t, -, nb⟩ := isCompact_Icc.exists_near bi
  have q : CapPoint r (b • z) 0 := by simpa using p.smul h.toGood bi nb
  have hn := near_pair ((((h.near_A q).map_nhds sectionRate.continuous.continuousAt).clm_apply
    (h.near_I q)).clm_apply nv) (near_e (h.near_A p) 0)
  have pos : 0 < pair (sectionRate (r.A0 0) (r.I0 0) v₀) (e (r.A0 0) 0) := by
    obtain ⟨c, hc, he⟩ := h.I_tip
    have g : gram (e (r.A0 0)) = eta 4 := h.g_tip
    rw [sectionRate_apply, he, mulVec_smul, ← evalOne_e, pair_neg_left, pair_smul_left,
      Cartan.pair_comm, pair_evalOne_right, g, eta_mulVec_apply, ite_eq_left rfl, hv₀]
    simpa
  filter_upwards [hp, hb, hn.ev_pos pos] with _ hp hb he
  rw [hb.2]
  rw [show v = (z 0)⁻¹ • z from rfl, map_smul, pair_smul_left] at he
  exact pos_of_mul_pos_right he (inv_pos.mpr hp).le

private lemma pd_scri (p : CapPoint r z z₀) (hs : z₀ ∈ scri) (hp : Ev (0 < z 0)) :
    Ev (0 < pd 0 (omegaOf I) z) := by
  by_cases hz : z₀ = 0
  · exact h.pd_tip (hz ▸ p) hp
  have he : 0 < pair (r.I0 z₀) (e (r.A0 z₀) 0) := by
    rw [← (h.toGood.cap0.sectionAt p.shadow).pd_eq]
    exact h.pd_pos hs hz
  filter_upwards [h.sectionAt p.mem, (near_pair (h.near_I p) (near_e (h.near_A p) 0)).ev_pos he]
    with _ hs he
  rwa [hs.pd_eq]

private lemma bulk_pos (p : CapPoint r z z₀) (hi : Ev (z ∈ inside)) :
    Ev (0 < omegaOf I z) := by
  rcases h.scri_or_inside p.shadow with hs | hs
  swap
  · exact ((h.near_I p).apply 0).ev_pos (h.positive _ ⟨p.shadow, hs⟩)
  refine vertical_pos (a := rad (sp z)) (hi.mono fun h => h.1) ?_ ?_
  · filter_upwards [h.sol, hi] with _ c hi
    exact c.zero ⟨by rw [sp_tx, tx_zero], hi.1.trans hi.2⟩
  intro t ht
  have ns := p.near.map_nhds continuous_sp.continuousAt
  have nt : Near (𝓝 (z₀ 0)) t :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hs.1 ▸ (ns.map_nhds continuous_rad.continuousAt).tendsto)
      (p.near.apply 0).tendsto (ht.mono fun h => h.1) (ht.mono fun h => h.2)
  have nw : Near (𝓝 z₀) (tx t (sp z)) := by simpa only [tx_sp] using near_tx nt ns
  have hm : Ev (tx t (sp z) ∈ r.K) := by
    filter_upwards [nw.tendsto.eventually (h.cone_in_K p.shadow (h.scri_lt hs)), ht]
      with _ h ht
    exact h (by simpa only [cone, mem_ofPred, sp_tx, tx_zero] using ht.1)
  rw [ev_and, ev_imp]
  exact ⟨(h.sectionAt hm).mono fun s => s.diff_Ω, fun e => h.pd_scri ⟨hm, p.shadow, nw⟩ hs
    (e.mono fun ht => lt_of_le_of_lt (rad_nonneg _) ht)⟩

lemma near_tailOmega (p : TailPoint r d y y₀) :
    Near (𝓝 ((rad (sp y₀) ^ 2 - y₀ 0 ^ 2) / 2)) (omegaOf (r.tailI I d) y) :=
  r.flatI_top y₀ ▸ (h.near_tailI p).apply 0

lemma near_tailGrad (p : TailPoint r d y y₀) :
    Near (𝓝 (eta 4 *ᵥ y₀)) (grad (omegaOf (r.tailI I d)) y) := by
  apply near_pi.mpr
  intro i
  rw [← h.flatI_e]
  exact (near_pair (h.near_tailI p) (near_e (h.near_tailA p) i)).congr
    ((h.tailSection p).mono fun s => (s.pd_eq i).symm)

private lemma tail_pos (p : TailPoint r d y y₀) (hi : Ev (-rad (sp y) < y 0)) :
    Ev (0 < omegaOf (r.tailI I d) y) := by
  rcases p.shadow.2.1.lt_or_eq with lt | he
  · refine (h.near_tailOmega p).ev_pos (half_pos (sub_pos.mpr ?_))
    apply sq_lt_sq' lt
    exact p.shadow.2.2.trans_lt
      (mul_lt_of_lt_one_left p.shadow.1 (h.wall_small.trans (by norm_num)))
  have nq (t : Hy ℝ) (ht : Ev (t ∈ Icc (-rad (sp y)) (y 0))) :
      TailPoint r d (tx t (sp y)) y₀ := by
    have nt : Near (𝓝 (y₀ 0)) t :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (he ▸ p.near_rad.neg.tendsto)
        (p.near.apply 0).tendsto (ht.mono fun h => h.1) (ht.mono fun h => h.2)
    simpa only [tx_sp] using p.vertical ht nt
  apply vertical_pos hi
  · have q := nq (-rad (sp y)) (hi.mono fun h => left_mem_Icc.mpr h.le)
    filter_upwards [h.sol, p.pos, q.scri_iff h.toGood] with _ hs hd hm
    have e := hs.zero (hm.mpr (by rw [sp_tx, tx_zero]))
    rw [Rig.omega_tailI I hd] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  intro t ht
  have hp : 0 < (eta 4 *ᵥ y₀) 0 := by simpa [eta_mulVec_apply, ← he] using p.shadow.1
  filter_upwards [h.tailSection (nq t ht), ((h.near_tailGrad (nq t ht)).apply 0).ev_pos hp]
    with _ s hp using ⟨s.diff_Ω, fun _ => hp⟩

/-- Genuine physical region. -/
lemma positive_K : Ev (∀ z ∈ r.K, z ∈ inside → 0 < omegaOf I z) := by
  apply h.ev_K
  · exact fun _ _ p => ev_imp.mpr (h.bulk_pos p)
  · intro d y y₀ p
    refine ev_imp.mpr fun hi => ?_
    have lt : Ev (-rad (sp y) < y 0) := by
      filter_upwards [hi, p.inside_iff h.toGood] with _ hi h using h.mp hi
    filter_upwards [h.tail_pos p lt, p.pos] with _ hp hd
    rw [Rig.omega_tailI I hd]
    exact mul_pos (sq_pos_of_pos hd) hp

end Perturb

/-! ## End barrier

In the late end, for D the gap to the top time, we use Ω²/D³. This tends
to zero since Ω = O(D²). It is temporal where Ω>0: test in scaled units
(gap 1), where (up to positive multiple) the differential is

  dΩ − (3/2) Ω dD.

Here Ω now denotes the *scaled* factor. We have ⟨dΩ,dD⟩ ≈ 1;
the null tractor identity gives ⟨dΩ,dΩ⟩ = (2+o(1))Ω, so the square
of the displayed covector is negative even arbitrarily near scri.
-/

private lemma temporal_add {c : Cone 4} (hc : c.Good) {p q : V 4} (hp : c.temporal p)
    {u s : ℝ} (hu : 0 < u)
    (he : bil c.g⁻¹ q q = -2 * s * u)
    (hn : bil c.g⁻¹ p q < 0)
    (h : -2 * s + 3 * bil c.g⁻¹ p q < 0) :
    c.temporal (q + (1.5 * u) • p) := by
  have hs : bil c.g⁻¹ (q + (1.5 * u) • p) (q + (1.5 * u) • p) < 0 := by
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, he,
      bil_comm hc.isSymm.inv q p]
    linarith only [mul_neg_of_pos_of_neg hu h,
      mul_neg_of_pos_of_neg (sq_pos_of_pos hu) (hc.temporal_bil_neg hp)]
  refine (hc.temporal_or_neg hs).resolve_right fun hq => ?_
  have h := hc.temporal_bil hp hq
  rw [bil_neg_right, bil_add_right, bil_smul_right, neg_lt_zero] at h
  exact h.not_ge (add_neg hn (mul_neg_of_pos_of_neg (by positivity) (hc.temporal_bil_neg hp))).le

private lemma grad_barrier {u : V 4 → ℝ} {x : V 4}
    (hu : DifferentiableAt ℝ u x) (hx : sp x ≠ 0) (he : gap x = 1) :
    grad (fun z => u z ^ 2 / gap z ^ 3) x =
      (2 * u x) • (grad u x + (1.5 * u x) • slant 0.4 x) := by
  have hd : HasDerivAt (fun t : ℝ => (t ^ 3)⁻¹) (-3) (gap x) := by
    rw [he]
    convert! (hasDerivAt_pow 3 (1 : ℝ)).inv (by norm_num) using 1
    norm_num
  have hg := (contDiffAt_gap (k := 1) hx).differentiableAt one_ne_zero
  simp only [div_eq_mul_inv, sq]
  rw [grad_mul (hu.fun_mul hu) (hd.differentiableAt.fun_comp' x hg), grad_mul hu hu,
    grad_comp_deriv hd.differentiableAt hg, hd.deriv, grad_gap hx, he, one_pow, inv_one]
  module

private def barrier (I : V 4 → V 6) (z : V 4) : ℝ :=
  omegaOf I z ^ 2 / (topTime - z 0) ^ 3

private lemma Rig.barrier_ζ (I : V 4 → V 6) {d : ℝ} (hd : 0 < d) (y : V 4) :
    barrier I (r.ζ d y) = d * (omegaOf (r.tailI I d) y ^ 2 / gap y ^ 3) := by
  rw [barrier, Rig.omega_tailI I hd, ζ_time _ hd, mul_pow, mul_pow, mul_div_mul_comm]
  congr 1
  field_simp

namespace Perturb

variable (h : Perturb r A ε I)
include h

private lemma tail_barrier (p : TailPoint r d y y₀) (he : Ev (gap y = 1))
    (hi : Ev (r.ζ d y ∈ inside)) :
    Ev (EndTest A (barrier I) (r.ζ d y)) := by
  have e₀ : gap y₀ = 1 := (p.near.map_nhds continuous_gap.continuousAt).eq_of_const he
  have ns := p.near.map_nhds (contDiffAt_slant (k := ∞) 0.4 p.ne_sp₀).continuousAt
  have ht := (h.near_tailCone p).tendsto.eventually_temporal ns.tendsto
    (slant_temporal (by norm_num) p.ne_sp₀)
  have nA := h.near_tailA p
  have nc : Near (𝓝 (-1)) (pair (r.tailI I d y) (Y (r.tailA A d y))) :=
    h.flatI_Y y₀ ▸ near_pair (h.near_tailI p)
      (nA.map_nhds (cd_Y (k := ∞) contDiffAt_id h.flat_good.det).continuousAt)
  have nb : Near (𝓝 (-1))
      (bil (metric (r.tailA A d y))⁻¹ (slant 0.4 y) (grad (omegaOf (r.tailI I d)) y)) := by
    have e : bil (metric r.flat)⁻¹ (slant 0.4 y₀) (eta 4 *ᵥ y₀) = -1 := by
      rw [h.flat_metric, inv_eta, bil, mulVec_mulVec, eta_mul_eta, one_mulVec, slant_dot_self]
      simpa [gap] using congrArg Neg.neg e₀
    rw [← e]
    exact ((near_metric nA).tendsto.matrix_inv h.flat_good.det).bil ns.tendsto (h.near_tailGrad p)
  have neg := (((Near.const (-2)).mul nc).add ((Near.const 3).mul nb)).ev_lt
    (.const 0) (by norm_num)
  have R : rad (sp y₀) < 4 := by
    have hlo := gap_lower p.shadow
    have hlt : 0.25 < 0.4 - r.wall := by linarith only [h.wall_lt, h.a_lt]
    linarith only [hlo, e₀, mul_lt_mul_of_pos_right hlt p.shadow.1]
  have bu := (h.near_tailOmega p).ev_lt (.const 10) (by
    linarith only [pow_lt_pow_left₀ R (rad_nonneg _) (show (2 : ℕ) ≠ 0 by decide), sq_nonneg (y₀ 0)])
  have lt : Ev (-rad (sp y) < y 0) := by
    filter_upwards [hi, p.inside_iff h.toGood] with _ hi h using h.mp hi
  filter_upwards [p.pos, p.ne_sp, he, p.cd_ζ h.toGood, h.sectionAt (p.K h.toGood),
    h.tailSection p, h.transfer p, h.tail_pos p lt, bu, ht, nb.ev_lt (.const 0) (by norm_num), neg]
    with _ hd hy he hc s s' tr hp bu ht nb neg
  have htD : topTime - r.ζ d y 0 = d := by rw [Rig.ζ_time _ hd, he, mul_one]
  have hb : ContDiffAt ℝ ∞ (barrier I) (r.ζ d y) :=
    ((cd_omegaOf s.cd).pow 2).div
      ((contDiffAt_const.sub (contDiff_apply ℝ ℝ 0).contDiffAt).pow 3)
      (pow_ne_zero _ (htD.trans_ne hd.ne'))
  unfold EndTest
  rw [Rig.barrier_ζ I hd, he, one_pow, div_one, htD]
  refine ⟨mul_pos hd (sq_pos_of_pos hp), ?_, hb, ?_⟩
  · rw [mul_comm 100]
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bu hp.le (by decide)) hd
  rw [← tr.temporal_grad_iff (hb.differentiableAt (by simp)) (hc.differentiableAt (by simp))]
  simp only [Rig.barrier_ζ I hd]
  rw [grad_const_mul, grad_barrier s'.diff_Ω hy he]
  refine ((temporal_add tr.sliced'.good ht hp ?_ nb neg).smul (by positivity)).smul hd
  have b := bil_inverse_pd_omegaOf ⟨s'.sk, tr.sliced'.det_ne⟩ s'.diff s'.par
  rw [s'.pair_zero, zero_sub, ← neg_mul, ← neg_mul] at b
  exact b

lemma end_barrier :
    Ev (∃ B u, u < topTime ∧ ∀ z ∈ r.K, z ∈ inside → u < z 0 → EndTest A B z) := by
  have : Ev (∀ z ∈ r.K, z ∈ inside → topTime - ε < z 0 → EndTest A (barrier I) z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hi => ev_imp.mpr fun hlo => ?_
    have l : Near (𝓝 topTime) (topTime - ε) := by
      simpa using (Near.const topTime).sub (near_zero_iff.mpr h.tiny)
    have ht : Near (𝓝 topTime) (z 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' l.tendsto (Near.const _).tendsto
        (hlo.mono fun h => h.le) (hi.mono fun h => h.2.le)
    obtain ⟨d, y, y₀, p, he, eq⟩ := h.exists_tailPoint hz ht
    have hm : Ev (r.ζ d y ∈ inside) := by
      filter_upwards [hi, eq] with _ hi eq using eq ▸ hi
    filter_upwards [eq, h.tail_barrier p he hm] with _ eq b using eq.symm ▸ b
  filter_upwards [this, h.pos] with _ hb hp using ⟨_, _, sub_lt_self _ hp, hb⟩

lemma cap (hl : Ev (Lasts r A)) : Ev (CapFields r A I) := by
  filter_upwards [h.sol, h.positive_K, h.end_barrier, hl] with _ s hp hb hl
  exact ⟨s, fun _ hz => hp _ hz.1 hz.2, hb, hl⟩

end Perturb

/-- The center as zero perturbation, to give also the end barrier. -/
lemma Rig.Good.cap (hr : r.Good) : CapFields r r.A0 r.I0 := by
  obtain ⟨ε, ne⟩ := exists_near (𝓝[>] (0 : ℝ))
  have p : Perturb r r.A0 ε r.I0 := {
    toGood := hr
    fields := .of_forall fun z hz => (hr.cap0.regular z hz).mono
      fun _ q => ⟨q.1.cd, q.1.good.sk⟩
    pos := ne.ev self_mem_nhdsWithin
    tiny := near_zero_iff.mp (ne.mono nhdsWithin_le_nhds)
    bulkA := by
      intro _ _ _
      simp only [sub_self, norm_zero]
      exact ⟨.zero, fun _ => .zero⟩
    lateA := by
      intro _ _ _ _
      simp only [sub_self, norm_zero]
      exact ⟨.zero, fun _ _ => .zero⟩
    sol := .of_forall hr.cap0 }
  refine ev_const.mp (p.cap (.of_forall ?_))
  intro _ d y y₀ _
  simp only [sub_self]
  exact ⟨.zero, fun _ _ => .zero⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
