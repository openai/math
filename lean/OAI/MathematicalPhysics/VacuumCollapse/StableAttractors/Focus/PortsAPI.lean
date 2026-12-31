module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.EvalPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusBoothConsole -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth.BoothTrial -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FinishScore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilMaps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.WaveEinsteinTwin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

-- internal

/-!
# Actual readings vs plotted ports

[V] K. This file finishes the FIR argument,
comparing actual readings to plotted ports (and to a formal series receipt),
then proving the acceleration bridge for the Mock evaluation.

API (in `Focus`, exposed at end of file):

* `codes_bound`: subpower formal port coefficients at standard ticks.
* `ports_eq_plot`: formal circle-mean readings capture actual
  oscillatory readings to all orders.
* `ports_match`: comparison also with an evaluated port series.
* `drift`: actual lab settings drift at the required rate.
* `baked`: small driven residual of the evaluation (in the aligned
  chart with formal ports) suffices for small true residual.

Proof organization:

* `Reads.compare` permits an input discrepancy consisting of negligible error
  and quiet oscillations.
* `Live`: Mock with standard assumptions. At fine values of the variation
  parameter, the metric over the sensor patch is exactly the plotted ripple
  (`metric_eq`). We apply the comparison result twice: first on metric channels;
  then, feeding in that result, on constraint channels. This gives negligible
  discrepancy in frozen settings, upgraded to all derivatives using a priori
  bounds (`lab_diff`). Hence the drift bound, and (actual) ports agreement.
* `Session`: exact regularity on the evaluation. `landing`: decoding the actual
  numerator (using actual ports) recovers the lab residual through the first
  variation.
* `strike_pair`: compare driven residuals in scaled variables up to first
  variation. Used to transfer negligibility from the series to the actual
  lab residual (`Live.baked`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

noncomputable section

open scoped Accelerate FastAdditive
open Aug ER Veil Set Filter Topology
open Source (Config)

variable {c : Config}

-- begin internal

namespace Booth
open scoped Dominance

variable {j : Job c} {v : j.Venue} {K : Scale}
local notation "k" => (K.val)

open Gauge
open Bake (first fast)

variable (K) in
lemma fourth : Ev (a k ^ 4 = k⁻¹) := by
  evt []
  rw [a, ← Real.rpow_mul_natCast K.pos.le, ← Real.rpow_neg_one]
  norm_num

/-! ## Weak convergence against channels -/

section
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : (Pt → ι → ℝ) → Pt → F} {u v w : ℋ (Pt → ι → ℝ)} {s : ℋ ℝ}

lemma Reads.compare (hL : Reads j L)
    (hu : Ev (ContinuousOn u (patch j)))
    (hv : Ev (ContinuousOn v (patch j)))
    (hs : K.g.Dom s 1) (hw : QuietTest K (patch j) w)
    (he : ∀ y : ℋ Pt, Ev (y ∈ patch j) → ∀ b : ℝ,
      K.g.Dom (u y - (v y + s • w y)) (k^b)) (x : ℋ Pt) (b : ℝ) :
    K.g.Dom (L u x - L v x) (k^b) := by
  have hh : K.g.Dom (L (u - (v + s • w)) x) (k^b) :=
    ((hL.reader K).sym (u := fun [Cur] => u - (v + s • w))
      (fun y hy => he y (hy.mono fun h => h.1) b)).val
  have hq : K.g.Dom (L w x) (k^b) := by
    simpa only [View.all, one_mul] using ((hL.reader K).sensitive hw 0 b x trivial).val
  have hq' : K.g.Dom (s • L w x) (k^b) := by
    simpa using hs.smul hq
  refine (hh.add hq').congr ?_
  evt [hu, hv, hw.continuous] with hu hv hw
  have hsw : ContinuousOn (s • w) (patch j) := continuousOn_const.smul hw
  rw [hL.sub hu (hv.add hsw), hL.add hv hsw, hL.smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  abel

end

lemma field_cont {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {S : Set E}
    (h : ∀ y : ℋ E, Ev (y ∈ S) → UCAt ⊤ f y) :
    Ev (ContinuousOn f S) :=
  Ev.forall_imp.mpr fun y hy => (h y hy).continuous.mono fun hy => hy.continuousWithinAt

lemma Fine.invK : Fine K.g k⁻¹ := by
  apply Fine.of_lo
  dominance

variable {x : ℋ Pt} {y : ℋ ℝ}

lemma Fine.dial (hy : Fine K.g y) : Fine K.g (a k, y) :=
  Fine.a_fine.prod hy

lemma Fine.dial_sym (hy : Fine K.g y) :
    K.g.Sym ⊤ (fun t => (a k, t)) y 1 1 := by
  refine Drift.sym ?_ hy.dial.dom
  exact (Drift.const _).prodMk .id

lemma slice :
    K.g.Fits ⊤ (fun z => ((a k, z.1), z.2)) (y, x) 1 1 :=
  (((Drift.const _).prodMk Drift.id.fst).prodMk Drift.id.snd).fits_one

lemma fast_one (K : Scale) (ι : Type) :
    (fun [Cur] => fast K (1 : ℋ (ι → ℝ))) = (fun [Cur] _ => K.val) := by
  funext _ i
  exact mul_one _

structure Live (v : j.Venue) (K : Scale) (m : ℋ (Mock c)) : Prop where
  base : Base j
  sound : v.Sound
  played : ∃ pin, Mock.Basic v K pin m

variable {m : ℋ (Mock c)}

namespace Live
variable (h : Live v K m)
include h

lemma console : Console v K m.scroll :=
  ⟨h.base, h.sound, h.played.choose_spec.packed⟩

variable [c.Ready]

local notation "P" => (m.play j k)
local notation "Q" => (fun t => m.scroll.eval (a k, t))

variable (hy : Fine K.g y) (hx : Ev (x ∈ patch j))
include hy hx

lemma metric_eq :
    Ev (∀ᶠ z : ℝ × Pt in 𝓝 (y, x),
      (P z.1).g z.2 = (Q z.1).g z.2 + k⁻¹ • (Q z.1).u (k * (Q z.1).angle z.2) z.2) := by
  have hr : Rig K.g y x (fun t => (Q t).psi) :=
    (h.console.rig hy.dial hx).reparam (σ := fun t => (a k, t)) hy.dial_sym
  evt [hr.drift.uc.continuous, h.console.exterior hy.dial hx, h.played.choose_spec.exterior]
    with hc ho he
  filter_upwards [hc.eventually (mem_interior_iff_mem_nhds.mp ho)] with z hz
  change pullTen (Q z.1).psi (m.metric z.1) z.2 = _
  rw [Monitor.g, Monitor.u, carryTensor_eq, carryTensor_eq, carryTensor_eq, he z.1 hz]
  rw [← map_smul, ← map_add]
  rfl

lemma g_sym :
    K.g.Sym ⊤ (fun z => (P z.1).g z.2) (y, x) (fun _ => k) 1 := by
  rw [← fast_one]
  have d := slice (K := K) (y := y) (x := x)
  have ht := Bake.fits_phase (d.postSym (h.console.angle_sym hy.dial hx))
  have dd := Bake.fits_fast d
  have hg := dd.postSym (h.console.g_sym hy.dial hx)
  have path := dd.prodMk ht
  rw [Sum.elim_one_one] at path
  have hu := path.postSym (h.console.u_sym hy.dial hx _)
  exact (hg.add ((Sym.const Fine.invK.dom).unit_smul hu)).congr (h.metric_eq hy hx)

lemma g_good : Nondegenerate ((P y).g x) := by
  obtain ⟨_, hg, hd⟩ := h.console.gu_good hy.dial hx Fine.invK (k * (Q y).angle x)
  exact ⟨_, hg.congr_ev ((h.metric_eq hy hx).mono fun he => he.self_of_nhds.symm), hd⟩

omit hx in section

lemma meter : Meter j K k y (fun t => (P t).g) :=
  ⟨h.base, by dominance, fun _ => h.g_sym hy, fun _ => h.g_good hy⟩

lemma metric_read {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : TenF → Pt → F} (hL : Reads j L) (x : ℋ Pt) (b : ℝ) :
    K.g.Dom (L (P y).g x - L (Q y).g x) (k^b) := by
  refine hL.compare (field_cont fun _ hx => (h.g_sym hy hx).curryR.uc)
    (field_cont fun _ hx => (h.console.g_sym hy.dial hx).curryR.uc)
    Fine.invK.dom (h.console.blip_centered hy.dial).quiet (fun _ hx _ => Dom.zero.congr ?_) x b
  evt [h.metric_eq hy hx] with he
  exact (sub_eq_zero.mpr he.self_of_nhds).symm

lemma gauge_dom (x : ℋ Pt) (b : ℝ) :
    K.g.Dom (gauge j (P y).g x - gauge j (Q y).g x) (k^b) := by
  simpa only [gauge, add_sub_add_left_eq_sub] using h.metric_read hy h.base.ia x b

end

/-! The constraint read contains a gauge-channel discrepancy; the
metric-gradient terms agree exactly. -/

omit h hy hx [c.Ready] in
lemma constraint_agree (j : Job c) {q : Monitor c} {g : TenF} {p : Pt}
    {l : ℝ} (hl : l ≠ 0)
    (he : g =ᶠ[𝓝 p] fun z => q.g z + l⁻¹ • traceOn l q.angle (blip q) z)
    (hg : DifferentiableAt ℝ q.g p)
    (ha : DifferentiableAt ℝ q.angle p)
    (hu : DifferentiableAt ℝ (blip q) (p, l*q.angle p)) :
    j.base.law.C g p - q.constraint j l⁻¹ (p, l*q.angle p) =
      conL (g p) (0, gauge j g p - gauge j q.g p) := by
  have ht : DifferentiableAt ℝ (traceOn l q.angle (blip q)) p :=
    hu.comp (f := fun z => (z, l*q.angle z)) p
      (differentiableAt_id.prodMk (ha.const_mul _))
  have ht' : DifferentiableAt ℝ (fun z => l⁻¹ • traceOn l q.angle (blip q) z) p :=
    ht.const_smul l⁻¹
  let θ := l*q.angle p
  have val : g p = q.g p + l⁻¹ • q.u θ p := he.eq_of_nhds
  have grad : grad4 g p =
      grad4 q.g p + q.angular θ p + l⁻¹ • grad4 (q.u θ) p := by
    funext i
    simp only [grad4, Pi.add_apply, Pi.smul_apply]
    rw [pd_congr i he, pd_add i hg ht', pd_smul i (differentiableAt_const _) ht,
      Suppress.pd_trace l ha hu, pd_const, zero_smul, smul_add, smul_smul,
      inv_mul_cancel_left₀ hl, zero_add, ← add_assoc, add_right_comm]
    rfl
  rw [law_C, q.constraint_eq, ← val, ← grad, ← map_sub, Prod.mk_sub_mk, sub_self]

lemma constraint_dom (b : ℝ) :
    K.g.Dom (j.base.law.C (P y).g x -
      (Q y).constraint j (a k^4) (x, k*(Q y).angle x)) (k^b) := by
  have hc := h.console.blip_centered hy.dial
  have hd := h.g_good hy hx
  have hs : K.g.Dom (conL ((P y).g x)) 1 := by
    obtain ⟨_, hg, hd⟩ := hd
    exact (hg.post (conL_cat hd).continuousAt).dom.of_ordinary
  rw [show (fun [Cur] => k^b) = (fun [Cur] => 1 * k^b) by simp]
  refine (hs.eval (Dom.zero.prodMk (h.gauge_dom hy x b))).congr ?_
  evt [fourth K, h.metric_eq hy hx,
    (h.console.g_sym hy.dial hx).curryR.uc.diff le_top, (hc.phase x hx).uc.diff le_top,
    (hc.sym x hx (k*(Q y).angle x)).uc.diff le_top] with hk he hg ha hu
  symm
  rw [hk]
  refine constraint_agree j K.pos.ne' ?_ hg ha hu
  exact (continuousAt_const.prodMk continuousAt_id).eventually he

omit hx

lemma constraint_read (x : ℋ Pt) (b : ℝ) :
    K.g.Dom (j.base.law.ic (j.base.law.C (P y).g) x -
      j.base.law.ic ((Q y).signal j (a k^4)) x) (k^b) := by
  refine h.base.ic.compare (field_cont fun _ hx => ((h.meter hy).C_sym hx).curryR.uc)
    (field_cont fun _ hx => (h.console.signal_sym hy.dial hx).curryR.uc) Dom.refl
    (h.console.hiss_centered hy.dial).quiet ?_ x b
  intro z hz d
  simp only [traceOn, hiss, one_smul, add_sub_cancel]
  exact h.constraint_dom hy hz d

lemma lab_dom (x : ℋ Pt) (b : ℝ) :
    K.g.Dom (lab (P y).frozen x - lab (m.scroll.frozen j (a k, y)) x) (k^b) := by
  change K.g.Dom (lab (j.base.law.freeze (P y).g) x - _) _
  simp only [Scroll.frozen, lab_freeze, lab_monitor, feedback, Prod.mk_sub_mk, sub_self]
  refine (h.gauge_dom hy x b).prodMk (Dom.zero.prodMk ?_)
  refine ((h.metric_read hy h.base.cap x b).sub (h.constraint_read hy x b)).congr ?_
  evt []
  symm
  rw [sub_sub_sub_comm, add_sub_add_left_eq_sub]

omit hy in
lemma off_tube {p : Pt} {r : ℝ} (hr : 0.4 < r) (hp : p ∉ Cyl.tube r) :
    ∀ᶠ z in 𝓝 p, z ∉ patch j :=
  Eventually.mono ((Cyl.tube_closed _).isOpen_compl.mem_nhds hp) fun _ hz hz' =>
    hz ((tube_germ (h.base.patch_small hz') hr).self_of_nhds)

lemma lab_expensive (x : ℋ Pt) :
    K.g.Sym ⊤ (fun z => lab (P z.1).frozen z.2 - lab (m.scroll.frozen j (a k, z.1)) z.2)
      (y, x) (fun _ => k) k := by
  by_cases ht : Ev (x ∈ Cyl.tube 1)
  · have hk := (h.meter hy).cost
    refine ((h.meter hy).freeze_sym ht).sub ?_
    exact (((slice (x := x) (y := y)).postSym
      (h.console.lab_sym hy.dial ht)).cost (fun _ => hk)).mono hk
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr ht] with ht
    filter_upwards [continuousAt_snd.eventually (h.off_tube (by norm_num) ht)] with z hz
    change lab (j.base.law.freeze (P z.1).g) z.2 - _ = _
    rw [Scroll.frozen, lab_freeze, lab_monitor, h.base.feedback_off _ _ hz,
      h.base.feedback_off _ _ hz, sub_self]

omit hy

lemma lab_diff (x : ℋ Pt) (b : ℝ) :
    K.g.Sym ⊤ (fun z => lab (P z.1).frozen z.2 - lab (m.scroll.frozen j (a k, z.1)) z.2)
      (0, x) 1 (k^b) := by
  rw [show (fun [Cur] => k^b) = (fun [Cur] => k^b*1) by simp]
  refine Bake.deflate (fun d => ?_) b
  simp only [mul_one, fast_one]
  have hk : Ev (k ≠ 0) := Ev.all K.pos.ne'
  have fine (z : ℋ (ℝ × Pt)) (hz : K.g.Box (fun _ => k) (z-(0, x)) 1) :
      Fine K.g z.1 := by
    apply Fine.invK.mono
    have ht := (Box.iso hk).mp hz
    simp only [mul_one] at ht
    apply (ht.trans .self_norm).mono_left
    evt []
    exact le_max_of_le_left (by simp)
  refine renew_box (fun _ => hk) ⟨1-d, fun z hz => (h.lab_expensive (fine z hz) z.2).mono ?_⟩
    (fun z hz => h.lab_dom (fine z hz) z.2 d)
  dominance

lemma drift (hq : ∀ n ≤ j.order, Ev (Quiet v ⟨n, false⟩ m.scroll)) (x : ℋ Pt) :
    K.g.Sym ⊤ (lab (P 0).frozen - lab j.base.frozen) x 1 (j.drift k) := by
  by_cases ht : Ev (x ∈ Cyl.tube 0.6)
  · have plot := h.console.drift hq ht
    have actual := (h.lab_diff x (-(1/4 : ℝ) * ((j.order+1 : ℕ) : ℝ))).curryR
    refine ((actual.mono ?_).add plot).congr ?_
    · apply Dom.refl.congr
      evt []
      rw [Job.drift, a, ← Real.rpow_mul_natCast K.pos.le]
    · evt []
      exact Eventually.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr ht] with ht
    filter_upwards [h.off_tube (by norm_num) ht] with z hz
    change lab (j.base.law.freeze (P 0).g) z - lab (j.base.law.freeze j.base.g) z = 0
    rw [lab_freeze, lab_freeze, h.base.feedback_off _ _ hz, h.base.feedback_off _ _ hz, sub_self]

/-! ## Aligned ports -/

lemma forward (hw : Ev (x ∈ j.base.D)) :
    Rig K.g (0 : ℋ ℝ) x (fun t => (P t).phi) ∧ Ev ((P 0).phi x ∈ Cyl.tube 1) := by
  have hf : Fine K.g (0 : ℋ ℝ) := Fine.zero
  obtain ⟨hr, ht⟩ := h.console.forward hf.dial hw
  exact ⟨hr.reparam (σ := fun t => (a k, t)) hf.dial_sym, ht⟩

variable {r : ℋ Target} (hr : Admissible j K r)
include hr

lemma ports_diff (hw : Ev (x ∈ j.base.D)) (b : ℝ) :
    K.g.Sym ⊤ (fun z => m.ports j k r z.1 z.2 - m.scroll.ports j r (a k, z.1) z.2)
      (0, x) 1 (k^b) := by
  obtain ⟨hf, ht⟩ := h.forward hw
  have hd := slice (y := 0) (x := (P 0).phi x) (K := K)
  refine (hf.send_diff
    (u := fun t => lab (m.scroll.frozen j (a k, t)))
    (v := fun t => lab (P t).frozen)
    (r := fun t => (a k^4 * t) • r.fields)
    (hd.postSym (h.console.lab_sym Fine.zero.dial ht))
    (hd.postSym (Console.target_sym Fine.zero.dial hr _))
    (h.lab_diff _ b)).congr ?_
  evt [fourth K] with hk
  apply Eventually.of_forall
  intro z
  change r.pack (z.1 * k⁻¹) (P z.1).phi (P z.1).frozen z.2 -
    r.pack (a k^4 * z.1) (P z.1).phi (m.scroll.frozen j (a k, z.1)) z.2 = _
  rw [← hk, mul_comm z.1, pack_eq, pack_eq]

lemma ports_plot (hw : Ev (x ∈ j.base.D)) :
    K.g.Sym ⊤ (fun z => m.scroll.ports j r (a k, z.1) z.2)
      (0, x) 1 1 :=
  (slice (y := 0)).postSym (h.console.ports Fine.zero.dial hr hw)

lemma ports_sym (hw : Ev (x ∈ j.base.D)) :
    K.g.Sym ⊤ (fun z => m.ports j k r z.1 z.2) (0, x) 1 1 := by
  have hh := h.ports_diff hr hw 0
  simp only [Real.rpow_zero] at hh
  simpa only [sub_add_cancel] using hh.add (h.ports_plot hr hw)

variable {d : ℋ Codes}

omit h hr [c.Ready] in
lemma receipt_sym (hd : Receipt j K r m.scroll d) (hx : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (fun z => Book.eval (a k, z.1) d z.2) (0, x) 1 1 :=
  slice.postSym (receipt_est hd hx Fine.zero.dial)

lemma receipt_diff (hd : Receipt j K r m.scroll d) (hx : Ev (x ∈ j.arena)) (b : ℝ) :
    K.g.Sym ⊤ (fun z => m.ports j k r z.1 z.2 - Book.eval (a k, z.1) d z.2)
      (0, x) 1 (k^b) (first _) := by
  have hu := h.ports_diff hr (hx.mono fun hx => hx.1) b
  simpa only [sub_add_sub_cancel] using
    (hu.mask le_top).add (h.console.compare_receipt hr hd hx b)

end Live

lemma split_variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ℝ × Pt → E)} {c : ℋ (Fin 4 → ℝ)} {b : ℋ ℝ}
    (h : K.g.Sym ⊤ f (0, x) (Sum.elim 1 c) b (first _)) :
    K.g.Sym ⊤ (fun z => f (0, z)) x c b ∧
    K.g.Sym ⊤ (fun z => deriv (fun t => f (t, z)) 0) x c b :=
  ⟨Bake.get_value h, by simpa using Bake.get_var h⟩

/-! ## Exact regularity for the Mock evaluation -/

/-- Properties needed for identities as germs of the variation parameter. -/
structure Session (j : Job c) (m : Mock c) (w : ℝ) : Prop where
  base : Base j
  slots : COn ⊤ (fun z : ℝ × ℝ => (m.play j w z.1).slots z.2) univ
  charts : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ t, ((m.play j w y).slots t).pose.Valid
  metric (x : Pt) (_ : x ∈ j.arena) : Joint m.metric x
  temporal (x : Pt) (_ : x ∈ j.arena) : Temporal (tensor (m.metric 0) x)
  readers : MapsTo (m.play j w 0).psi (patch j) j.arena
  tube : MapsTo (m.play j w 0).phi j.base.D (Cyl.tube 1)

namespace Session
variable {m : Mock c} {w : ℝ} (h : Session j m w) {x : Pt}
local notation "P" => (m.play j w)
include h

lemma φ (x : Pt) : Chart (fun y => (P y).phi) x :=
  chart_path true (s := fun y => (P y).slots) (h.slots _ trivial) (h.charts.self_of_nhds _)

lemma ψ (x : Pt) : Chart (fun y => (P y).psi) x :=
  chart_path false (s := fun y => (P y).slots) (h.slots _ trivial) (h.charts.self_of_nhds _)

lemma ψφ (x : Pt) : (P 0).psi ((P 0).phi x) = x :=
  move_move true (h.charts.self_of_nhds _) _

lemma cancel : ∀ᶠ t in 𝓝 (0 : ℝ), (P t).pull = m.metric t := by
  filter_upwards [h.charts] with t ht
  funext x
  refine pull_cancel true (z := (P t).slots) ?_ (ht _) _
  exact (h.slots _ trivial).right.lower le_top

lemma metric_lab (hx : (P 0).psi x ∈ j.arena) : Joint (fun t => (P t).g) x :=
  (h.ψ x).pull (h.metric _ hx)

lemma lab_temporal (hx : (P 0).psi x ∈ j.arena) : Temporal (tensor (P 0).g x) := by
  have ch : Ray.ChartAt 0 (P 0).psi x :=
    ⟨(h.ψ x).reg.right.lower le_top, Eventually.of_forall ((h.ψ x).time 0), (h.ψ x).det⟩
  change Temporal (tensor (pullTen (P 0).psi (m.metric 0)) x)
  rw [tensor_pullTen]
  exact ch.temporal (h.temporal _ hx)

lemma audible : Audible j (fun t => (P t).g) :=
  ⟨fun _ hx => h.metric_lab (h.readers hx), fun _ hx => h.lab_temporal (h.readers hx)⟩

variable [c.Ready]

lemma solid (hx : x ∈ j.base.D) : Solid (fun t => (P t).frozen) ((P 0).phi x) :=
  h.audible.freeze h.base (h.tube hx)

lemma ports (hx : x ∈ j.base.D) {r : Target} (hr : COn ⊤ r.fields univ) :
    Joint (m.ports j w r) x := by
  unfold Mock.ports
  simp only [pack_eq]
  refine (h.φ x).send_reg (h.solid hx) ?_
  exact (contDiffAt_fst.mul contDiffAt_const).smul ((hr _ trivial).comp _ contDiffAt_snd)

end Session

variable [c.Ready]

namespace Live
variable (h : Live v K m)
include h

lemma temporal_limit (hx : Ev (x ∈ j.arena)) :
    Bake.TrueMet (m.metric 0 x) :=
  Bake.TrueMet.transfer (h.base.deck.pull_origin (hx.mono fun hx => h.base.valid.small hx.1)).2
    (h.played.choose_spec.small x hx)

lemma session : Ev (Session j m k) := by
  have ht : Ev (∀ x ∈ j.arena, Temporal (tensor (m.metric 0) x)) :=
    Ev.forall_imp.mpr fun _ hx => (h.temporal_limit hx).temp
  have hv : Ev (∀ y : ℝ, ‖y‖ ≤ a k → ∀ t, ((m.play j k y).slots t).pose.Valid) :=
    Ev.forall_imp.mpr fun _ hy =>
      h.console.slots.valid (Fine.of_a hy).dial
  have hr : Ev (MapsTo (m.play j k 0).psi (patch j) j.arena) :=
    Ev.forall_imp.mpr fun _ hx => h.console.arena Fine.zero.dial hx
  have hs : Ev (MapsTo (m.play j k 0).phi j.base.D (Cyl.tube 1)) :=
    Ev.forall_imp.mpr fun _ hx => (h.forward hx).2
  evt [ht, hv, hr, hs, h.console.packed.neat, h.played.choose_spec.smooth] with ht hv hr hs hn hg
  refine ⟨h.base, fun z _ => ?_, ?_, fun x hx => hg _ ⟨trivial, hx⟩, ht, hr, hs⟩
  · exact (hn.slots_c (a k, z.1) z.2).comp z
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  · exact (continuousAt_id.norm.eventually (ge_mem_nhds
      (by simp only [id, norm_zero]; exact Real.rpow_pos_of_pos K.pos _))).mono hv

end Live

/-! ## Decoding: from actual numerator to lab residual -/

def played (G : TenF) (x : Pt) (p : Ports ℝ) :=
  driven (p.input G x) p.drive

open Bake.Canvas (den den_ne den_reg)

def release (z : Mat 4 × T2) : T2 →L[ℝ] T2 :=
  (den z.2)⁻¹ • carryTensor z.1.inv

lemma release_played (G : TenF) (x : Pt) (p : Ports ℝ)
    (hg : Temporal (tensor G x)) (J : Mat 4) :
    release (J, G x) (played G x p) =
      carryTensor J.inv (Inp.localF (p.input G x) - p.drive) := by
  rw [release, smul_apply, played, driven, Inp.num_eq (j := p.input G x) hg, ← smul_sub, map_smul]
  exact inv_smul_smul₀ (den_ne (g := G x) hg) _

section
variable {x : Pt}

lemma bias_input (d : ℝ) {r : Target} {f : Frozen}
    (hr : CAt 1 r.frozen.a x) (hf : CAt 1 f.a x) (g : TenF) :
    (r.bias d f).input g x = f.input g x - d • r.frozen.input 0 x := by
  have hb : grad4 (r.bias d f).a x = grad4 f.a x - d • grad4 r.frozen.a x := by
    have ha : CAt 1 (d • r.frozen.a) x := contDiffAt_const.smul hr
    rw [eq_sub_iff_add_eq, ← Pi.smul_apply, ← grad4_smul]
    have hh : CAt 1 (f.a - d • r.frozen.a) x := hf.sub ha
    simpa only [sub_add_cancel] using! (grad4_add hh ha).symm
  have hd : (r.bias d f).data x = f.data x - d • r.frozen.data x := by
    rw [Frozen.data, hb]
    funext i
    cases i <;> rfl
  rw [Frozen.input, Frozen.input, Frozen.input, hd, grad4_zero, hes4_zero]
  funext i
  cases i <;> simp [Inp.mk]

lemma pack_release {φ : VecF} {g : TenF} {r : Target} {f : Frozen} (d : ℝ)
    (hr : CAt 1 r.frozen.a (φ x)) (h : Lands φ g f x) :
    release (jac φ x, pullTen φ g x)
      (played (pullTen φ g) x (r.pack d φ f x)) =
        Inp.localF (f.input g (φ x) - d • r.frozen.input 0 (φ x)) - d • r.acc (φ x) := by
  have hj := h.chart.det
  have hG : Temporal (tensor (pullTen φ g) x) := by
    rw [tensor_pullTen]
    exact h.chart.temporal h.temporal
  have hs : Lands φ g (r.bias d f) x :=
    { h with aux := h.aux.sub (contDiffAt_const.smul hr) }
  rw [release_played _ _ _ hG]
  change carryTensor _ ((pullFrozen φ (r.bias d f)).F (pullTen φ g) x -
    d • pullTen φ r.acc x) = _
  rw [hs.natural,
    carryTensor_eq, carryTensor_eq, ← map_smul, ← map_sub, carryTensor_inv hj,
    ← bias_input d hr h.aux]
  rfl

end

/-! ### The target force through the first variation only -/

section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def ThroughFirst (f g : ℝ → Y) : Prop := f 0 = g 0 ∧ deriv f 0 = deriv g 0

/-- Passing a target through F at cost of second-order variation errors. -/
lemma target_velocity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Y} {f g : ℝ → Y}
    {u v : ℝ → E} {a : ℝ → Y} {d : ℝ → ℝ}
    (hf : f =ᶠ[𝓝 0] fun t => F (u t) -
      d t • (a t + fderiv ℝ F (u t) (v t)))
    (hg : g =ᶠ[𝓝 0] fun t => F (u t - d t • v t) - d t • a t)
    (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0)
    (ha : DifferentiableAt ℝ a 0) (hd : DifferentiableAt ℝ d 0)
    (hz : d 0 = 0) (hs : CAt ⊤ F (u 0)) :
    ThroughFirst f g := by
  have hb : DifferentiableAt ℝ (fun t => fderiv ℝ F (u t) (v t)) 0 := by
    apply DifferentiableAt.clm_apply _ hv
    exact (hs.fderiv_right (m := 1) (by decide) |>.differentiableAt (by decide)).comp 0 hu
  constructor
  · rw [hf.eq_of_nhds, hg.eq_of_nhds]
    simp [hz]
  rw [hf.deriv_eq, hg.deriv_eq]
  have h₁ := ((hs.diff le_top).hasFDerivAt.comp_hasDerivAt 0 hu.hasDerivAt).sub
    (hd.hasDerivAt.smul (ha.add hb).hasDerivAt)
  have hs₂ : HasFDerivAt F (fderiv ℝ F (u 0)) ((u - d • v) 0) := by
    simpa [hz] using (hs.diff le_top).hasFDerivAt
  have h₂ := (hs₂.comp_hasDerivAt 0
    (hu.hasDerivAt.sub (hd.hasDerivAt.smul hv.hasDerivAt))).sub
      (hd.hasDerivAt.smul ha.hasDerivAt)
  refine h₁.deriv.trans (Eq.trans ?_ h₂.deriv.symm)
  simp only [hz, zero_smul, Pi.add_apply, smul_add, zero_add, map_sub, map_smul]
  abel

end

lemma Joint.diff_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Pt} {f : ℝ → Pt → F} (hf : Joint f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun t => f t y) 0 := by
  have h : CAt 1 (Function.uncurry f) (0, x) := hf.lower le_top
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    (h.ev (by decide))] with y hy
  exact hy.left.diff le_rfl

/-- Numerator with actual ports. -/
def performed (m : Mock c) (j : Job c) (w : ℝ) (r : Target) (z : ℝ × Pt) :=
  played (m.metric z.1) z.2 (m.ports j w r z.1 z.2)

def decoder (m : Mock c) (j : Job c) (w : ℝ) (z : ℝ × Pt) :=
  release (jac (m.play j w z.1).phi z.2, m.metric z.1 z.2)

namespace Session
variable {m : Mock c} {w : ℝ} {x : Pt} {r : Target}

/-- Read back the decoded residual in lab through first variation. -/
lemma landing (h : Session j m w) (hx : x ∈ j.arena) (hr : COn ⊤ r.fields univ) :
    ∀ᶠ y in 𝓝 x, ThroughFirst
      (fun t => m.error j w r t y)
      (fun t => decoder m j w (t, y) (performed m j w r (t, y))) := by
  let P := m.play j w
  have hc := h.φ x
  have hp : (P 0).psi ((P 0).phi x) ∈ j.arena := by rwa [h.ψφ]
  have hg := h.metric_lab hp
  have hs := h.solid hx.1
  let u := fun t y => (P t).frozen.input (P t).g ((P t).phi y)
  let v := fun t y => r.frozen.input 0 ((P t).phi y)
  let a := fun t y => r.acc ((P t).phi y)
  let d := fun t => t * w⁻¹
  have hr' : Solid (fun _ => r.frozen) ((P 0).phi x) :=
    Joint.static (hr _ trivial).snd
  have hu : Joint u x := hc.reg.bind (hs.input hg)
  have hv : Joint v x :=
    hc.reg.bind (hr'.input (g := fun _ => 0) contDiffAt_const)
  have ha : Joint a x := hc.reg.post _ (hr _ trivial).fst
  have both := (hc.lands hg hs (h.lab_temporal hp)).and (continuousAt_fst.eventually h.cancel)
  rw [nhds_prod_eq] at both
  filter_upwards [(tendsto_prod_swap.eventually both).curry,
    hu.diff_near, hv.diff_near, ha.diff_near] with y hy hu hv ha
  have good : ∀ᶠ t in 𝓝 0, (u t y).Good :=
    hy.mono fun _ hh => Inp.good_of_temporal hh.1.temporal
  refine target_velocity (d := d) ?_ ?_ hu hv ha (differentiableAt_id.mul_const _)
    (zero_mul _) (Inp.localF_cAt good.self_of_nhds)
  · filter_upwards [good] with t ht
    rw [Inp.fderiv_localF ht]
    rfl
  · filter_upwards [hy] with t ht
    dsimp only [Prod.swap] at ht
    rw [performed, decoder, ← ht.2]
    exact pack_release _ ((hr _ trivial).snd.fst.of_le (by decide)) ht.1

end Session

/-! ## Scaling and acceleration -/

lemma driven_scale (p : Inp ℝ) (f : T2) (s : ℝ) :
    driven (Inp.scale s p) (s^2 • f) = s^2 • driven p f := by
  rw [driven, driven, Inp.num_scale, Inp.den_scale, smul_sub, smul_comm p.den]

abbrev Line := ℝ × Pt

def strike (g : ℝ → TenF) (p : Line → Ports ℝ) (z : Line) :=
  played (g z.1) z.2 (p z)

/-- Compare two port fields through the first variation.
Multiply the numerator by two powers of a constant small scale:
this corresponds to scaling each polynomial input by a power cost.
That scale must soak up the spatial derivative losses. -/
lemma strike_pair {g : ℋ (ℝ → TenF)} {C : ℋ (Unit ⊕ Fin 4 → ℝ)}
    {s d : ℋ ℝ} {p q : ℋ (Line → Ports ℝ)}
    (hs : K.g.Dom s 1)
    (hc : ∀ i, K.g.Dom (C (.inr i)) s⁻¹)
    (hg : K.g.Sym ⊤ (Function.uncurry g) (0, x) C 1)
    (hp : K.g.Twin ⊤ p q (0, x) C d (first _)) :
    K.g.Twin ⊤ (fun z => s^2 • strike g p z) (fun z => s^2 • strike g q z)
      (0, x) C d (first _) := by
  have h₁ : K.g.Sym ⊤ (fun z => s^1 • grad4 (g z.1) z.2) (0, x) C 1 :=
    ((Sym.const Dom.refl).smul (hg.drift.binGrad hc)).mono (by dominance only)
  have h₂ : K.g.Sym ⊤ (fun z => s^2 • hes4 (g z.1) z.2) (0, x) C 1 :=
    ((Sym.const Dom.refl).smul (hg.drift.binHes hc)).mono (by dominance only)
  have pow (n : ℕ) :
      K.g.Twin ⊤ (fun _ => s^n) (fun _ => s^n) ((0 : ℝ), x) C d (first _) :=
    .same (.const (by simpa using hs.pow n))
  let source : ℋ ((Line → Ports ℝ) → Line → Inp ℝ × T2) :=
    fun b z => (Inp.scale s ((b z).input (g z.1) z.2), s^2 • (b z).drive)
  simp only [strike, played, ← driven_scale]
  refine Twin.pi (driven.polyrel
    (K.g.pairRel (0, x) C d (source p) (source q) (first _)) Prod.fst 0 ?_ Prod.snd 0 ?_)
  · intro i
    cases i with
    | g i => exact (pow 0).mul (.same ((hg.apply i).mask le_top))
    | p i l => exact Twin.same (((h₁.apply i).apply l).mask le_top)
    | q i j l => exact Twin.same ((((h₂.apply i).apply j).apply l).mask le_top)
    | data i => exact (pow i.weight).mul (hp.apply (.setting i))
  · exact fun i => (pow 2).mul (hp.apply (.drive i))

lemma unscale {f : ℋ (Line → T2)} {C : ℋ (Unit ⊕ Fin 4 → ℝ)} {b s : ℋ ℝ}
    (hs : Ev (s ≠ 0))
    (h : K.g.Sym ⊤ (fun z => s • f z) (0, x) C b (first _)) :
    K.g.Sym ⊤ f (0, x) C (s⁻¹ * b) (first _) := by
  refine ((Sym.const Dom.refl).smul h).congr ?_
  evt [hs]
  exact Eventually.of_forall (fun _ => (inv_smul_smul₀ hs _).symm)

lemma release_cat {J : Mat 4} (hj : J.det ≠ 0) {g : T2} (hg : Temporal (unpack g)) :
    CAt ⊤ release (J, g) :=
  (((den_reg g).inv (den_ne hg)).comp (J, g) contDiffAt_snd).smul
    ((carryTensor_cat J.inv).comp (J, g) (CAt.matInv contDiffAt_fst hj))

namespace Live
variable (h : Live v K m) (hx : Ev (x ∈ j.arena))

abbrev cost (j : Job c) (x : Pt) : Unit ⊕ Fin 4 → ℝ := Sum.elim 1 (j.cost x)

include h hx

omit [c.Ready] in section

lemma unit_cap (i) : K.g.Dom (1 : ℋ ℝ) (cost j x i) := by
  cases i with
  | inl => exact Dom.refl
  | inr i => exact h.base.unit_cost (hx.mono fun hx => hx.2) i

lemma scaled_cost (i) : K.g.Dom (fast K (cost j x) (.inr i)) (j.ρ x/k)⁻¹ :=
  (h.base.cost_cap (P := K.g) (hx.mono fun hx => hx.2) i).mul_left k |>.trans (by dominance only)

end

lemma decoder_sym : K.g.Sym ⊤ (decoder m j k) (0, x) (fast K (cost j x)) 1 := by
  obtain ⟨_, hc, ht⟩ := h.temporal_limit hx
  obtain ⟨hf, -⟩ := h.forward (hx.mono fun hx => hx.1)
  obtain ⟨_, ha, hb⟩ := hf.cv
  have hj := Bake.inflate (hf.jac_sym.cost (h.unit_cap hx))
  exact (hj.prodMk (h.played.choose_spec.bound x hx)).drift.post_smooth_cv
    (ha.prodMk_nhds hc) (release_cat hb ht)

variable {r : ℋ Target} {d : ℋ Codes} (hr : Admissible j K r)
variable (hd : Receipt j K r m.scroll d)
include hr hd

/-- Transfer between actual and series numerator. -/
lemma compare (b : ℝ) :
    let A := fun [Cur] => performed m j k r
    let N := fun [Cur] => Function.uncurry (m.numerator k d)
    K.g.Sym ⊤ (fun z => A z - N z) (0, x) (fast K (cost j x)) (k^b / j.ρ x^100) (first _) ∧
    UCAt ⊤ N (0, x) := by
  intro A N
  have hrho := h.base.rho_unit (P := K.g) x
  have hs : K.g.Dom (j.ρ x/k) 1 := by dominance only [hrho]
  have hn : Ev ((j.ρ x/k)^2 ≠ 0) :=
    hx.mono fun hx => pow_ne_zero _ (div_ne_zero (h.base.rho_pos hx.2).ne' K.pos.ne')
  have tw : K.g.Twin ⊤ (fun z => (j.ρ x/k)^2 • A z) (fun z => (j.ρ x/k)^2 • N z)
      (0, x) (fast K (cost j x)) (k^(b-2)) (first _) :=
    strike_pair hs (h.scaled_cost hx) (h.played.choose_spec.bound x hx)
      (p := fun z => m.ports j k r z.1 z.2)
      (q := fun z => Book.eval (a k, z.1) d z.2)
      ⟨Bake.inflate (((h.ports_sym hr (hx.mono fun hx => hx.1)).mask le_top).cost (h.unit_cap hx)),
        Bake.inflate (((receipt_sym hd hx).mask le_top).cost (h.unit_cap hx)),
        Bake.inflate ((h.receipt_diff hr hd hx _).cost (h.unit_cap hx))⟩
  have δ := tw.sub_sym
  simp only [← smul_sub] at δ
  exact ⟨(unscale hn δ).mono (by dominance only [hrho]), (unscale hn tw.right).uc⟩

lemma baked
    (he : ∀ b : ℝ,
      K.g.Sym ⊤ (m.numerator k d 0) x (j.cost x) (k^b / j.ρ x^100) ∧
      K.g.Sym ⊤ (fun y => deriv (fun t => m.numerator k d t y) 0)
        x (j.cost x) (k^b / j.ρ x^100))
    (b : ℝ) :
    K.g.Sym ⊤ (m.error j k r 0) x (j.cost x) (k^b / j.ρ x^100) ∧
    K.g.Sym ⊤ (fun y => deriv (fun t => m.error j k r t y) 0)
      x (j.cost x) (k^b / j.ρ x^100) := by
  have hdcd : K.g.Sym ⊤ (fun z => decoder m j k z (performed m j k r z)) (0, x)
      (cost j x) (k^b / j.ρ x^100) (first _) := by
    simp only [div_eq_mul_inv]
    refine Bake.deflate (fun a => ((h.decoder_sym hx).mask le_top).eval_unit ?_) b
    obtain ⟨δ, hc⟩ := h.compare hx hr hd a
    have small := sym_from_variation hc (he a).1 (he a).2
    simpa only [sub_add_cancel, div_eq_mul_inv] using δ.add (Bake.inflate small)
  obtain ⟨hv, hw⟩ := split_variation hdcd
  refine ⟨hv.congr ?_, hw.congr ?_⟩
  · evt [hx, h.session, hr.smooth] with hx hs hr
    exact (hs.landing hx hr).mono fun _ h => h.1
  · evt [hx, h.session, hr.smooth] with hx hs hr
    exact (hs.landing hx hr).mono fun _ h => h.2

end Live

end Booth

-- end internal

public section

/-! ## Public API -/

variable [c.Ready] {j : Job c} {v : j.Venue} {K : Scale}
variable (hj : Ground j) (hv : v.Sound)

include hj hv

lemma Scroll.Packed.ports_bound {s : ℋ (Scroll c)} (hs : Scroll.Packed v K s)
    {r : ℋ Target} (hr : Admissible j K r)
    (e : ℋ (ℝ × ℝ)) (he : Ev (‖e‖ ≤ a K.val)) (x : ℋ Pt) (hx : Ev (x ∈ j.base.D)) :
    K.g.Sym ⊤ (Function.uncurry (s.ports j r)) (e, x) 1 1 := /-impl-/ by
  exact Booth.Console.ports (v := v) (s := s) ⟨hj, hv, hs⟩ (Booth.Fine.of_a he) hr hx

lemma Scroll.Packed.codes_bound {s : ℋ (Scroll c)} (hs : Scroll.Packed v K s)
    {r : ℋ Target} (hr : Admissible j K r)
    (z : Tick) (x : ℋ Pt) (hx : Ev (x ∈ j.base.D)) :
    K.g.Sym ⊤ (s.codes j r z) x 1 1 := /-impl-/ by
  exact Booth.Console.codes (v := v) (s := s) ⟨hj, hv, hs⟩ hr hx z

namespace Mock.Basic
variable {pin : Bool} {m : ℋ (Mock c)} (hm : Basic v K pin m)
include hm

lemma ports_smooth {r : ℋ Target} (hr : Admissible j K r) :
    Ev (COn ⊤ (Function.uncurry (m.ports j K.val r)) ({0} ×ˢ j.base.D)) := /-impl-/ by
  have h : Booth.Live v K m := ⟨hj, hv, _, hm⟩
  evt [h.session, hr.smooth] with hs hr
  rintro ⟨t, x⟩ ⟨(rfl : t = 0), hx⟩
  exact hs.ports hx hr

lemma ports_eq_plot {r : ℋ Target} (hr : Admissible j K r)
    (x : ℋ Pt) (hx : Ev (x ∈ j.base.D)) (b : ℝ) :
    K.g.Sym ⊤ (fun z : ℝ × Pt =>
      m.ports j K.val r z.1 z.2 - m.scroll.ports j r (a K.val, z.1) z.2) (0, x) 1 (K.val^b) := /-impl-/ by
  have h : Booth.Live v K m := ⟨hj, hv, _, hm⟩
  exact h.ports_diff hr hx b

lemma ports_match {r : ℋ Target} (hr : Admissible j K r)
    {d : ℋ Codes} (hd : Receipt j K r m.scroll d)
    (x : ℋ Pt) (hx : Ev (x ∈ j.arena)) (b : ℝ) :
    K.g.Sym ⊤ (m.ports j K.val r 0 - Book.eval (a K.val, 0) d) x 1 (K.val^b) ∧
    K.g.Sym ⊤ (fun z => deriv (fun y => m.ports j K.val r y z -
       Book.eval (a K.val, y) d z) 0) x 1 (K.val^b) := /-impl-/ by
  have h : Booth.Live v K m := ⟨hj, hv, _, hm⟩
  have hu := h.receipt_diff hr hd hx b
  rw [← Sum.elim_one_one] at hu
  exact Booth.split_variation hu

lemma drift
    (hq : Ev (∀ z : Tick, z.δ = false → z.n ≤ j.order → z ≠ 0 →
      m.scroll.slots z = 0 ∧ EqOn (m.scroll.metric z) 0 v.exterior))
    (ha : Ev (∀ i : Tone, i.δ = false → i.n < j.order → EqOn (m.scroll.A i) 0 v.exterior))
    (x : ℋ Pt) :
    K.g.Sym ⊤ (labSet (m.play j K.val 0) - labSet j.base) x 1 (j.drift K.val) := /-impl-/ by
  have h : Booth.Live v K m := ⟨hj, hv, _, hm⟩
  refine h.drift (fun n hn => ?_) x
  evt [hq, ha]
  have primal {z : Tick} (hz : z ≤ ⟨n, false⟩) : z.δ = false :=
    hz.2.antisymm (Bool.false_le _)
  exact ⟨fun _ hz he => (hq _ (primal hz) (hz.1.trans hn) he).1,
    fun _ hz he => (hq _ (primal hz) (hz.1.trans hn) he).2,
    fun i hi (he : i.n + 4 ≤ n) => ha _ (primal hi) (by omega)⟩

lemma baked {r : ℋ Target} (hr : Admissible j K r)
    {d : ℋ Codes} (hd : Receipt j K r m.scroll d)
    (he : ∀ x : ℋ Pt, Ev (x ∈ j.arena) → ∀ b : ℝ,
      K.g.Sym ⊤ (m.numerator K.val d 0) x (j.cost x) (K.val ^ b / j.ρ x ^ 100) ∧
      K.g.Sym ⊤ (fun z => deriv (fun y => m.numerator K.val d y z) 0)
        x (j.cost x) (K.val ^ b / j.ρ x ^ 100)) :
    Mock.Baked j K r m := /-impl-/ by
  have h : Booth.Live v K m := ⟨hj, hv, _, hm⟩
  exact fun x hx => h.baked hx hr hd (he x hx)

end Mock.Basic

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
