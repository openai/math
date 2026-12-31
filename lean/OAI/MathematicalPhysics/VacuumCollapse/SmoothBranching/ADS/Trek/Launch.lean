module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Matter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.ToolChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Launch results

* Sparks: change of coordinates between the two types of conormal jets,
  to transfer costs from a leg solution (`Trip`) to launch. This is for
  the positive region; we compare with the exterior elsewhere.
* Continuation of exteriors (`Skies`): give the long extension problem
  a trial which cuts off to the fill at the center. A reserve in the
  initial slab combines with the propagation cone to give agreement
  and validity on a region reaching the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

section
open scoped RealArith Ultra.Auction Ultra.JPrice

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Producing sparks -/

namespace SparkProof

open Launch (b0 sparkSlab chart)

variable [Request] [Design] [Scene] [Sparse]

lemma r_money : r0 ≐[b0] 1 := by
  have hh : Huge 0 r0⁻¹ := huge (by aprice [scales.1]) (by aprice [scales])
  aprice [hh.same_poly, scales.1]

lemma upgrade : bh ≤ b0 := by
  apply (hHuge.poly_le_iff (Budget.poly_powers ..)).mpr
  aprice [r_money, (show Ev (0 < r0 ∧ r0 < h) from .of_forall ⟨r0_pos, r0_lt_h⟩)]

variable {b : Band} {p : Hy (V 4)}

omit [Sparse] in
lemma slab (hp : Ev (p ∈ sparkSlab)) :
    Ev (0 < r0 ∧ 9 * r0 / 10 ≤ t p ∧ t p ≤ 11 * r0 / 10 ∧
      ret p = t p - r p ∧ ‖sp p‖ ≤ r p ∧ r p ≤ π / 2) := by
  filter_upwards [hp] with i hi
  have ht : |t p - r0| ≤ r0 / 10 := hi.1
  exact ⟨r0_pos, by rarith [(abs_le.mp ht).1], by rarith [(abs_le.mp ht).2],
    rfl, norm_le_rad _, hi.2⟩

lemma limited (hp : Ev (p ∈ sparkSlab)) : ‖p‖ ≲ 1 := by
  have e : Ev (‖p‖ = max |t p| ‖sp p‖) := .of_forall <| by
    intro i
    have h := norm_tx (t p) (sp p)
    rwa [LR.t, tx_sp] at h
  aprice [slab hp, e, r_gap]

omit [Sparse] in
lemma short (hp : Ev (p ∈ sparkSlab)) : Ev (p ∈ Align.short) := by
  have ht : Ev (|t p| ≤ 10 ^ 6 * r0) := by aprice [slab hp]
  exact (hp.and ht).mono fun hi => ⟨hi.2, hi.1.2⟩

omit [Sparse] in
lemma coords (b : Band) (p : Hy (V 4)) :
    Ev (t p = m * (t (sink b p) - b.shift) ∧ ret p = m * (ret (sink b p) - b.shift)) :=
  .of_forall <| by intro i; rw [← t_rise, ← ret_rise, rise_sink]; exact ⟨rfl, rfl⟩

lemma launch_time (b : Band) (hp : Ev (p ∈ sparkSlab)) :
    Ev (0 < m ∧ 0 < t (sink b p)) ∧ m * t (sink b p) ≐[b0] 1 := by
  have e : Ev (m * t (sink b p) = t p + m * b.shift) :=
    (coords b p).mono fun h => by rw [h.1, mul_sub, sub_add_cancel]
  aprice [shift_small b, slab hp, r_money, e, scales.1]

lemma front_chart (hp : Ev (p ∈ sparkSlab)) (hf : Ev (|ret p| ≤ r0 / 4)) :
    AllJetAt b0 1 (chart p) 0 := by
  have hw : Launch.w p ≲ 1 := by
    change √(ret p ^ 2 + m ^ 2) ≲ 1
    aprice [scales, hf]
  have e : Ev (rad (sp p + sp (0 : V 4)) = r p) :=
    .of_forall <| by intro i; rw [sp_zero, add_zero]
  unfold chart
  have hr : Ev (r0 / 2 ≤ r p) := by aprice [slab hp, hf]
  have eu : Ev (Launch.u p = ret p) := .of_forall rfl
  ajprice [hw, e, slab hp, r_money, hf, hr, eu]

/-- A chart that preserves the interior conormal costs. -/
structure Probe (b : Band) (p : Hy (V 4)) (q : Hy (V 4 → V 4)) (x : Hy (V 4)) : Prop where
  eq : Ev (q x = p)
  jet : AllJetAt b0 1 q x
  inner (hu : Ev (1 ≤ ret (sink b p))) :
      t (sink b p) ≲[b0] ret (sink b p) ∨
        AllJetAt b0 (ret (sink b p)) (ret ∘ sink b ∘ q) x

lemma con (b : Band) (hp : Ev (p ∈ sparkSlab)) {f : Hy Rep}
    (hj : ∀ (q : Hy (V 4 → V 4)) (x : Hy (V 4)), Probe b p q x → AllJetAt b0 m (f ∘ q) x) :
    Launch.Con b0 m f p := by
  constructor
  · intro hf
    refine hj (chart p) 0 ⟨.of_forall (Launch.chart_zero _), front_chart hp hf, fun hu => .inr ?_⟩
    have hw : m⁻¹ * Launch.w p ≲ ret (sink b p) := by
      change m⁻¹ * √(ret p ^ 2 + m ^ 2) ≲ ret (sink b p)
      aprice [coords b p, hu, scales.1]
    have h : AllJetAt b0 (ret (sink b p))
        (fun y : V 4 => ret (sink b p) + (m⁻¹ * Launch.w p) * y 0) 0 := by
      ajprice [hw]
    apply h.congr
    refine .of_forall (.of_forall ?_)
    intro y
    rw [Function.comp_apply, Function.comp_apply, ret_sink, ret_sink]
    change m⁻¹ * Launch.u (chart p y) + _ = m⁻¹ * Launch.u p + _ + _
    rw [Launch.u_chart, mul_add, ← mul_assoc, add_right_comm]
  · intro ha
    change Ev (r0 / 8 ≤ |ret p|) at ha
    refine hj id p ⟨.of_forall rfl, .id (by aprice [limited hp]), fun hu => .inl ?_⟩
    aprice [hu, coords b p, scales.1, ha, r_money, launch_time b hp]

variable {q : Hy (V 4 → V 4)} {x : Hy (V 4)} [Canvas.API]

lemma coat_jet (hp : Ev (p ∈ sparkSlab)) (hq : Probe b p q x)
    (hr : Ev (r p < π / 2)) {f : Hy Rep} (hj : AllJetAt b0 m (inCore b f ∘ sink b ∘ q) x) :
    AllJetAt b0 m (f ∘ q) x := by
  have hw : AllJetAt b0 1 (Canvas.factor 1 ∘ q) x := by
    apply hq.jet.comp_left
    obtain ⟨C, hc⟩ := bound_one_iff.mp (limited hp)
    have hd : ContDiff ℝ ∞ (Canvas.factor 1) :=
      Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)
    refine .of_compact (isCompact_closedBall 0 C) (fun _ _ => hd.contDiffAt) ?_
    filter_upwards [hq.eq, hc] with i hi h
    rw [hi, Metric.mem_closedBall, dist_zero_right]
    exact (le_abs_self _).trans h
  have h : AllJetAt b0 m
      (fun y => Canvas.factor 1 (q y) ^ 2 • inCore b f (sink b (q y))) x := by
    ajprice [hw, hj]
  apply h.congr
  filter_upwards [hq.eq, (hq.jet 0).cd, hr] with i hi hc hl
  have hr : Continuous r := continuous_rad.comp continuous_sp
  filter_upwards [(hr.continuousAt.comp hc.continuousAt).eventually
    (gt_mem_nhds (show r (q x) < π / 2 from hi.symm ▸ hl))] with y hy using from_inCore b f hy

omit [Canvas.API] in
lemma interior (hp : Ev (p ∈ sparkSlab)) (hq : Probe b p q x) (hu : Ev (1 ≤ ret (sink b p)))
    {f : Hy Rep} (hf : ∀ n, CJ bh n (t (sink b p))⁻¹ f (sink b p)) :
    AllJetAt b0 m (f ∘ sink b ∘ q) x := by
  have he : Ev ((sink b ∘ q) x = sink b p) := hq.eq.mono fun h => congrArg _ h
  have hv : AllJetAt b0 (t (sink b p)) (sink b ∘ q) x := by
    show AllJetAt b0 (t (sink b p)) (fun y => m⁻¹ • q y + tx b.shift 0) x
    ajprice [hq.jet, launch_time b hp, scales]
  intro n
  have hd := ((hf n).mono_budget upgrade).mono (a' := m) (by aprice [launch_time b hp])
  rcases hq.inner hu with ha | hf
  · exact hd.jet_away (good_of_one hu) he (hv n) ha
  · exact hd.jet_ret (good_of_one hu) he (hv n) (hf n)

variable [Arenas] [ArenaAPI] {u : Use} {c : Hy Cabin} {z : Hy Rep}

omit [Canvas.API] [Sparse] in
lemma exterior (u : Use) (hp : Ev (p ∈ sparkSlab)) (hq : Probe b p q x)
    (hu : Ev (ret p ≤ r0 / 4)) :
    AllJetAt b0 m ((arena.ext u - arena.orientedFill u) ∘ q) x :=
  hq.jet.comp_left (((ArenaAPI.alignment u).far ((short hp).and
    (show Ev (r0 / 1000 ≤ r p) by aprice [hu, slab hp]))).congr_point
      (hq.eq.mono Eq.symm))

omit [Canvas.API] [Sparse] [ArenaAPI] [Arenas] in
lemma ball [UIdx] {p : V 4} (hp : p ∈ sparkSlab) : p ∈ Canvas.ball 1 := by
  change 1 * r p ≤ _
  rw [one_mul]
  exact hp.2

omit [Canvas.API] [ArenaAPI] in
lemma agree (hf : b.full = true) (ht : Trip ∞ u b c (arena.ext u) z) :
    Ev (∀ p ∈ sparkSlab, ret (sink b p) ≤ 2 → z =ᶠ[𝓝 p] arena.ext u) := by
  filter_upwards [spark_here hf ht.ready.radius, ht.agree] with i hi ha
  intro p hp
  simpa only [rise_sink] using ha _ (hi p hp) (by rw [rise_sink]; exact ball hp)

lemma cost (hf : b.full = true) (ht : Trip ∞ u b c (arena.ext u) z)
    (hp : Ev (p ∈ sparkSlab)) (hq : Probe b p q x) :
    AllJetAt b0 m ((z - arena.orientedFill u) ∘ q) x := by
  rcases ev_or.mp (.of_forall (le_total 1 (ret (sink b p)))) with hu | hu
  · have he : Ev (Here b c.R (sink b p) ∧ 1 ≤ ret (sink b p)) :=
      ((spark_here hf ht.ready.radius).and hp |>.mono fun h => h.1 p h.2).and hu
    have hr : Ev (r p < π / 2) := by
      filter_upwards [rise_bounds he, core_clear] with i hi hc
      rw [rise_sink] at hi
      rarith [hi, hc, r0_pos]
    apply coat_jet hp hq hr
    refine interior hp hq hu fun n => ?_
    simp only [inCore_sub]
    exact (ht.estimates he (WithTop.coe_le_coe.mpr le_top)).fill
  · have h : Ev (ret p ≤ r0 / 4) := by aprice [hu, coords b p, scales]
    apply (exterior u hp hq h).congr
    filter_upwards [hu, hp, agree hf ht, hq.eq, (hq.jet 0).cd] with i hi hp ha he hc
    filter_upwards [hc.continuousAt.eventually (he.symm ▸ ha p hp (hi.trans (by norm_num)))] with y hy
    exact congrArg (· - arena.orientedFill u (q y)) hy

theorem spark (hf : b.full = true) (ht : Trip ∞ u b c (arena.ext u) z) :
    Launch.Spark (arena.ext u) (arena.orientedFill u) z where
  valid := by
    filter_upwards [spark_here hf ht.ready.radius, ht.valid] with i hi hv
    intro p hp
    simpa only [rise_sink] using hv _ (hi p hp) (by rw [rise_sink]; exact ball hp)
  agree := by
    have h : Ev (m⁻¹ * -r2 + b.shift ≤ 2) := by
      unfold r2
      price []
    filter_upwards [agree hf ht, h] with i ha hi
    intro p hp hr
    apply ha p hp
    rw [ret_sink]
    exact (add_le_add (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr m_pos.le)) le_rfl).trans hi
  cost hp := con b hp fun _ _ hq => cost hf ht hp hq
  rel {p} hp := by
    have hp' := hp.mono And.left
    refine con b hp' fun q x hq => ?_
    have hc := cost hf ht hp' hq
    have he := exterior u hp' hq (by aprice [show Ev (|ret p| ≤ _) from hp.mono And.right])
    apply (hc.sub he).congr
    exact .of_forall (.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)

public theorem provide : SparkAPI := ⟨spark⟩

end SparkProof

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Trek.SparkProof.provide

/-! ## Comparator problem -/

namespace SkiesProof

open Canvas
open Launch (EqualClose bM b0)
open Launch.WC (MatterExtend LongAnswer LongTrial epoch era)
open Layer (shoe Ahead Twins)

variable [Request] [Design]

/-! ### Cutting off and invoking long extension -/

section
section

variable [Moment]

def test (p : V 4) := (r p) / r0 * 4 - 2
def cutoff (p : V 4) := Real.smoothTransition (test p)

/-- Exterior trial, with a cutoff to the fill. -/
def mix (f y : Rep) : Rep := fun p => f p + cutoff p • (y p - f p)

variable {p : V 4}

omit [Request] [Design] [Moment] in
lemma cont_r : Continuous r := continuous_rad.comp continuous_sp

lemma inside (f y : Rep) (hr : r p ≤ r0 / 4) : mix f y =ᶠ[𝓝 p] f := by
  have h : r p < r0 / 2 := by rarith [hr, r0_pos]
  filter_upwards [cont_r.continuousAt.eventually (gt_mem_nhds h)] with q hq
  have h : r q / r0 < 1 / 2 := (div_lt_iff₀ r0_pos).mpr (by rarith [show r q < r0 / 2 from hq])
  rw [mix, cutoff, test, Real.smoothTransition.zero_of_nonpos (by rarith [h]), zero_smul, add_zero]

lemma outside (f y : Rep) (hr : r0 ≤ r p) : mix f y =ᶠ[𝓝 p] y := by
  have h : 3 * r0 / 4 < r p := by rarith [hr, r0_pos]
  filter_upwards [cont_r.continuousAt.eventually (lt_mem_nhds h)] with q hq
  have h : 3 / 4 < r q / r0 :=
    (lt_div_iff₀ r0_pos).mpr (by rarith [show 3 * r0 / 4 < r q from hq])
  rw [mix, cutoff, test, Real.smoothTransition.one_of_one_le (by rarith [h]),
    one_smul, add_sub_cancel]

lemma mix_rough {f y : Rep} (hf : Basic 1 ∞ f p)
    (hy : r0 / 4 ≤ r p → Basic 1 ∞ y p) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (mix f y) q ∧ (mix f y q).IsSymm := by
  rcases le_total (r p) (r0 / 4) with h | h
  · filter_upwards [hf.near_cd, hf.near_sliced, (inside f y h).eventuallyEq_nhds] with q hd hs he
    exact ⟨hd.congr_of_eventuallyEq he, he.eq_of_nhds.symm ▸ hs.isSymm⟩
  have hr : 0 < r p := by rarith [h, r0_pos]
  filter_upwards [hf.near_cd, hf.near_sliced, (hy h).near_cd, (hy h).near_sliced,
    cont_r.continuousAt.eventually (lt_mem_nhds hr)] with q hd hs hd' hs' hq
  constructor
  · refine hd.add (ContDiffAt.smul (f := cutoff) ?_ (hd'.sub hd))
    have hr : ContDiffAt ℝ ∞ r q :=
      (contDiffAt_rad (fun he => (ne_of_gt hq) ((congrArg rad he).trans rad_zero))).comp q
        contDiff_sp.contDiffAt
    exact Real.smoothTransition.contDiff.contDiffAt.comp q
      (((hr.div_const _).mul contDiffAt_const).sub contDiffAt_const)
  · exact hs.isSymm.add ((hs'.isSymm.sub hs.isSymm).smul _)

lemma times (hp : p ∈ era (6 * r0)) :
    |t p| ≤ 8 * r0 ∧ p ∈ Align.short := by
  have h : |t p - 1.7 * r0| ≤ 6 * r0 := hp.1
  refine ⟨?_, ?_, hp.2⟩
  · aprice [h]
  · change |t p| ≤ _
    aprice [h]

end

variable [Scene] [Sparse] {p : Hy (V 4)}

lemma Mhuge : Huge 0 M⁻¹ := huge (by price []) (by price [])

lemma upgrade : b0 ≤ bM := by
  apply Budget.poly_le (Budget.poly_powers ..)
  apply (Budget.bound_one _).mp
  unfold r0
  price [Mhuge.same_poly]

lemma price_m : m ≺[bM] M ^ (0.12 : ℝ) :=
  sharp_poly Mhuge (fun _ => by price [])

lemma near_of_era (hp : Ev (p ∈ era (6 * r0))) :
    ∃ a, Near (𝓝 a) p ∧ r a ≤ π / 2 := by
  have hx : Ev (‖p‖ ≤ 3) := by
    filter_upwards [hp, (show Ev (8 * r0 ≤ 3) by aprice [r_gap])] with i hi h
    rw [← tx_sp p, norm_tx]
    exact max_le ((times hi).1.trans h)
      ((norm_le_rad _).trans (hi.2.trans (by rarith [Real.pi_le_four])))
  obtain ⟨a, he⟩ := exists_near_of_norm_le hx
  exact ⟨a, he, (he.map_nhds cont_r.continuousAt).le (.const _) (hp.mono fun h => h.2)⟩

lemma jet_cutoff (hp : Ev (p ∈ era (6 * r0))) (hr : Ev (r0 / 4 ≤ r p ∧ r p ≤ r0)) :
    AllJetAt bM 1 cutoff p := by
  suffices AllJetAt b0 1 cutoff p from this.mono_budget upgrade
  obtain ⟨_, he, _⟩ := near_of_era hp
  obtain ⟨_, _, hb⟩ := he.bounded
  have h : Ev (test p ∈ Icc (-3) 3) := by
    change Ev (-3 ≤ test p ∧ test p ≤ 3)
    unfold test
    aprice [hr, scales.1]
  have hj : AllJetAt b0 1 test p := by
    unfold test r
    change Ev (r0 / 4 ≤ rad (sp p) ∧ rad (sp p) ≤ r0) at hr
    ajprice [SparkProof.r_money, hr, scales.1, hb]
  exact hj.comp_left (.of_compact isCompact_Icc
    (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) h)

lemma slice_ok [EmptyAPI] {g : Hy Rep} (hp : Ev (p ∈ era (6 * r0)))
    (hj : AllJetAt .base (M ^ (0.12 : ℝ)) (g - emptyMetric) p) :
    Ev ((g p).IsSymm → Sliced (g p)) := by
  obtain ⟨a, he, ha⟩ := near_of_era hp
  have h : Near (𝓝 (emptyMetric a)) (g p) := by
    apply (he.map_nhds EmptyAPI.smooth.continuous.continuousAt).trans_dist
    simp only [dist_comm (emptyMetric _), dist_eq_norm]
    apply near_zero_iff.mpr
    have h := (hj 0).val
    simp only [Pi.sub_apply] at h
    price [h]
  exact h.eventually ((EmptyAPI.valid ha).sliced.eventually_symm)

variable [Arenas]

def trial (u : Use) (y : Hy Rep) : Hy Rep := mix (arena.orientedFill u) y

variable [ArenaAPI] {u : Use} {y : Hy Rep}

/-- All trials are close on the scale `m` (vs the smooth fill). -/
lemma twin_cost (hy : EqualClose (arena.ext u) y) (hp : Ev (p ∈ era (6 * r0))) :
    AllJetAt bM m (trial u y - arena.orientedFill u) p := by
  rcases ev_or.mp (.of_forall (le_total (r p) (r0 / 4))) with hr | hr
  · apply AllJetAt.zero.congr
    filter_upwards [hr] with i hi
    filter_upwards [inside (arena.orientedFill u) y hi] with q hq using sub_eq_zero.mpr hq
  have hc : AllJetAt bM m (y - arena.orientedFill u) p := by
    have h := hy.cost (hp.mono fun h => ⟨(times h).1, h.2⟩)
    have he := (ArenaAPI.alignment u).far ((hp.and hr).mono fun h =>
      ⟨(times h.1).2, (by rarith [r0_pos] : r0 / 1000 ≤ r0 / 4).trans h.2⟩)
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using! h.add (he.mono_budget upgrade)
  rcases ev_or.mp (.of_forall (le_total r0 (r p))) with hr' | hr'
  · exact hc.congr (hr'.mono fun h => (outside _ _ h).sub .rfl)
  have h : AllJetAt bM m (fun q => cutoff q • (y q - arena.orientedFill u q)) p := by
    ajprice [hc, jet_cutoff hp (hr.and hr')]
  exact h.congr (.of_forall (.of_forall fun _ => add_sub_cancel_left ..))

lemma close (hy : EqualClose (arena.ext u) y) (hp : Ev (p ∈ era (6 * r0))) :
    AllJetAt .base (M ^ (0.12 : ℝ)) (trial u y - emptyMetric) p := by
  have ht : AllJetAt .base (M ^ (0.12 : ℝ)) (trial u y - arena.orientedFill u) p := by
    intro k
    obtain ⟨hc, hb⟩ := twin_cost hy hp k
    exact ⟨hc, by aprice [hb, price_m]⟩
  have hf := (ArenaAPI.alignment u).fill_close (hp.mono fun h => (times h).2)
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! ht.add (hf.mono (by price []))

variable [Canvas.API]

lemma exterior (hy : EqualClose (arena.ext u) y) :
    Ev (∀ p ∈ era (6 * r0), r0 / 4 ≤ r p → Valid 1 ∞ y p) := by
  have hm : Ev (m * u.bottomRadius Arenas.δ ≤ r0 / 4) := by aprice [scales]
  filter_upwards [hy.move, ArenaAPI.valid u, hm] with i hi hv hm
  intro p hp hr
  obtain ⟨ht, hs⟩ := times hp
  obtain ⟨he, ha⟩ := hi p ht hp.2
  rcases le_total (100 * r0) (r p) with h | h
  · exact ha h
  · exact Canvas.API.valid_congr (hv p hs (hm.trans hr)) (he (h.trans (by rarith [r0_pos]))).symm

variable [EmptyAPI]

lemma good (hy : EqualClose (arena.ext u) y) : LongTrial (trial u y) where
  regular := by
    rw [ev_forall]
    intro p
    rw [ev_imp]
    intro hp
    filter_upwards [hp, slice_ok hp (close hy hp), exterior hy,
      (ArenaAPI.alignment u).fill_basic, core_clear, hy.normal] with i hi hok he hf hc hn
    have h := mix_rough (hf p (times hi).2) (fun hr => (he p hi hr).toBasic)
    have hsl := hok h.self_of_nhds.2
    refine ⟨⟨zero_lt_one, ?_, le_rfl, ?_, h.mono fun _ h => h.1, ?_⟩, fun hr => ?_⟩
    · exact (hf p (times hi).2).low
    · rw [one_mul]; exact hi.2
    · filter_upwards [h, h.self_of_nhds.1.continuousAt.eventually hsl.eventually_symm] with q hq hs
      exact hs hq.2
    · have hl : r0 ≤ r p := by rarith [show r p = π / 2 from hr, hc, r0_pos]
      rw [trial, (outside _ _ hl).eq_of_nhds]
      exact hn p (times hi).1 hr
  valid := by
    filter_upwards [exterior hy] with i he
    intro p hp hr
    exact Canvas.API.valid_congr (he p hp ((by rarith [r0_pos] : r0 / 4 ≤ r0).trans hr))
      (outside _ _ hr).symm
  close := close hy

end

/-! ### Comparator required for the layer -/

section
variable [Moment] {p : V 4}

lemma shoe_facts (hp : p ∈ shoe) :
    0 < r0 ∧ epoch = 1.7 * r0 ∧ 1.9 * r0 ≤ p 0 ∧ p 0 ≤ r p + 0.05 * r0 ∧ r p ≤ π / 2 :=
  ⟨r0_pos, rfl, hp.1.1, hp.1.2, hp.2⟩

lemma shoe_era (hp : p ∈ shoe) : p ∈ era 2 :=
  ⟨by aprice [shoe_facts hp, Real.pi_le_four], hp.2⟩

lemma shoe_bound (hp : p ∈ shoe) (hr : r0 ≤ 0.1) :
    r0 + (1 + r0 ^ 2) * |p 0 - epoch| ≤ r p := by
  have ht : |p 0 - epoch| ≤ 2 := (shoe_era hp).1
  have he : r0 ^ 2 * |p 0 - epoch| ≤ 0.2 * r0 := by aprice [hr, ht, r0_pos]
  rw [add_mul]
  aprice [shoe_facts hp, he]

lemma early (hp : p ∈ shoe) (ht : p 0 ≤ 4 * r0) :
    r0 ≤ r p ∧ p ∈ era (3 * r0) :=
  ⟨by aprice [shoe_facts hp], by aprice [shoe_facts hp, ht], hp.2⟩

lemma ann_agree {B e y : Rep} (hc : 100 * r0 < π / 2)
    (hf : Fits y B) (hy : Move e y)
    {v : V 3} (hv : 1.9 ≤ rad v) (hv' : rad v ≤ 4) :
    Layer.bad B (tx 0 v) = Layer.bad e (tx 0 v) := by
  have h : B (Layer.ann (tx 0 v)) = e (Layer.ann (tx 0 v)) := by
    let q := Layer.ann (tx 0 v)
    have ht : q 0 = r0 * rad v := by
      simp only [q, Layer.ann, tx_zero, mul_zero, add_zero, Layer.radius, sp_tx]
    have hr : r q = r0 * rad v := by
      simp only [r, q, Layer.ann, sp_tx, rad_smul, abs_of_pos r0_pos]
    have hd : 1.9 * r0 ≤ q 0 ∧ q 0 ≤ r q + 0.05 * r0 ∧ r q ≤ π / 2 ∧
        q 0 ≤ 4 * r0 ∧ |q 0| ≤ 8 * r0 ∧ r q ≤ 500 * r0 := by
      aprice [hv, hv', ht, hr, hc, r0_pos]
    obtain ⟨hlo, hhi, hp, ht, ht', hr⟩ := hd
    exact (hf q ⟨⟨hlo, hhi⟩, hp⟩ ht).trans ((hy q ht' hp).1 hr).eq_of_nhds
  simp only [Layer.bad, Layer.physAnn, phys, h]

end

variable [Scene] [Sparse] [Arenas] {u : Use} {y y' : Hy Rep}

lemma result [Compass] (hy : EqualClose (arena.ext u) y)
    {w : Hy Rep} (hw : LongAnswer (trial u y) w) :
    Ahead w ∧ Ev (Fits y w) := by
  have hf : Ev (Fits y w) := by
    filter_upwards [hw.agree] with i hi
    intro p hp ht
    obtain ⟨hr, ha⟩ := early hp ht
    exact (hi p ha).trans (outside _ _ hr).eq_of_nhds
  refine ⟨⟨?_, ?_, ?_⟩, hf⟩
  · filter_upwards [hw.valid, (show Ev (r0 ≤ 0.1) by aprice [r_gap])] with i hi hr
    exact fun _ hp => hi _ (shoe_era hp) (shoe_bound hp hr)
  · intro p hp j
    have hd := Budget.bound_base.mp (hw.close (hp.mono shoe_era) j).bound
    exact hd.trans (by price [])
  · intro v hv j
    apply JetAt.bound
    apply (Compass.radial u v hv j).congr
    filter_upwards [core_clear, hf, hy.move, hv] with i hc hf hy hv
    have h : rad v ∈ Ioo 1.9 4 :=
      ⟨lt_of_lt_of_le (by norm_num) hv.1, hv.2.trans_lt (by norm_num)⟩
    filter_upwards [continuous_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with z hz
    exact ann_agree hc hf hy hz.1.le hz.2.le

variable [MatterExtend]

public def cloud (u : Use) (y : Hy Rep) : Hy Rep := MatterExtend.extend (trial u y)

@[instance_reducible, expose]
public def makeSkies : Skies := ⟨fun p => cloud (.seed p)⟩

variable [Canvas.API] [EmptyAPI] [ArenaAPI]

lemma twins (hy : EqualClose (arena.ext u) y) (hy' : EqualClose (arena.ext u) y') :
    Twins (cloud u y) (cloud u y') := by
  intro p hp j
  refine (MatterExtend.twin (good hy) (good hy') ?_ (hp.mono shoe_era) j).bound
  intro p hp
  exact ((twin_cost hy hp).sub (twin_cost hy' hp)).congr
    (.of_forall (.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm))

public theorem provide [Compass] : @SkiesAPI _ _ _ _ makeSkies := by
  let := makeSkies
  exact ⟨fun _ _ hy => result hy (MatterExtend.answer (good hy)), fun _ _ _ => twins⟩

end SkiesProof

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Trek.SkiesProof.makeSkies
  SmoothBranching.ADS.Trek.SkiesProof.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek
