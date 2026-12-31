module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Prep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.TailCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reduction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Reference fields in the wave reduction

Implementation of RefAPI. Sample points in both asymptotic regimes, and on
the compact part in general charts (for overlap estimates). Estimates in
scaled coordinates through every standard order; pure power weights for
deviations from flat models. Cf. CLK NF.

Also preparation of the geometric background for a global smooth wave
problem, including buffers and cutoffs near the spatial corner. `Buffer`
chooses a seam through which the late chamber metrics are uniformly
hyperbolic for small states. The selectors ψ and χ (`step ∘ knob`) will turn off the
geometric equation and its nonlinear perturbation terms, respectively,
on leaving their intended zones. ψ=1 on the body and full late chamber,
and χ is off outside that chamber at late times in the cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open Ultra.Extensions

open Cartan Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Asymptotically constant profiles -/

variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Jet estimate relative to a constant anchor, with rate `δ`. -/
structure Peg (δ : Hy ℝ) (f : Hy (E → G)) (x : Hy E) (a : G) : Prop where
  near : Near (𝓝 a) (f x)
  delta : AllJetAt .base δ (fun y => f y - a) x
  bound : AllJetAt .base 1 f x

namespace Peg

variable {δ : Hy ℝ} {f : Hy (E → G)} {g : Hy (E → H)} {x : Hy E} {a : G} {b : H}

lemma of_tiny (hf : AllJetAt .base δ (fun y => f y - a) x) (hδ : δ ≺ 1) :
    Peg δ f x a := by
  refine ⟨near_nhds_iff.mpr ?_, hf, ?_⟩
  · simp only [dist_eq_norm]
    exact (Budget.bound_base.mp hf.val).trans_strict hδ
  · simpa only [sub_add_cancel] using
      (hf.mono (Budget.bound_base.mpr hδ.bound)).add (.const (c := a) (.const _))

lemma of_bulk (hf : AllJetAt .base 1 f x) (ha : Near (𝓝 a) (f x)) (hδ : 1 ≲ δ) :
    Peg δ f x a :=
  ⟨ha, (hf.sub (.const (.const _))).mono (Budget.bound_base.mpr hδ), hf⟩

lemma congr {f' : Hy (E → G)} (hf : Peg δ f x a) (he : Ev (f' =ᶠ[𝓝 x] f)) :
    Peg δ f' x a :=
  ⟨hf.near.congr (he.mono fun h => h.eq_of_nhds.symm),
   hf.delta.congr (he.mono fun h => h.sub (EventuallyEq.refl _ _)), hf.bound.congr he⟩

lemma prodMk (hf : Peg δ f x a) (hg : Peg δ g x b) :
    Peg δ (fun y => (f y, g y)) x (a, b) :=
  ⟨hf.near.prodMk hg.near, hf.delta.prodMk hg.delta, hf.bound.prodMk hg.bound⟩

lemma smooth [CompleteSpace H] {u : G → H} (hf : Peg δ f x a) (hu : ContDiffAt ℝ ∞ u a) :
    Peg δ (fun y => u (f y)) x (u a) :=
  ⟨hf.near.map_nhds hu.continuousAt,
    hf.delta.comp_sub_of_near hf.bound (.const (.const _)) hu hf.near (.const _),
    hf.bound.comp_left (.of_near hu hf.near)⟩

lemma next [FiniteDimensional ℝ G]
    {f : Hy (V 4 → G)} {x : Hy (V 4)} (hf : Peg δ f x a) :
    ∃ v, Peg δ (grad f) x v ∧ (δ ≺ 1 → v = 0) := by
  by_cases hδ : δ ≺ 1
  · refine ⟨0, of_tiny ?_ hδ, fun _ => rfl⟩
    simp only [sub_zero]
    apply AllJetAt.pi
    intro i
    change AllJetAt _ _ (fun z => pd i f z) _
    have h : AllJetAt .base δ (fun z => pd i (fun y => f y - a) z) x := hf.delta.pd i
    simpa only [pd_sub_const] using h
  · have hg : AllJetAt .base 1 (grad f) x := AllJetAt.pi fun i => hf.bound.pd i
    obtain ⟨v, hv⟩ := (Budget.bound_base.mp hg.val).shadowOne_norm
    exact ⟨_, of_bulk hg hv (not_not.mp hδ), fun h => (hδ h).elim⟩

end Peg

/-! ## Probes

An enlargement of the sample concept: allow a general coordinate system
in the macroscopic case. -/

def ChartAt (F : V 4 → V 4) (y : V 4) : Prop :=
  ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ F z ∧ (jacmat F z).det ≠ 0

structure Probe (r : Rig) (q : ℝ) (d : Hy ℝ) (F : V 4 → V 4) (x : Hy (V 4)) : Prop where
  pos : Ev (0 < d)
  parts : (d ≺ 1 ∧ Sample r q d F x) ∨
    (d ≐ 1 ∧ ∃ y, Near (𝓝 y) (d • x) ∧ F y ∈ r.S ∧ F y ≠ 0 ∧ ChartAt F y)

variable {r : Rig} {q : ℝ} {d : Hy ℝ} {F : V 4 → V 4} {x : Hy (V 4)}

lemma ChartAt.cd {y} (h : ChartAt F y) : ContDiffAt ℝ ∞ F y := h.self_of_nhds.1
lemma ChartAt.det {y} (h : ChartAt F y) : (jacmat F y).det ≠ 0 := h.self_of_nhds.2
lemma ChartAt.identity (y) : ChartAt id y :=
  Eventually.of_forall fun _ => ⟨contDiffAt_id, by simp [jacmat_id]⟩

namespace Probe

lemma of_sample (h : Sample r q d F x) : Probe r q d F x := by
  refine ⟨h.pos, ?_⟩
  rcases h.cases with h' | h' | ⟨hd, rfl, y, hy, hnear⟩
  · exact Or.inl ⟨h'.1, h⟩
  · exact Or.inl ⟨h'.1, h⟩
  · refine Or.inr ⟨hd, _, hnear, hy, ?_, .identity _⟩
    intro e
    change y = 0 at e
    rw [e] at hnear
    exact (h.early hnear).1 hd.2

lemma local_chart (h : Probe r q d F x) (hr : r.Good) : Ev (ChartAt F (d • x)) := by
  rcases h.parts with h | ⟨_, _, hy, _, _, hf⟩
  · exact h.2.local_chart hr
  · exact hy.ev (eventually_eventually_nhds.mpr hf)

lemma mem (h : Probe r q d F x) (hr : r.Good) : Ev (F (d • x) ∈ r.S) := by
  rcases h.parts with h | ⟨_, _, hy, hm, _, hf⟩
  · exact h.2.mem hr
  · exact (hy.map_nhds hf.cd.continuousAt).open hr.isOpen hm

end Probe

lemma dilJet {y : V 4} (hx : Near (𝓝 y) (d • x)) (hd : d ≲ 1) :
    AllJetAt .base 1 (fun z => d • z) x := by
  obtain ⟨a, ha⟩ := hd.shadowOne
  let I := ContinuousLinearMap.id ℝ (V 4)
  exact AllJetAt.of_clm (L := d • I)
    (Budget.bound_base.mpr (ha.smul (Near.const I)).boundOne_norm)
    (Budget.bound_base.mpr hx.boundOne_norm)

lemma Probe.prep {ε : Hy ℝ} {v : Hy WField} {h : Hy HField} (hp : PrepBounds r ε v h)
    (hx : Probe r q d F x) :
    AllJetAt .base (ε * d ^ q) (zoomH d ((h - r.h0) ∘ F)) x ∧
    (Ev (F (d • x) ∈ scri) →
      AllJetAt .base (ε * d ^ q) (zoomW d ((v - r.w0) ∘ F)) x) := by
  rcases hx.parts with hx | ⟨hd, y, hy, hm, hne, hf⟩
  · exact hp _ _ _ _ hx.2
  let g : Hy (V 4 → V 4) := fun z => d⁻¹ • F (d • z)
  have hg : Ev (∀ z, d • g z = F (d • z)) :=
    hx.pos.mono fun hd _ => smul_inv_smul₀ hd.ne' _
  obtain ⟨a, ha, had⟩ := hd.shadowOne
  have hn := hy.map_nhds hf.cd.continuousAt
  have hs : Sample r q d id (g x) :=
    ⟨hx.pos, ((had.inv ha).smul hn).orderOne_norm (smul_ne_zero (inv_ne_zero ha) hne),
      Or.inr (Or.inr ⟨hd, rfl, _, hm, hn.congr (hg.mono fun he => (he _).symm)⟩)⟩
  have hj : AllJetAt .base 1 g x := by
    simpa only [mul_one] using
      ((dilJet hy hd.1).comp_left (.of_near hf.cd hy)).const_smul
        (Budget.bound_base.mpr (had.inv ha).boundOne)
  obtain ⟨h0, h1⟩ := hp _ _ _ _ hs
  constructor
  · apply (hj.comp_left h0).congr
    filter_upwards [hg] with _ hg
    exact Eventually.of_forall fun _ => by simp only [zoomH, zoom, hg]; rfl
  · intro hq
    have ht : Ev (id (d • g x) ∈ scri) := by
      filter_upwards [hg, hq] with _ hg hq
      rwa [id_eq, hg]
    apply (hj.comp_left (h1 ht)).congr
    filter_upwards [hg] with _ hg
    exact Eventually.of_forall fun _ => by simp only [zoomW, zoom, hg]; rfl

/-! ## Transfer from reference connection estimates -/

namespace Reference

def coeff (a : Fiber) : WVal := encode (coframe a) a

lemma cd_coeff {a} (ha : Good a) : ContDiffAt ℝ ∞ coeff a :=
  cd_encode (cd_coframe contDiffAt_id) contDiffAt_id ha.det_coframe

lemma decode_coeff {a} (ha : Good a) : decode (coframe a) (coeff a) = a :=
  decode_encode ha.det_coframe ha.sk

lemma reg_coeff {a} (ha : Good a) : RegularPair (coframe a) (coeff a) :=
  ⟨ha.det_coframe, by rw [decode_coeff ha]; exact ha.det⟩

lemma cx_base (hr : r.Good) (z) (hz : z ∈ r.S) :
    cx r.b r.w0 z = r.A0 z :=
  decode_coeff (hr.regular z hz).good

lemma fields [ReducedAPI] (hr : r.Good) (z) (hz : z ∈ r.S) :
    FieldsAt r.b r.w0 r.h0 z := by
  have h := hr.regular z hz
  have h0 : FieldsAt r.b r.w0 0 z :=
    ⟨reg_coeff h.good, cd_coframe h.cd, (cd_coeff h.good).comp _ h.cd, contDiffAt_const⟩
  exact ⟨h0.reg, h0.cdB, h0.cdW, ReducedAPI.cd_drive h0⟩

lemma ym_zero [YMAPI] (hr : r.Good) (z) (hz : z ∈ r.S) : ym r.A0 z = 0 := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  apply YMAPI.ym_vanish (I := r.I0) ((hr.regular z hz).of_le h2)
  rw [mem_closure_iff_frequently]
  apply ((mem_closure_iff_frequently.mp (hr.dense z hz)).and_eventually
    (hr.isOpen.eventually_mem hz)).mono
  rintro y ⟨hne, hy⟩
  rw [mem_interior_iff_mem_nhds]
  have hc : ContinuousAt r.Ω0 y := (contDiffAt_pi.mp (hr.cd_I0 y hy) 0).continuousAt
  filter_upwards [hr.isOpen.mem_nhds hy, hc.eventually_ne hne] with x hx hne
  exact ⟨hr.normal x hx, (hr.cd_I0 x hx).of_le h2, hr.parallel x hx, by rwa [pair_X_right]⟩

lemma residual_zero [YMAPI] (hr : r.Good) (z) (hz : z ∈ r.S) :
    residual r.b r.w0 r.h0 z = 0 := by
  have h : cx r.b r.w0 =ᶠ[𝓝 z] r.A0 :=
    (hr.isOpen.eventually_mem hz).mono (cx_base hr)
  have hg : gauge r.b r.w0 r.h0 =ᶠ[𝓝 z] 0 :=
    Eventually.of_forall fun _ => by rw [gauge, Rig.h0, sub_self]; exact lin_lower.map_zero
  have e : reduced r.A0 0 z = 0 := by
    funext i
    rw [reduced, ym_zero hr z hz, adD, pd_zero]
    simp
  rw [residual, YMAPI.reduced_congr h hg, e, (lin_encode _).map_zero]

def scaled (r : Rig) (d : ℝ) (F : V 4 → V 4) (x : V 4) : Fiber :=
  boostA d (pullback r.A0 F (d • x))

lemma scaled_b {d : ℝ} (hd : d ≠ 0) (F : V 4 → V 4) (x : V 4) :
    r.bAt d F x = coframe (scaled r d F x) := by
  rw [scaled, coframe_boostA hd, coframe_pullback]; rfl

lemma scaled_w {d : ℝ} (hd : d ≠ 0) {x : V 4} (hf : (jacmat F (d • x)).det ≠ 0) :
    r.wAt d F x = coeff (scaled r d F x) := by
  rw [scaled, coeff, coframe_boostA hd, encode_boostA hd, coframe_pullback]
  unfold pullback
  rw [encode_pull _ _ hf]
  rfl

lemma model [SampleAPI] (hr : r.Good) (q : ℝ) :
    RegularPair (r.modelB q) (r.modelW q) ∧
    inverse (r.modelB q) (r.modelW q) = eta 4 ∧
    ∀ d : ℝ, 0 < d → scaleW d (r.modelW q) = r.modelW q := by
  obtain ⟨h, he, hb, _⟩ := SampleAPI.model hr q
  refine ⟨reg_coeff h, ?_, ?_⟩
  · rw [inverse, show decode (r.modelB q) (r.modelW q) = _ from decode_coeff h, he, inv_eta]
  · intro d hd
    rw [Rig.modelW, ← encode_boostA hd.ne', hb d hd]

lemma scaled_drive [ReducedAPI] (hr : r.Good) {d : ℝ} (hd : 0 < d) {x : V 4}
    (hx : F (d • x) ∈ r.S) (hf : ChartAt F (d • x)) :
    r.hAt d F x = drive (r.bAt d F) (r.wAt d F) x := by
  obtain ⟨h, h', _⟩ := ReducedAPI.pull (fields hr _ hx) hf.cd hf.det
  rw [Rig.bAt, Rig.wAt, (ReducedAPI.scaling hd h).2.1, zoomH, zoom, h']
  rfl

lemma scaled_fields [YMAPI] [ReducedAPI] (hr : r.Good) {d : ℝ} (hd : 0 < d) {x : V 4}
    (hx : F (d • x) ∈ r.S) (hf : ChartAt F (d • x)) :
    FieldsAt (r.bAt d F) (r.wAt d F) (r.hAt d F) x ∧
    residual (r.bAt d F) (r.wAt d F) (r.hAt d F) x = 0 := by
  obtain ⟨h, _, h'⟩ := ReducedAPI.pull (fields hr _ hx) hf.cd hf.det
  obtain ⟨h1, _, h2⟩ := ReducedAPI.scaling hd h
  refine ⟨h1, h2.trans ?_⟩
  rw [zoomW, zoom, h', residual_zero hr _ hx, (lin_scaleW d).map_zero, smul_zero]

end Reference
open Reference

lemma tiny_pow {d : Hy ℝ} (hd : d ≺ 1) {q : ℝ} (hq : 0 < q) : d ^ q ≺ 1 := by
  rw [← near_zero_iff, ← Real.zero_rpow hq.ne']
  exact (near_zero_iff.mpr hd).map_nhds (continuousAt_id.rpow_const (Or.inr hq.le))

namespace Probe
open SmoothBranching.Extensions

lemma local_ref (hx : Probe r q d F x) (hr : r.Good) :
    Ev (∀ᶠ y in 𝓝 x, F (d • y) ∈ r.S ∧ ChartAt F (d • y)) := by
  filter_upwards [hx.mem hr, hx.local_chart hr] with _ hm hf
  have hc : ContinuousAt (fun y => d • y) x := (continuousAt_const (y := d)).smul continuousAt_id
  refine hc.eventually (p := fun z => F z ∈ r.S ∧ ChartAt F z) ?_
  exact (hf.cd.continuousAt.eventually (hr.isOpen.eventually_mem hm)).and
    (eventually_eventually_nhds.mpr hf)

local notation "δ" => d ^ (0.8 : ℝ)

lemma tiny_rate (hd : d ≺ 1) : δ ≺ 1 := tiny_pow hd (by norm_num)

lemma peg_scaled [SampleAPI] (hx : Probe r q d F x) (hr : r.Good) :
    ∃ a, Peg δ (scaled r d F) x a ∧ Good a ∧ (d ≺ 1 → a = r.model q) := by
  rcases hx.parts with ⟨hd, hs⟩ | ⟨hd, y, hy, hm, _, hf⟩
  · exact ⟨_, .of_tiny (SampleAPI.ends hr hs hd).1 (tiny_rate hd),
      (SampleAPI.model hr q).1, fun _ => rfl⟩
  · obtain ⟨D, hD, hnear⟩ := hd.shadowOne
    have hδ : δ ≐ 1 := by
      simpa only [Real.one_rpow] using hd.rpow_pos hx.pos (.of_forall zero_lt_one) 0.8
    let f (p : ℝ × V 4) := boostA p.1 (pullback r.A0 F p.2)
    have hm' := hr.regular _ hm
    have hc : ContDiffAt ℝ ∞ f (D, y) :=
      cd_boostA contDiffAt_fst hD
        ((cd_pullback hm'.cd (by simpa using hf.cd)).comp (D, y) contDiffAt_snd)
    have hn := hnear.prodMk hy
    refine ⟨f (D, y), .of_bulk ?_ (hn.map_nhds hc.continuousAt) hδ.2,
      good_boostA hD (good_pullback hm'.good hf.det), fun h => (h hd.2).elim⟩
    have hp : AllJetAt .base 1 (fun z => (d, d • z)) x :=
      .prodMk (.const (Budget.bound_base.mpr hnear.boundOne_norm)) (dilJet hy hd.1)
    exact hp.comp_left (.of_near hc hn)

lemma anchors [SampleAPI] [ReducedAPI] (hx : Probe r q d F x) (hr : r.Good) :
    ∃ b w h, RegularPair b w ∧
      Peg δ (r.bAt d F) x b ∧ Peg δ (r.wAt d F) x w ∧ Peg δ (r.hAt d F) x h ∧
      (d ≺ 1 → b = r.modelB q ∧ w = r.modelW q ∧ h = 0) := by
  obtain ⟨a, ha, hgood, he⟩ := hx.peg_scaled hr
  have hb : Peg δ (r.bAt d F) x (coframe a) := by
    apply (ha.smooth (u := coframe) (cd_coframe contDiffAt_id)).congr
    exact hx.pos.mono fun hd => Eventually.of_forall (scaled_b hd.ne' F)
  have hw : Peg δ (r.wAt d F) x (coeff a) := by
    apply (ha.smooth (cd_coeff hgood)).congr
    filter_upwards [hx.pos, hx.local_ref hr] with _ hd hy
    exact hy.mono fun _ hz => scaled_w hd.ne' hz.2.det
  obtain ⟨v, hv, he'⟩ := hw.next
  have hr' := reg_coeff hgood
  refine ⟨_, _, driver (coframe a) (coeff a) v, hr', hb, hw, ?_, ?_⟩
  · apply ((hb.prodMk (hw.prodMk hv)).smooth (ReducedAPI.cd_driver hr')).congr
    filter_upwards [hx.pos, hx.local_ref hr] with _ hd hy
    exact hy.mono fun _ hz => scaled_drive hr hd hz.1 hz.2
  · intro hd
    rw [he hd, he' (tiny_rate hd)]
    exact ⟨rfl, rfl, by simp [driver, show wRow 0 = 0 from rfl]⟩

lemma baseAt [SampleAPI] [YMAPI] [ReducedAPI] (hx : Probe r q d F x) (hr : r.Good) :
    BaseAt (r.bAt d F) (r.wAt d F) (r.hAt d F) x := by
  obtain ⟨_, _, _, hr', hb, hw, hh, _⟩ := hx.anchors hr
  refine ⟨?_, hb.bound, hw.bound, hh.bound, ?_, _, _, hr', hb.near, hw.near⟩
  · filter_upwards [hx.pos, hx.local_ref hr] with _ hd hy
    exact hy.mono fun _ hz => scaled_fields hr hd hz.1 hz.2
  · exact (hb.near.map_nhds continuousAt_id.matrix_det).orderOne hr'.1

end Probe

theorem makeRefAPI [SampleAPI] [YMAPI] [ReducedAPI] : RefAPI where
  fields hr z hz := ⟨fields hr z hz, cx_base hr z hz, residual_zero hr z hz⟩
  sample hr _ _ _ _ hx := (Probe.of_sample hx).baseAt hr
  model hr q := model hr q
  ends hr _ _ _ _ hx hd := by
    obtain ⟨_, _, _, _, hb, hw, hh, he⟩ := (Probe.of_sample hx).anchors hr
    obtain ⟨rfl, rfl, rfl⟩ := he hd
    exact ⟨hb.delta, hw.delta, by simpa only [sub_zero] using hh.delta⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.WP.makeRefAPI

/-! ## Cutoffs for continuing through the cone

The z wave law will agree with the geometric equation on the body K
(for small state), interpolate smoothly to a linear equation, and further
out to a trivial flat equation. Use regular sector-shaped support as
we approach spatial infinity. The entire construction must stay
hyperbolic, uniformly in scaled units.
-/

/-- A compact family with slanted slices still spacelike. -/
def Slanted (k : Set (Mat 4 4)) : Prop :=
  IsCompact k ∧ ∀ g ∈ k, Sliced g ∧
    ∀ y : V 4, sp y ≠ 0 → ∀ a ∈ Icc (0:ℝ) 0.4, (Cone.ofSlice g).temporal (slant a y)

lemma exists_slanted :
    ∃ k, Slanted k ∧ ∀ᶠ g in 𝓝 (eta 4), g.IsSymm → g ∈ k := by
  obtain ⟨k, hmem, h, hk⟩ := local_compact_nhds
    ((sliced_eta 4).eventually_symm.and (eventually_eta_speed (by norm_num : (1:ℝ)<1.2)))
  refine ⟨k ∩ {g | g.IsSymm}, ⟨hk.inter_right ?_, ?_⟩, ?_⟩
  · exact isClosed_eq continuous_id.matrix_transpose continuous_id
  · rintro g ⟨hg, hg'⟩
    obtain ⟨hs, hs'⟩ := h hg
    have hs := hs hg'
    refine ⟨hs, ?_⟩
    intro y hy a ha v hv hv'
    have ht := hs.causal_pos hv hv'
    have hn := hs' v (hs.causal_iff.mp hv).1
    rw [abs_of_pos ht] at hn
    rw [slant_dot, sub_pos]
    calc
      _ ≤ a * rad (sp v) := mul_le_mul_of_nonneg_left
        (by simpa only [rad_dir hy, one_mul] using dotProduct_le (dir (sp y)) (sp v)) ha.1
      _ ≤ 0.4 * (2 * (1.2 * v 0)) := mul_le_mul ha.2
        ((rad_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
          ((norm_sp_le v).trans hn) (norm_nonneg _) (by norm_num)))
          (rad_nonneg _) (by norm_num)
      _ < _ := by linarith only [ht]
  · filter_upwards [hmem] with g hg hs using ⟨hg, hs⟩

def pert (b : Mat 4 4) (w u : WVal) : Mat 4 4 := metric (decode b (w + u))

def pertZ (r : Rig) (z : V 4) : WVal → Mat 4 4 := pert (r.b z) (r.w0 z)

def pertY (r : Rig) (y : V 4) : WVal → Mat 4 4 :=
  pert (pullB r.b r.YZ y) (r.w0 (r.YZ y))

lemma cd_pert {k : ℕ∞ω} {b : E → Mat 4 4} {w u : E → WVal} {x : E}
    (hb : ContDiffAt ℝ k b x) (hw : ContDiffAt ℝ k w x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y => pert (b y) (w y) (u y)) x :=
  cd_metric (cd_decode hb (hw.add hu))

lemma pert_scale (b : Mat 4 4) (w u : WVal) (d : ℝ) :
    pert b (scaleW d w) (scaleW d u) = pert b w u := by
  rw [pert, ← (lin_scaleW d).map_add, metric_decode_scaleW]; rfl

lemma pert_project (b : Mat 4 4) (w u : WVal) (d : ℝ) :
    pert b (scaleW d w) (scaleW 0 u) = pert b w u := by
  rw [← pert_scale _ _ _ 0, ← scaleW_mul, ← scaleW_mul, zero_mul, zero_mul, pert_scale]

lemma pert_proj (b : Mat 4 4) (w u : WVal) :
    pert b w (scaleW 0 u) = pert b w u := by
  simpa only [scaleW_one] using pert_project b w u 1

lemma outer_lt (hr : r.Good) : r.a < 0.4 := hr.a_lt.trans (by norm_num)

lemma YZ_chart (hr : r.Good) {y} (hy : y ∈ r.buffer) : ChartAt r.YZ y :=
  (r.isOpen_buffer.eventually_mem hy).mono fun z hz => ⟨hr.cd_YZ z hz, hr.det_YZ z hz⟩

lemma YZ_ne_zero (hr : r.Good) {y} (hy : y ∈ r.buffer) : r.YZ y ≠ 0 := by
  have h : 0 < r.YZ y 0 := sub_pos.mpr (hy.2.trans hr.margin.2)
  exact fun e => h.ne' (congrFun e 0)

lemma Probe.late (hr : r.Good) (hp : Ev (0 < d)) (hd : d ≲ 1)
    (hx : Ev (x ∈ zone r.a)) (hg : gap x ≐ 1)
    (hc : Ev (gap (d • x) ≤ r.cap)) :
    Probe r 0.8 d r.YZ x := by
  obtain ⟨y, hy, hn⟩ := exists_near_zone (outer_lt hr) hx hg
  have hy' : y ≠ 0 := fun e => by subst y; simpa using hy.1
  refine ⟨hp, ?_⟩
  by_cases he : d ≺ 1
  · exact Or.inl ⟨he, hp, hn.orderOne_norm hy', Or.inr (Or.inl
      ⟨he, rfl, hx.mono fun h => hr.zone_subset h, rfl, hg⟩)⟩
  · have he : d ≐ 1 := ⟨hd, not_not.mp he⟩
    obtain ⟨a, ha, ha'⟩ := he.shadowOne_pos hp
    have hn' := ha'.smul hn
    have hm := hr.sector_subset ⟨smul_mem_zone ha hy,
      (hn'.map_nhds continuous_gap.continuousAt).le (.const _) hc⟩
    exact Or.inr ⟨he, _, hn', hr.maps_YZ hm, YZ_ne_zero hr hm, YZ_chart hr hm⟩

lemma rescale_late (hr : r.Good) {y : Hy (V 4)} (hy : Ev (y ∈ sector r.a r.cap)) :
    ∃ (d : Hy ℝ) (x : Hy (V 4)), Ev (gap y = d) ∧ Ev (y = d • x) ∧ Ev (gap x = 1) ∧
      Ev (x ∈ zone r.a) ∧ Probe r 0.8 d r.YZ x := by
  let d : Hy ℝ := gap y
  let x : Hy (V 4) := d⁻¹ • y
  have hp : Ev (0 < d) := hy.mono fun h => gap_pos (outer_lt hr) h.1
  have hx : Ev (x ∈ zone r.a) :=
    (hp.and hy).mono fun h => smul_mem_zone (inv_pos_of_pos h.1) h.2.1
  have he : Ev (y = d • x) := hp.mono fun hd => (smul_inv_smul₀ hd.ne' _).symm
  have hd : d ≲ 1 :=
    (Bound.of_le (hp.mono fun hd => hd.le) (hy.mono fun hy => hy.2)).trans (.const _)
  have hg : Ev (gap x = 1) := hp.mono fun hd =>
    (gap_smul (inv_pos_of_pos hd).le _).trans (inv_mul_cancel₀ hd.ne')
  refine ⟨_, _, .of_forall rfl, he, hg, hx, .late hr hp hd hx (.of_ev_eq hg) ?_⟩
  filter_upwards [he, hy] with _ he hy
  rw [← he]; exact hy.2

lemma pert_change_scale (b : Mat 4 4) (w u : WVal) (d : ℝ) :
    pert b (scaleW d w) u = pert b w u :=
  (pert_proj _ _ _).symm.trans (pert_project _ _ _ _)

lemma pertY_pull (r : Rig) (y : V 4) (u : WVal) :
    pertY r y u = pull (pertZ r (r.YZ y) u) (jacmat r.YZ y) :=
  Reduction.metric_mul _ _ _

lemma pertY_near [SampleAPI] [ReducedAPI] (hr : r.Good)
    {y : Hy (V 4)} (hy : Ev (y ∈ sector r.a r.cap)) (hd : gap y ≺ 1)
    {u : Hy WVal} (hu : Near (𝓝 0) u) :
    Near (𝓝 (eta 4)) (pertY r y u) := by
  obtain ⟨d, x, hg, he, _, _, hp⟩ := rescale_late hr hy
  obtain ⟨_, _, _, _, hb, hw, _, ha⟩ := hp.anchors hr
  obtain ⟨rfl, rfl, _⟩ := ha ((SameOrder.of_ev_eq hg).2.trans_strict hd)
  have hn := (hb.near.prodMk (hw.near.prodMk hu)).map_nhds
    (cd_pert (k := ∞) contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd).continuousAt
  have hm := SampleAPI.model hr 0.8
  have hp0 : pert (r.modelB 0.8) (r.modelW 0.8) 0 = eta 4 := by
    rw [pert, add_zero]
    exact (congrArg metric (Reference.decode_coeff hm.1)).trans hm.2.1
  rw [← hp0]
  apply hn.congr
  filter_upwards [he] with _ he
  rw [he]
  exact pert_change_scale _ _ _ _

lemma choose_pos {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, p x) : ∃ x, 0 < x ∧ p x :=
  ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds h)).exists

omit [NormedSpace ℝ E] in
lemma near_zero_of_le {x : Hy E} {a : Hy ℝ} (ha : Near (𝓝 0) a) (he : Ev (‖x‖ ≤ a)) :
    Near (𝓝 0) x := by
  rw [near_nhds_iff]
  simp only [dist_zero_right]
  exact (Bound.of_le (.of_forall (norm_nonneg _)) he).trans_strict (near_zero_iff.mp ha)

lemma exists_safeY [SampleAPI] [ReducedAPI] (hr : r.Good) :
    ∃ k, Slanted k ∧ ∃ s, 0 < s ∧ s ≤ r.cap ∧
      ∀ y ∈ sector r.a s, ∀ u, ‖u‖ ≤ s → pertY r y u ∈ k := by
  obtain ⟨k, hk, hk'⟩ := exists_slanted
  refine ⟨_, hk, choose_pos (eventually_iff_near.mpr ?_)⟩
  intro s hs
  have hc : Ev (s ≤ r.cap) := hs.ev (ge_mem_nhds hr.cap_pos)
  refine hc.and (ev_forall.mpr fun y => ev_imp.mpr fun hy =>
    ev_forall.mpr fun _ => ev_imp.mpr fun hu => ?_)
  have hd := (Bound.of_le
    (hy.mono fun hy => (gap_pos (outer_lt hr) hy.1).le)
    (hy.mono fun hy => hy.2)).trans_strict (near_zero_iff.mp hs)
  have hn := pertY_near hr ((hy.and hc).mono fun h => sector_mono le_rfl h.2 h.1)
    hd (near_zero_of_le hs hu)
  exact (hn.ev hk').mono fun h => h (isSymm_metric _)

/-- Safe z location for a small wave perturbation. -/
def Safe (r : Rig) (ρ : ℝ) (z : V 4) : Prop :=
  z ∈ r.S ∧ ∀ u : WVal, ‖u‖ ≤ ρ → Sliced (pertZ r z u)

lemma cd_pertZ (hr : r.Good) {p : V 4 × WVal} (hp : p.1 ∈ r.S) :
    ContDiffAt ℝ ∞ (fun p : _ × _ => pertZ r p.1 p.2) p := by
  have ha := hr.regular _ hp
  have hw : ContDiffAt ℝ ∞ r.w0 p.1 := (cd_coeff ha.good).comp _ ha.cd
  exact cd_pert ((cd_coframe ha.cd).comp _ contDiffAt_fst)
    (hw.comp _ contDiffAt_fst) contDiffAt_snd

lemma sliced_near (hr : r.Good) {z : V 4} {u : WVal} {x : Hy (V 4)} {v : Hy WVal}
    (hz : z ∈ r.S) (hu : Sliced (pertZ r z u)) (hx : Near (𝓝 z) x) (hv : Near (𝓝 u) v) :
    Ev (Sliced (pertZ r x v)) :=
  have hn := (hx.prodMk hv).map_nhds (cd_pertZ hr hz).continuousAt
  (hn.ev hu.eventually_symm).mono fun h => h (isSymm_metric _)

lemma open_safe (hr : r.Good) (ρ : ℝ) : IsOpen {z | Safe r ρ z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change ∀ᶠ x in 𝓝 z, Safe r ρ x
  rw [eventually_iff_near]
  intro x hx
  refine (hx.open hr.isOpen hz.1).and
    (ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_)
  obtain ⟨v, hv, hn⟩ := (isCompact_closedBall (0 : WVal) ρ).exists_near
    (hu.mono fun hu => mem_closedBall_zero_iff.mpr hu)
  exact sliced_near hr hz.1 (hz.2 v (mem_closedBall_zero_iff.mp hv)) hx hn

lemma compact_safe (hr : r.Good) {t s : ℝ} (ht : t < topTime) (hs : 0 < s) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ s ∧ ∀ z ∈ r.K ∩ {z | z 0 ≤ t}, Safe r ρ z := by
  refine choose_pos (eventually_iff_near.mpr fun _ hρ => (hρ.ev (ge_mem_nhds hs)).and ?_)
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨z, hz, hn⟩ := (hr.compact t ht).exists_near hx
  have hz' := hr.sub hz.1
  have h0 : Sliced (pertZ r z 0) := by
    simpa only [pertZ, pert, add_zero, show decode (r.b z) (r.w0 z) = _ from cx_base hr z hz']
      using (show Sliced (metric (r.A0 z)) from hr.sliced z hz')
  exact (hn.open hr.isOpen hz').and
    (ev_forall.mpr fun _ => ev_imp.mpr fun hu =>
      sliced_near hr hz' h0 hn (near_zero_of_le hρ hu))

def target (r : Rig) (s : ℝ) : Set (V 4) :=
  r.K ∪ (r.YZ '' sector r.a s)

lemma target_tail (hr : r.Good) {s} (hs : s ≤ r.cap) {z} (hz : z ∈ target r s)
    (ht : topTime - s ≤ z 0) : z ∈ r.YZ '' sector r.a s := by
  rcases hz with hz | hz
  · have ht' := (sub_le_sub_left hs topTime).trans ht
    have hm : z ∈ r.K ∩ {z | topTime - r.cap ≤ z 0} := ⟨hz, ht'⟩
    rw [hr.K_tail] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    exact ⟨y, ⟨(hr.sector_wall hy).1, (sub_le_sub_iff_left topTime).mp ht⟩, rfl⟩
  · exact hz

lemma target_props (hr : r.Good) {s} (hs : s ≤ r.cap) {z} (hz : z ∈ target r s) :
    z ∈ r.S ∧ z ∈ cone := by
  rcases hz with hz | ⟨y, hy, rfl⟩
  · exact ⟨hr.sub hz, hr.upper hz⟩
  · have hm := hr.sector_subset (sector_mono le_rfl hs hy)
    exact ⟨hr.maps_YZ hm, (hr.cone_YZ y hm).mpr hy.1.2.1⟩

lemma tailCompact (hr : r.Good) {b s} (hb : b < topTime) :
    IsCompact (sector r.a s ∩ {y | late y ≤ b}) := by
  have h := isCompact_zone_inter (outer_lt hr) (sub_pos.mpr hb) s
  refine (congrArg IsCompact ?_).mp h
  ext y
  simp only [sector, mem_inter_iff, mem_preimage, mem_ofPred, mem_Icc, late, sub_le_comm (c := b)]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

def slab : Set (V 4) := {z | z 0 < topTime}

lemma open_slab : IsOpen slab := isOpen_lt (continuous_apply 0) continuous_const

lemma relative_target (hr : r.Good) {s} (hs : s ≤ r.cap) :
    IsOpen (slab \ target r s) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hz'⟩
  obtain ⟨b, hb, hb'⟩ := exists_between (show z 0 < topTime from hz)
  have h : IsCompact (target r s ∩ {x | x 0 ≤ b}) := by
    rw [target, union_inter_distrib_right, ← image_inter_preimage]
    exact (hr.compact b hb').union ((tailCompact hr hb').image_of_continuousOn fun y hy =>
      (hr.cd_YZ y (hr.sector_subset (sector_mono le_rfl hs hy.1))).continuousAt.continuousWithinAt)
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds (show z ∈ _ from fun h => hz' h.1),
    (continuous_apply 0).continuousAt (gt_mem_nhds hb)] with x hx hb
  change x 0 < b at hb
  exact ⟨hb.trans hb', fun hx' => hx ⟨hx', hb.le⟩⟩

lemma transfer_sliced (hr : r.Good) {y} (hy : y ∈ r.buffer) {k}
    (hk : Slanted k) {u} (hm : pertY r y u ∈ k) :
    Sliced (pertZ r (r.YZ y) u) := by
  obtain ⟨hc, ht⟩ := hk.2 _ hm
  refine (SliceTransfer.of_pull_grad hc ((hr.cd_YZ y hy).differentiableAt (by simp))
    (by rw [one_smul, pertY_pull]) one_pos ?_).sliced
  have h := rad_pos_iff.mp hy.1.1
  change (Cone.ofSlice _).temporal (grad late y)
  rw [grad_late h]
  exact ht y h 0.4 ⟨by norm_num, le_rfl⟩

lemma exists_safe [SampleAPI] [ReducedAPI] (hr : r.Good) :
    ∃ k, Slanted k ∧ ∃ s ρ, 0 < s ∧ s ≤ r.cap ∧ 0 < ρ ∧
      (∀ y ∈ sector r.a s, ∀ u, ‖u‖ ≤ ρ → pertY r y u ∈ k) ∧
      ∀ z ∈ target r s, Safe r ρ z := by
  obtain ⟨k, hk, s, hs, hc, hY⟩ := exists_safeY hr
  obtain ⟨ρ, hρ, hρs, hK⟩ := compact_safe hr (sub_lt_self _ hs) hs
  refine ⟨_, hk, s, ρ, hs, hc, hρ, fun y hy u hu => hY y hy u (hu.trans hρs), fun z hz => ?_⟩
  by_cases h : z ∈ r.YZ '' sector r.a s
  · obtain ⟨y, hy, rfl⟩ := h
    have hm := hr.sector_subset (sector_mono le_rfl hc hy)
    exact ⟨hr.maps_YZ hm, fun u hu => transfer_sliced hr hm hk (hY y hy u (hu.trans hρs))⟩
  · have ht : z 0 < topTime - s := lt_of_not_ge (fun ht => h (target_tail hr hc hz ht))
    exact hK z ⟨Or.resolve_right hz h, ht.le⟩

lemma ChartAt.map_nhds {y} (h : ChartAt F y) : map F (𝓝 y) = 𝓝 (F y) := by
  apply (h.cd.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
  refine LinearMap.range_eq_top.mpr fun v => ⟨(jacmat F y)⁻¹ *ᵥ v, ?_⟩
  change fderiv ℝ F y _ = _
  rw [← jacmat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
    Matrix.one_mulVec]

def region (r : Rig) (s ρ : ℝ) : Set (V 4) :=
  {z | Safe r ρ z ∧ (z 0 < topTime - s ∨ z ∈ r.YZ '' r.buffer)}

lemma open_region (hr : r.Good) (s ρ : ℝ) : IsOpen (region r s ρ) := by
  have h : IsOpen (r.YZ '' r.buffer) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    rw [← (YZ_chart hr hy).map_nhds]
    exact image_mem_map (r.isOpen_buffer.mem_nhds hy)
  exact (open_safe hr ρ).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).union h)

lemma mem_region (hr : r.Good) {s ρ} (hs : s ≤ r.cap) {z} (hz : z ∈ target r s)
    (he : Safe r ρ z) : z ∈ region r s ρ := by
  refine ⟨he, ?_⟩
  rcases lt_or_ge (z 0) (topTime - s) with ht | ht
  · exact Or.inl ht
  · obtain ⟨y, hy, rfl⟩ := target_tail hr hs hz ht
    exact Or.inr ⟨y, hr.sector_subset (sector_mono le_rfl hs hy), rfl⟩

/-! ### Smooth cutoffs -/

abbrev unitSeg := Icc (0:ℝ) 1

lemma mul_unitSeg {a b} (ha : a ∈ unitSeg) (hb : b ∈ unitSeg) : a * b ∈ unitSeg :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

def step (x : ℝ) : ℝ := Real.smoothTransition (4 * x - 1)

lemma cd_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma step_unit (x : ℝ) : step x ∈ unitSeg :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma step_zero {x : ℝ} (hx : x ≤ 1/4) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hx])

lemma step_one {x : ℝ} (hx : 1/2 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

lemma step_germ_zero {x : ℝ} (hx : x < 1/4) : ∀ᶠ y in 𝓝 x, step y = 0 :=
  (eventually_le_nhds hx).mono fun _ => step_zero

lemma step_germ_one {x : ℝ} (hx : 1/2 < x) : ∀ᶠ y in 𝓝 x, step y = 1 :=
  (eventually_ge_nhds hx).mono fun _ => step_one

lemma cutoff [FiniteDimensional ℝ E] {D K U : Set E}
    (h : IsOpen (D \ K)) (hu : IsOpen U) (hK : K ⊆ U) :
    ∃ f : E → ℝ, (∀ x ∈ D, ContDiffAt ℝ ∞ f x) ∧
      (∀ x, f x ∈ unitSeg) ∧ (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧
      (∀ x ∈ D, x ∉ U → ∀ᶠ y in 𝓝 x, f y = 0) := by
  obtain ⟨f, hf, cf, rf⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, hg, cg, rg⟩ := h.exists_contDiff_support_eq (n := ⊤)
  have hf' (x) : f x ≠ 0 ↔ x ∈ U := by rw [← hf]; rfl
  have hg' (x) : g x ≠ 0 ↔ x ∈ D \ K := by rw [← hg]; rfl
  let p (x) := f x / (f x + g x)
  have hc (x) (hx : x ∈ U ∨ x ∈ D \ K) : ContDiffAt ℝ ∞ p x := by
    apply cf.contDiffAt.div (cf.contDiffAt.add cg.contDiffAt)
    have a := (rf (mem_range_self x)).1
    have b := (rg (mem_range_self x)).1
    rcases hx with hx| hx
    · exact (add_pos_of_pos_of_nonneg (a.lt_of_ne ((hf' x).mpr hx).symm) b).ne'
    · exact (add_pos_of_nonneg_of_pos a (b.lt_of_ne ((hg' x).mpr hx).symm)).ne'
  have hc' (x) (hx : x ∈ D) : ContDiffAt ℝ ∞ p x := hc x (by
    by_cases e : x ∈ K
    · exact Or.inl (hK e)
    · exact Or.inr ⟨hx, e⟩)
  refine ⟨step ∘ p, fun x hx => cd_step.contDiffAt.comp x (hc' x hx), fun _ => step_unit _, ?_, ?_⟩
  · intro x hx
    have hz : g x = 0 := by_contra fun e => ((hg' x).mp e).2 hx
    have hp : p x = 1 := by unfold p; rw [hz, add_zero, div_self ((hf' x).mpr (hK hx))]
    exact (hc x (.inl (hK hx))).continuousAt.eventually
      (step_germ_one (by rw [hp]; norm_num))
  · intro x hx hxu
    have hz : f x = 0 := by_contra fun e => hxu ((hf' x).mp e)
    have hp : p x = 0 := by unfold p; rw [hz, zero_div]
    exact (hc' x hx).continuousAt.eventually (step_germ_zero (by rw [hp]; norm_num))

/-- Margins and cutoffs. The late estimates start at `seam`, with a
smaller domain than earlier but not so small as to reach any nonlinear
cutoff effects outside that domain. -/
structure Buffer (r : Rig) where
  rig : r.Good
  s : ℝ
  ρ : ℝ
  s_pos : 0 < s
  cap : s ≤ r.cap
  pos : 0 < ρ
  k : Set (Mat 4 4)
  slanted : Slanted k
  in_k (y) : y ∈ sector r.a s → ∀ u : WVal, ‖u‖ ≤ ρ → pertY r y u ∈ k
  ψ : V 4 → ℝ
  cdψ (z) : z ∈ slab → ContDiffAt ℝ ∞ ψ z
  ψ_unit (z) : ψ z ∈ unitSeg
  ψ_on (z) : z ∈ target r s → ∀ᶠ x in 𝓝 z, ψ x = 1
  ψ_off (z) : z ∈ slab → z ∉ region r s ρ → ∀ᶠ x in 𝓝 z, ψ x = 0
  θ : WVal → ℝ
  cdθ : ContDiff ℝ ∞ θ
  θ_unit (u) : θ u ∈ unitSeg
  θ_on : ∀ᶠ u in 𝓝 0, θ u = 1
  θ_off (u) : ρ ≤ ‖u‖ → θ u = 0

lemma exists_buffer [SampleAPI] [ReducedAPI] (hr : r.Good) : Nonempty (Buffer r) := by
  obtain ⟨k, hk, s, ρ, hs, hc, hρ, hY, hZ⟩ := exists_safe hr
  obtain ⟨ψ, hψ, l, p, q⟩ := cutoff (relative_target hr hc) (open_region hr s ρ)
    (fun z hz => mem_region hr hc hz (hZ z hz))
  obtain ⟨θ, hθ, l', p', q'⟩ := cutoff
    (isOpen_univ.sdiff (isClosed_singleton (X := WVal) (x := 0)))
    Metric.isOpen_ball (singleton_subset_iff.mpr (Metric.mem_ball_self hρ))
  exact ⟨⟨hr, s, ρ, hs, hc, hρ, k, hk, hY, ψ, hψ, l, p, q,
    θ, contDiff_iff_contDiffAt.mpr (fun _ => hθ _ trivial), l', p' _ rfl,
    fun u hu => (q' u trivial (mt (mem_ball_zero_iff.mp) (not_lt.mpr hu))).self_of_nhds⟩⟩

def gate (r : Rig) (x : ℝ) : ℝ :=
  step ((x + r.a) / (r.a - r.wall))

lemma cd_gate (r : Rig) : ContDiff ℝ ∞ (gate r) :=
  cd_step.comp ((contDiff_id.add contDiff_const).div_const _)

lemma gate_pos (hr : r.Good) {x} (hx : gate r x ≠ 0) : -r.a < x := by
  by_contra! h
  exact hx (step_zero ((div_nonpos_of_nonpos_of_nonneg (by linarith only [h])
    (sub_nonneg.mpr hr.wall_lt.le)).trans (by norm_num)))

lemma gate_on (hr : r.Good) {x} (hx : -r.wall ≤ x) : gate r x = 1 :=
  step_one ((by norm_num : (1:ℝ)/2 ≤ 1).trans
    ((one_le_div (sub_pos.mpr hr.wall_lt)).mpr (by linarith only [hx])))

namespace Buffer

variable (P : Buffer r)

def seam : ℝ := topTime - P.s
abbrev sectorP : Set (V 4) := sector r.a P.s
abbrev regionP : Set (V 4) := region r P.s P.ρ

def knob (z : V 4) : ℝ := P.ψ z * gate r (r.F z)
def c (z : V 4) : ℝ := step (3 * P.knob z)

/-- Nonlinear selector and its additional state cutoff. -/
def gain (a : ℝ) (u : WVal) : ℝ := step a * P.θ (scaleW 0 u)
def amp (z : V 4) := P.gain (P.knob z)

lemma seam_mem : P.seam ∈ Ioo 0 topTime :=
  ⟨sub_pos.mpr (P.cap.trans_lt P.rig.cap_lt), sub_lt_self _ P.s_pos⟩

lemma sector_buffer {y} (hy : y ∈ P.sectorP) : y ∈ r.buffer :=
  P.rig.sector_subset (sector_mono le_rfl P.cap hy)

lemma sector_props {y} (hy : y ∈ P.sectorP) : r.YZ y ∈ r.S ∧ r.YZ y ∈ cone :=
  target_props P.rig P.cap (.inr (mem_image_of_mem _ hy))

lemma sector_time {y} (hy : y ∈ P.sectorP) : P.seam ≤ r.YZ y 0 :=
  sub_le_sub_left hy.2 topTime

lemma target_region {z} (hz : z ∈ target r P.s) : z ∈ P.regionP := by
  by_contra h
  exact zero_ne_one ((P.ψ_off _ (P.rig.time_lt _ (target_props P.rig P.cap hz).1)
    h).self_of_nhds.symm.trans (P.ψ_on _ hz).self_of_nhds)

lemma knob_off {z} (hz : z ∈ slab) (hn : z ∉ P.regionP) :
    P.knob =ᶠ[𝓝 z] (fun _ => 0) :=
  (P.ψ_off _ hz hn).mono fun _ h => by rw [knob, h, zero_mul]

lemma cd_knob {z} (hz : z ∈ slab) : ContDiffAt ℝ ∞ P.knob z := by
  by_cases h : z ∈ P.regionP
  · exact (P.cdψ _ hz).mul ((cd_gate r).contDiffAt.comp _ (P.rig.cd_F _ h.1.1))
  · exact contDiffAt_const.congr_of_eventuallyEq (P.knob_off hz h)

lemma cd_c {z} (hz : z ∈ slab) : ContDiffAt ℝ ∞ P.c z :=
  cd_step.contDiffAt.comp _ (contDiffAt_const.mul (P.cd_knob hz))

lemma cd_gain {a : E → ℝ} {u : E → WVal} {x}
    (ha : ContDiffAt ℝ ∞ a x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun t => P.gain (a t) (u t)) x :=
  (cd_step.contDiffAt.comp _ ha).mul
    (P.cdθ.contDiffAt.comp _ (cd_scaleW contDiffAt_const hu))

lemma cd_amp {p : V 4 × WVal} (hp : p.1 ∈ slab) :
    ContDiffAt ℝ ∞ (fun p : _ × _ => P.amp p.1 p.2) p :=
  P.cd_gain ((P.cd_knob hp).comp _ contDiffAt_fst) contDiffAt_snd

lemma gain_unit (a u) : P.gain a u ∈ unitSeg := mul_unitSeg (step_unit _) (P.θ_unit _)

lemma gain_scale (a u d) : P.gain a (scaleW d u) = P.gain a u := by
  rw [gain, gain, ← scaleW_mul, zero_mul]

lemma gain_bound (a u) : ‖scaleW 0 (P.gain a u • u)‖ ≤ P.ρ := by
  rw [(lin_scaleW _).map_smul, norm_smul_of_nonneg (P.gain_unit _ _).1]
  by_cases h : ‖scaleW 0 u‖ ≤ P.ρ
  · exact (mul_le_of_le_one_left (norm_nonneg _) (P.gain_unit _ _).2).trans h
  · rw [gain, P.θ_off _ (le_of_not_ge h), mul_zero, zero_mul]
    exact P.pos.le

lemma sliced_active {z} (hz : z ∈ P.regionP) (a u) :
    Sliced (pertZ r z (P.gain a u • u)) := by
  rw [pertZ, ← pert_proj]
  exact hz.1.2 _ (P.gain_bound a u)

lemma slanted_active {y} (hy : y ∈ P.sectorP) (a u) :
    pertY r y (P.gain a u • u) ∈ P.k := by
  rw [pertY, ← pert_proj]
  exact P.in_k _ hy _ (P.gain_bound a u)

lemma amp_off {z} (hc : P.c z ≠ 1) (u) : P.amp z u = 0 := by
  have h : P.knob z ≤ 1/4 := by
    by_contra! h
    exact hc (step_one (by linarith only [h]))
  rw [amp, gain, step_zero h, zero_mul]

lemma c_region {z} (hz : z ∈ slab) (hc : P.c z ≠ 0) : z ∈ P.regionP := by
  by_contra h
  exact hc (step_zero (by rw [(P.knob_off hz h).eq_of_nhds]; norm_num))

include P in
lemma F_YZ' {y} (hy : y ∈ r.buffer) : r.F (r.YZ y) = -ratioY y := by
  rw [P.rig.F_YZ _ hy, ratioY, neg_div]

lemma c_sector {z} (hz : z ∈ slab) (hc : P.c z ≠ 0)
    (ht : P.seam ≤ z 0) (hm : z ∈ cone) :
    z ∈ r.YZ '' P.sectorP := by
  obtain ⟨y, hy, rfl⟩ := (P.c_region hz hc).2.resolve_left (not_lt.mpr ht)
  have hsp := rad_pos_iff.mp hy.1.1
  have hF : -r.a < -ratioY y := by
    rw [← P.F_YZ' hy]
    apply gate_pos P.rig
    intro e
    exact hc (step_zero (by rw [knob, e, mul_zero]; norm_num))
  exact ⟨y, ⟨⟨hy.1.1, (P.rig.cone_YZ _ hy).mp hm,
    (ratioY_le_iff hsp).mp (neg_lt_neg_iff.mp hF).le⟩,
    (sub_le_sub_iff_left topTime).mp ht⟩, rfl⟩

lemma full_K {z} (hz : z ∈ r.K) : ∀ᶠ x in 𝓝 z, P.ψ x = 1 ∧ step (P.knob x) = 1 := by
  have hm : z ∈ slab := P.rig.time_lt _ (P.rig.sub hz)
  have hp := P.ψ_on z (.inl hz)
  have hk : P.knob z = 1 := by
    rw [knob, hp.self_of_nhds,
      gate_on P.rig (((P.rig.local_iff z hz).self_of_nhds.mp hz).2), one_mul]
  exact hp.and ((P.cd_knob hm).continuousAt.eventually (step_germ_one (by rw [hk]; norm_num)))

end Buffer

/-! ### Probes with cutoffs

We classify points as Early (in z, possibly near vertex) and Late (in y).
Those with cutoffs not identically off can be upgraded to `Ready`, which
gives also scaled estimates for the cutoffs, and reference hyperbolicity in
those coordinates.
-/

lemma Peg.const (δ : Hy ℝ) (a : G) (y : Hy E) :
    Peg δ (fun _ => a) y a :=
  ⟨.const a, by simp only [sub_self]; exact .zero, .const (.const _)⟩

lemma Probe.bound (hx : Probe r q d F x) : d ≲ 1 :=
  hx.parts.elim (fun h => h.1.bound) (fun h => h.1.bound)

lemma same_rpow_bound (hd : d ≐ 1) (hp : Ev (0 < d)) (q : ℝ) : d ^ q ≐ 1 := by
  simpa only [Real.one_rpow] using hd.rpow_pos hp (.of_forall one_pos) q

lemma Probe.pow_bound (hx : Probe r q d F x) : d ^ q ≲ 1 :=
  hx.parts.elim (fun h => h.2.rpow_bound) (fun h => (same_rpow_bound h.1 hx.pos q).1)

lemma scri_tip : (0 : V 4) ∈ scri := by simp [scri, topTime]

lemma id_bAt (r : Rig) (d : ℝ) : r.bAt d id = zoom d r.b := by
  funext x
  rw [Rig.bAt, zoom, pullB, jacmat_id, mul_one]
  rfl

structure Ready (P : Buffer r) (q : ℝ) (d : Hy ℝ) (F : V 4 → V 4)
    (x : Hy (V 4)) : Prop where
  probe : Probe r q d F x
  region : Ev (F (d • x) ∈ P.regionP)
  knob : AllJetAt .base 1 (zoom d (P.knob ∘ F)) x
  ψ : ∃ c, Peg (d ^ (0.8 : ℝ)) (zoom d (P.ψ ∘ F)) x c ∧ (d ≺ 1 → c = 1)
  slice (a u) : ∃ g, Sliced g ∧ Near (𝓝 g) (pert (r.bAt d F x) (r.wAt d F x) (P.gain a u • u))

structure Early (d : Hy ℝ) (x : Hy (V 4)) (z : V 4) : Prop where
  pos : Ev (0 < d)
  unit : ‖x‖ ≐ 1
  bound : d ≲ 1
  slab : z ∈ slab
  near : Near (𝓝 z) (d • x)

lemma norm_cone {x : V 4} (hx : x ∈ cone) : ‖x‖ = x 0 := by
  change rad (sp x) ≤ x 0 at hx
  conv_lhs => rw [← tx_sp x, norm_tx, Real.norm_eq_abs]
  rw [abs_of_nonneg ((rad_nonneg _).trans hx), max_eq_left ((norm_le_rad _).trans hx)]

lemma time_cone_pos {x : V 4} (hx : x ∈ cone) (hne : x ≠ 0) : 0 < x 0 :=
  (norm_cone hx) ▸ norm_pos_iff.mpr hne

lemma exists_early {b : ℝ} (hb : b < topTime) (hp : Ev (0 < d))
    (hx : Ev (d • x ∈ cone)) (ht : Ev ((d • x) 0 ≤ b))
    (he : (d • x) 0 ≐ d) : ∃ z, Early d x z := by
  have hn : ‖d • x‖ ≐ d :=
    (SameOrder.of_ev_eq (hx.mono fun hx => norm_cone hx)).trans he
  have hd : d ≲ 1 := hn.2.trans (by
    apply Bound.trans _ (.const b)
    apply Bound.of_le (.of_forall (norm_nonneg _))
    exact (hx.and ht).mono fun h => (norm_cone h.1).le.trans h.2)
  obtain ⟨z, hz⟩ := (hn.1.trans hd).shadowOne_norm
  refine ⟨z, hp, ?_, hd, lt_of_le_of_lt ((hz.apply 0).le (.const _) ht) hb, hz⟩
  apply SameOrder.trans _ (hn.divOne (hp.mono fun h => h.ne'))
  apply SameOrder.of_ev_eq
  filter_upwards [hp] with _ hp
  rw [norm_smul_of_nonneg hp.le, mul_div_cancel_left₀ _ hp.ne']

lemma early_scale {b : ℝ} (hb : b < topTime) {p : Hy (V 4)}
    (hp : Ev (p ∈ cone)) (hne : Ev (p ≠ 0)) (ht : Ev (p 0 ≤ b)) :
    ∃ (d : Hy ℝ) (x : Hy (V 4)) (z : V 4), Early d x z ∧
      Ev (p = d • x) ∧ Ev (p 0 = d) := by
  let d : Hy ℝ := p 0
  let x : Hy (V 4) := d⁻¹ • p
  have hd : Ev (0 < d) := (hp.and hne).mono fun h => time_cone_pos h.1 h.2
  have he : Ev (p = d • x) := hd.mono fun h => (smul_inv_smul₀ h.ne' _).symm
  obtain ⟨z, hz⟩ := exists_early (x := x) hb hd
    ((he.and hp).mono fun h => by rw [← h.1]; exact h.2)
    ((he.and ht).mono fun h => by rw [← h.1]; exact h.2)
    (.of_ev_eq (he.mono fun h => congrFun h.symm 0))
  exact ⟨_, _, _, hz, he, .of_forall rfl⟩

namespace Early

variable {z : V 4}

lemma tip (h : Early d x z) (hd : d ≺ 1) : z = 0 :=
  h.near.unique (Sample.near_vertex hd h.unit.1)

lemma scri (h : Early d x z) (hx : Ev (d • x ∈ scri)) : z ∈ scri := by
  have hn := h.near.map_nhds (continuous_rad.comp continuous_sp).continuousAt
  exact ⟨(hn.congr (hx.mono fun h => h.1)).unique (h.near.apply 0), h.slab⟩

lemma sample (h : Early d x z) (hz : z ∈ r.S) : Sample r 3.8 d id x := by
  refine ⟨h.pos, h.unit, ?_⟩
  by_cases hd : d ≺ 1
  · exact Or.inl ⟨hd, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨⟨h.bound, not_not.mp hd⟩, rfl, z, hz, h.near⟩)

local notation "rate" d:max => d ^ (0.8 : ℝ)

lemma peg_dil (h : Early d x z) :
    ∃ a, Peg (rate d) (fun y => (d, d • y)) x (a, z) ∧ (d ≺ 1 → a = 0) := by
  by_cases hd : d ≺ 1
  · obtain rfl := h.tip hd
    have v : d ≲ rate d := by
      refine .of_le (h.pos.mono fun hp => hp.le) ?_
      filter_upwards [h.pos, (near_zero_iff.mpr hd).ev (ge_mem_nhds zero_lt_one)] with _ hp h
      exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hp h (by norm_num))
    refine ⟨0, Peg.of_tiny ?_ (Probe.tiny_rate hd), fun _ => rfl⟩
    simp only [Prod.mk_zero_zero, sub_zero]
    refine AllJetAt.prodMk (.const (Budget.bound_base.mpr v.abs)) ?_
    simpa only [mul_one] using (AllJetAt.id (Budget.bound_base.mpr h.unit.1)).const_smul
      (Budget.bound_base.mpr v)
  obtain ⟨a, ha⟩ := h.bound.shadowOne
  exact ⟨a, .of_bulk
    (.prodMk (.const (Budget.bound_base.mpr h.bound.abs)) (dilJet h.near h.bound))
    (ha.prodMk h.near)
    (same_rpow_bound ⟨h.bound, not_not.mp hd⟩ h.pos _).2, fun hd' => (hd hd').elim⟩

lemma ready {P : Buffer r} (h : Early d x z) (hz : z ∈ P.regionP) :
    Ready P 3.8 d id x := by
  have hm := hz.1.1
  obtain ⟨b, peg, -⟩ := h.peg_dil
  refine ⟨.of_sample (h.sample hm), h.near.open (open_region P.rig _ _) hz,
    (peg.smooth ((P.cd_knob h.slab).comp (b, z) contDiffAt_snd)).bound,
    ⟨_, peg.smooth ((P.cdψ _ h.slab).comp (b, z) contDiffAt_snd), fun hd => ?_⟩, fun a u => ?_⟩
  · obtain rfl := h.tip hd
    exact (P.ψ_on _ (.inl (P.rig.lower scri_tip))).self_of_nhds
  · refine ⟨_, P.sliced_active hz a u, ?_⟩
    apply ((h.near.prodMk (Near.const (P.gain a u • u))).map_nhds
      (cd_pertZ P.rig hm).continuousAt).congr
    apply Ev.of_forall
    intro
    rw [id_bAt]
    exact (pert_change_scale _ _ _ _).symm

end Early

structure Late (P : Buffer r) (d : Hy ℝ) (x : Hy (V 4)) : Prop where
  pos : Ev (0 < d)
  sector : Ev (d • x ∈ P.sectorP)
  scale : gap x ≐ 1

namespace Late

variable {P : Buffer r}

lemma mk' (hp : Ev (0 < d)) (hs : Ev (d • x ∈ P.sectorP)) (he : gap (d • x) ≐ d) :
    Late P d x := by
  refine ⟨hp, hs, ?_⟩
  apply SameOrder.trans _ (he.divOne (hp.mono fun h => h.ne'))
  apply SameOrder.of_ev_eq
  filter_upwards [hp] with _ hp
  rw [gap_smul hp.le, mul_div_cancel_left₀ _ hp.ne']

lemma exists_scale {y : Hy (V 4)} (hy : Ev (y ∈ P.sectorP)) :
    ∃ (d : Hy ℝ) (x : Hy (V 4)), Late P d x ∧ Ev (y = d • x) ∧ Ev (gap y = d) := by
  obtain ⟨d, x, hg, he, hg', _, hp⟩ :=
    rescale_late P.rig (hy.mono fun h => sector_mono le_rfl P.cap h)
  refine ⟨_, _, ⟨hp.pos, ?_, .of_ev_eq hg'⟩, he, hg⟩
  exact (he.and hy).mono fun h => by rw [← h.1]; exact h.2

lemma zone (h : Late P d x) : Ev (x ∈ zone r.a) := by
  filter_upwards [h.pos, h.sector] with _ hp hs
  simpa only [inv_smul_smul₀ hp.ne'] using smul_mem_zone (inv_pos_of_pos hp) hs.1

lemma probe (h : Late P d x) : Probe r 0.8 d r.YZ x := by
  have he : gap (d • x) ≐ d := by
    simpa only [mul_one] using
      (SameOrder.of_ev_eq (h.pos.mono fun hp => gap_smul hp.le x)).trans
        (SameOrder.rfl.mul h.scale)
  have hd : d ≲ 1 :=
    he.2.trans ((Bound.of_le
      (h.sector.mono fun hy => (gap_pos (outer_lt P.rig) hy.1).le)
      (h.sector.mono fun hy => hy.2)).trans (.const _))
  exact .late P.rig h.pos hd h.zone h.scale (h.sector.mono fun hy => hy.2.trans P.cap)

lemma cutoff (h : Late P d x) :
    Ev (∀ᶠ z in 𝓝 x, P.ψ (r.YZ (d • z)) = 1 ∧
      P.knob (r.YZ (d • z)) = gate r (-ratioY z)) := by
  filter_upwards [h.pos, h.sector] with _ hp hs
  have hm := P.sector_buffer hs
  have hψ := (P.rig.cd_YZ _ hm).continuousAt.eventually
    (P.ψ_on _ (.inr (mem_image_of_mem _ hs)))
  have hc := (Reduction.cd_dil d x).continuousAt
  filter_upwards [hc.eventually hψ, hc.eventually (r.isOpen_buffer.eventually_mem hm)] with z hz hz'
  change d • z ∈ r.buffer at hz'
  change P.ψ (r.YZ (d • z)) = 1 at hz
  exact ⟨hz, by rw [Buffer.knob, hz, one_mul, P.F_YZ' hz', ratioY_smul hp]⟩

lemma ready (h : Late P d x) : Ready P 0.8 d r.YZ x := by
  refine ⟨h.probe,
    h.sector.mono (fun hs => P.target_region (.inr (mem_image_of_mem _ hs))),
    ?_, ⟨1, (Peg.const _ 1 _).congr (h.cutoff.mono fun hc => hc.mono fun _ hz => hz.1),
      fun _ => rfl⟩, ?_⟩
  · obtain ⟨y, hy, hn⟩ := exists_near_zone (outer_lt P.rig) h.zone h.scale
    have hc : ContDiffAt ℝ ∞ (fun z => gate r (-ratioY z)) y :=
      (cd_gate r).contDiffAt.comp y (contDiffAt_ratioY (rad_pos_iff.mp hy.1)).neg
    exact (AllJetAt.of_near hc hn).congr (h.cutoff.mono fun hc => hc.mono fun _ hz => hz.2)
  · intro a u
    obtain ⟨g, hg, hn⟩ := P.slanted.1.exists_near
      (h.sector.mono fun hs => P.slanted_active hs a u)
    exact ⟨g, (P.slanted.2 g hg).1, hn.congr (.of_forall (pert_change_scale _ _ _ _).symm)⟩

end Late

lemma Buffer.cover (P : Buffer r) {z : Hy (V 4)}
    (hz : Ev (z ∈ r.K)) (hne : Ev (z ≠ 0)) :
    (∃ (d : Hy ℝ) (x : Hy (V 4)), Ready P 3.8 d id x ∧
      Ev (z = d • x) ∧ Ev (z 0 = d) ∧ Ev (d ≤ P.seam)) ∨
    (∃ (d : Hy ℝ) (x : Hy (V 4)), Late P d x ∧
      Ev (z = r.YZ (d • x)) ∧ Ev (gap (d • x) = d)) := by
  rcases ev_or.mp (.of_forall (le_total (z 0) P.seam)) with ht | ht
  · obtain ⟨d, x, y, h, he, hg⟩ := early_scale P.seam_mem.2
      (hz.mono fun hz => P.rig.upper hz) hne ht
    obtain ⟨w, hw, hn⟩ := (P.rig.compact _ P.seam_mem.2).exists_near (hz.and ht)
    obtain rfl := h.near.unique (hn.congr he)
    exact Or.inl ⟨_, _, h.ready (P.target_region (.inl hw.1)), he, hg,
      (ht.and hg).mono fun h => h.2 ▸ h.1⟩
  · obtain ⟨y, hy⟩ := ev_exists.mp ((hz.and ht).mono fun h =>
      target_tail P.rig P.cap (.inl h.1) h.2)
    obtain ⟨d, x, h, he, hg⟩ := Late.exists_scale (P := P) (hy.mono fun h => h.1)
    exact Or.inr ⟨_, _, h,
      (hy.and he).mono fun h => by rw [← h.2, h.1.2],
      (hg.and he).mono fun h => by rw [← h.2, h.1]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP
