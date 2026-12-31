module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Equations
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.StressMoments
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Alignment
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Playback of a schedule

Physical scene along each slot agrees up to rotation (by Alignment),
and varies analytically on a common time scale. Uses the splicing
guarantees (`Deck.Replays`).
-/

namespace Theater

open scoped Asymptotic.Hyper

variable [Scale] {r : 𝓡}

private lemma band_room (hn : ‖r‖ = 1) (b) : Band 1 (r • room b) 1 := by
  refine ⟨zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro p
    have e : asymptoticUnitVec (d := 3) 2 = mk3 0 1 := by ext i; fin_cases i <;> rfl
    rw [e]
    exact congrArg (r • ·) (room_repeats b 1 (one_mem _) p)
  · exact (RegularOn.smul (.const r) (room_regular b)).ni
  · intro p v hv
    exact (Disc.const r).smul (Deck.room_disc b (mem_univ p) hv).disc
  · intro p
    simpa [norm_smul, hn] using (room_jet b p).norm

private lemma sign_room (hp : 0 < r) (b) {p} (hm : p ∈ strip 1) :
    0 < (jacobianWithin univ (r • room b) p).det := by
  change 0 < (jacobianWithin univ (fun p => r • room b p) p).det
  rw [det_jacobianWithin_smul_left, room_det b (strip_subset_rim hm), mul_one]
  exact pow_pos hp _

private lemma fits_chart {P : Play} {W ε T L}
    (g : P.Good W ε T L univ) (hp : 0 < r) (hn : ‖r‖ = 1)
    {t : 𝓡} {e : EvalParams} {k : Scene} {Y}
    (hy : k.Realizes e Y) (G : O2)
    (E : ∀ b, ∀ p ∈ tube (9 / 10), P.f t ((r • room b) p) = G.act (Y b p)) :
    k.FitsChart e (fun b => P.f t ∘ (r • room b)) := by
  have hr (b) : Regular (r • room b) := RegularOn.smul (.const r) (room_regular b)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Y, G.mat, 0, hy, G.transpose_mat_mul, ?_⟩
  · intro b
    exact g.regular_f.after (RegularOn.prod (.const t) (hr b))
  · exact fun b p => congrArg (P.f t) ((band_room hn b).periodic p)
  · intro b c p q ha hb e
    apply hy.chart.inj ha hb
    exact G.injective_act ((E b p ha).symm.trans (e.trans (E c q hb)))
  · intro b p ha
    rw [det_jacobianWithin_comp_left ((g.atAll t).det _)
      ((hr b).regAt Filter.univ_mem).diff]
    exact (sign_room hp b (strip_mono (by norm_num) ha)).ne'
  · intro b p ha
    rw [G.mulVec_mat, add_zero]
    exact E _ _ ha

variable {T : Theater} {W ε : ℝ} {U : Excursion.Schedule Excursion.Spot} {a b : Hyper (List Ang)}

private lemma step_playback {p} (hp : U.Performs p) {i} (hi : i < U.length) (δ t) :
    (T.playback r δ U).step i t = T.scene r δ (U.get i).atom (U.runs.phase i t) := by
  exact T.tape_scene r δ hp hi _

lemma Law.schedule
    (h : T.Law W ε)
    (hw : 1 < W) (hp : 0 < r)
    (hc : T.D.Can r U T.L.tick T.L.d.cap a b)
    (hf : T.L.d.Fits U)
    {e : EvalParams} (hl : T.L.turns ^ 3 ≤ e.L)
    {v : ℝ} (hv : e.L⁻¹ ≤ v) (ht : v ≤ T.L.tick * T.D.width)
    (δ) :
    (T.playback r δ U).Schedule e W v U.time
      (fun i x => T.D.anchor r δ a (r • room i x))
      (fun i x => T.D.anchor r δ b (r • room i x)) := by
  have v0 := e.Linv_pos.trans_le hv
  have p := hc.performs
  have H := h.reads hp hc.norm hl
  have R := h.replay.replays hc
  have g := h.deck.pulse.good
  have vt := ht.trans (mul_le_of_le_one_right p.min.le g.time_le)
  have idx {i} (hi : i < U.runs.n) : i < U.length := p.runs_n ▸ hi
  have atom {i} (hi : i < U.runs.n) := hc.depth (idx hi)
  have dur {i} (hi : i < U.runs.n) := p.runs_fits.le i hi
  have dur0 {i} (hi : i < U.runs.n) := p.min.trans_le (dur hi)
  have ph {i} (hi : i < U.runs.n) {t} (hs : t ∈ thicken v (U.runs.seg i)) :
      U.runs.phase i t ∈ collar :=
    thicken_radius_mono ((div_le_one (dur0 hi)).mpr (vt.trans (dur hi)))
      (U.runs.phase_thicken hi hs)
  have safe := H.safe δ
  refine {
    line0 := p.runs_start
    lined := p.runs_stop
    first := funext fun _ => funext fun _ =>
      congrFun (R.before δ (subset_thicken p.min le_rfl)).f _
    last := funext fun _ => funext fun _ =>
      congrFun (R.after δ (subset_thicken p.min le_rfl)).f _
    tape_ok := safe.ok.tape_ok hf
    physical := safe.tape_phys rfl hf
    rate := hv
    short := by
      change ‖U.runs.stop - U.runs.start‖ ≤ 1
      rw [p.runs_start, p.runs_stop, sub_zero, p.norm]
    size := p.runs_n
    duration := fun hi => p.runs_dur (idx hi)
    fits := ⟨v0, fun _ hi => vt.trans (dur hi)⟩
    work := hw
    good := ⟨_, ((R.good δ).time v0 ht).space e.Linv_pos ?_⟩
    base := band_room hc.norm
    sign := fun i _ hi => sign_room hp i (strip_mono (by norm_num) hi)
    chart := ?_
    plot := ?_
  }
  · rw [h.len_dcap]
    exact inv_anti₀ (pow_pos (zero_lt_one.trans h.laws.turns_lt) _) hl
  · intro i hi t hs
    rw [step_playback p (idx hi)]
    refine fits_chart (R.good δ) hp hc.norm (H.realizes δ (atom hi) (ph hi hs))
      (.proper (T.D.eta δ (U.get i).atom)) ?_
    intro b p hm
    have hrow : t ∈ thicken T.L.tick (U.runs.row i) :=
      thicken_mono vt U.runs.seg_row hs
    rw [R.f δ (idx hi) hrow]
    exact h.alignment.eq hc.norm δ (hc.fits.mono (atom hi).le) _ b (strip_mono (by norm_num) hm)
  · intro i hi t hs d hd
    have E (z) : U.runs.phase i (t + d * z) =
        U.runs.phase i t + z * (d / U.runs.dur i) := by unfold Timeline.phase; ring
    simp only [step_playback p (idx hi), E]
    apply H.plot δ (atom hi) (ph hi hs)
    rw [norm_div, div_le_iff₀ (dur0 hi), mul_comm]
    exact (hd.trans ht).trans (mul_le_mul_of_nonneg_right (dur hi) g.time_pos.le)

end Theater

/-!
## Crossing the fold

Transporting the additional tags, descending the skein with
launch data, and the physical seam lemma.
-/

section

variable [Scale]

namespace Badge

variable {p : Pass} {e e' : EvalParams} {B : Badge} {τ : 𝓡} {F : Force}

lemma Horizontal.carried (h : B.Horizontal) (p) : (B.carried p).Horizontal := by
  intro b y
  change p.load (p.h • B.W b) y 2 = _
  rcases p.sample y with k | ⟨x, k⟩
  · rw [k]; rfl
  · rw [k, Pi.smul_apply, Pi.smul_apply, h, smul_zero]

lemma Plot.carried {a : 𝓡 → Badge} (h : Plot a) (p : Pass) :
    Plot (fun z => (a z).carried p) where
  W b := p.load_disc (fun q => (Disc.const p.h).smul (h.W b q))
  a b := p.load_disc (h.a b)

lemma OK.carried (h : B.OK e F τ) (ha : p.Along e e') :
    (B.carried p).OK e' (F.carried p) τ := by
  have hr : e.R ≤ e'.R := by
    rw [ha.R_eq]
    exact le_mul_of_one_le_right e.R_pos.le ha.ok.ge
  refine {
    bW := fun b => (ha.load_band ((h.bW b).smul_le ha.ok.slim) (.of_zero fun x hx => by
      rw [((h.supp_W b).mono Pass.half_wide).eq_zero hx, smul_zero])).weaken hr
    ba := fun b => (ha.load_band (h.ba b) ((h.supp_a b).mono Pass.half_wide)).weaken hr
    supp_W := fun b => ha.ok.load_inTube _
    supp_a := fun b => ha.ok.load_inTube _
    safe := ?_
    off := ?_
    agrees := ?_
  }
  · intro b y
    simp only [Badge.carried]
    rcases p.sample y with k | ⟨x, k⟩
    · exact fun he => (he (k _)).elim
    · rw [k, k, ha.R_eq, mul_inv_rev, Pi.smul_apply, norm_smul, p.norm_h]
      exact fun he => mul_le_mul_of_nonneg_left (h.safe b _ he) (inv_nonneg.mpr ha.ok.factor_pos.le)
  · intro b y
    simp only [Badge.carried, Force.carried]
    rcases p.sample y with k | ⟨x, k⟩
    · exact fun _ => k _
    · rw [k, k]
      exact fun he => by rw [h.off _ _ he, mul_zero]
  · intro b y
    simp only [Badge.carried, Force.carried, Pi.add_apply]
    rcases p.sample y with k | ⟨x, k⟩
    · exact fun he => (he (k _)).elim
    · rw [k, k, k, k, k]
      intro he
      obtain ⟨hd, v, hv, hW, hF⟩ := h.agrees b _ he
      rw [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Pi.one_apply, sub_add_cancel,
        hW, ← mul_smul, hF]
      exact ⟨hd, _, mul_pos ha.ok.h_pos hv, rfl, mul_left_comm ..⟩

lemma Plot.comp_scale {a : 𝓡 → Badge} (h : Plot a) {v : 𝓡} (hv : ‖v‖ ≤ 1) :
    Plot (fun z => a (v * z)) :=
  ⟨fun b x => (h.W b x).scale_any hv, fun b x => (h.a b x).scale_any hv⟩

end Badge

namespace Series

variable {s : Series} {W T : ℝ} {i : ℕ}

namespace Good

variable (h : s.Good W T)
include h

lemma theater_law : s.theater.Law W h.law.choose := h.law.choose_spec

lemma skein_ok : s.skein.OK s.e := h.theater_law.skein h.pos h.norm h.ladder

variable [NearlyInternal.ColKernelTheory]

lemma plot_node {δ} {a : 𝓡 → Cassette} (ha : Cassette.Plot a)
    (hf : ∀ z, ‖z‖ < 1 → ∃ τ, s.Fits δ τ (a z)) (i) (hi : i ≤ s.top) :
    Cassette.Plot (fun z => s.node i (a z)) := by
  induction hi using Nat.decreasingInduction with
  | self => simpa
  | of_succ i hi ih =>
    simp_rw [s.node_descend hi]
    exact ⟨h.skein_ok.step_plot h.clock hi ih.spool
      (fun z hz => ((hf z hz).choose_spec _ hi).spool), ih.badge.carried _⟩

lemma launch {a δ K σ} (ha : Cassette.Launch (s.e s.top) δ K σ a)
    (i) (hi : i ≤ s.top) :
    Cassette.Launch (s.e i) (δ * s.scale i) K (fun z => σ (s.squeeze i * z))
      (fun z => s.node i (a (s.squeeze i * z))) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [show s.scale s.top = 1 from s.skein.delta_self, mul_one,
      show s.squeeze s.top = 1 from s.skein.squeeze_self]
    simpa only [one_mul, node_top]
  | of_succ i hi ih =>
    obtain ⟨l, w⟩ := h.skein_ok.step_launch h.clock hi ih.spool ih.weak
    have g := (h.skein_ok.above hi).along
    simp_rw [s.node_descend hi]
    rw [show s.scale i = _ from s.skein.delta_step hi, ← mul_assoc,
      show s.squeeze i = _ from s.skein.squeeze_step hi]
    simp_rw [mul_assoc (s.skein.squeeze _)]
    exact ⟨l, w, (ih.badges.comp_scale g.ok.squeeze_le).carried _,
      fun hz => (ih.badge (g.ok.shrink hz)).carried g,
      fun hz => (ih.horizontal (g.ok.shrink hz)).carried _⟩

end Good
end Series

namespace Pass.Align

private lemma raw {f g : Still} {p : Pass} {e e'}
    (h : p.Align e f.Y g.Y)
    (hf : f.Fine e) (hg : g.Fine e')
    (hm : f.m = g.m)
    (hh : f.c.badge.Horizontal)
    (hb : g.c.badge = f.c.badge.carried p) :
    g.raw = f.raw := by
  have a : Chart.push f.Y f.c.badge.a = Chart.push g.Y g.c.badge.a := by
    refine h.push_eq hf.periodic_a hg.periodic_a hf.badge.supp_a ?_ ?_
    · rw [hb]
      exact fun _ _ => load_zero_core (hf.badge.supp_a _)
    · rw [hb]
      exact fun b _ hx => h.ok.load_at (hf.badge.ba b).repeats (core_load hx)
  have w : Chart.push f.Y f.pushed = Chart.push g.Y g.pushed := by
    have ez b y : g.c.badge.W b y = p.load (p.h • f.c.badge.W b) y := by rw [hb]; rfl
    refine h.push_eq hf.periodic_pushed hg.periodic_pushed hf.supp_pushed ?_ ?_
    · intro b y hy
      rw [Still.pushed, ez, load_zero_core _ hy, Matrix.mulVec_zero]
      exact .of_zero fun _ hx => by rw [Pi.smul_apply, (hf.badge.supp_W b).eq_zero hx, smul_zero]
    · intro b x hx
      rw [Still.pushed, Still.pushed, ez, h.ok.load_at _ (core_load hx),
        h.jac _ hx, ← Matrix.mulVec_mulVec, h.ok.jac_transverse _ (hh b x), Pi.smul_apply]
      exact fun n hn y => congrArg (p.h • ·) ((hf.badge.bW b).repeats n hn y)
  unfold Still.raw
  rw [a, w, hm]

end Pass.Align

end

/-!
## Single-shot estimates at depth

Keep amplitude scaling for actual nonlinear solutions. For the
additional moment gain, use the exterior formula with weak
smallness in the spool. We can freeze the test at the nominal
chart: it then has no bandwidth cost even for one derivative.
-/

section

open Exterior Filter

variable [Scale]

namespace Shot

variable {W T δ : ℝ} {τ t : 𝓡} {s : Shot}

structure Small (s : Shot) (W T δ : ℝ) (τ : 𝓡) : Prop where
  ok : s.p.OK s.e W T
  clock : ‖s.u‖ ≤ 1
  fit : s.r.Fit s.e δ τ

namespace Small

variable (h : s.Small W T δ τ)
include h

lemma ready : s.Ready W T τ :=
  ⟨h.ok, h.clock, h.fit.ok, .inr h.fit.spool.smallCurl⟩

variable [NearlyInternal.ColKernelTheory]

lemma during {i} (a : s.Now T i t) :
    (s.atTime t).toSpool = s.r.toSpool.during s.p.tape s.e s.u (s.q i t) :=
  Spool.ext (h.ready.slot a) rfl

lemma fit_time (ht : t ∈ s.showtime T) : (s.atTime t).Fit s.e δ τ := by
  obtain ⟨i, a⟩ := exists_now ht
  refine ⟨?_, h.fit.badge, h.fit.horizontal⟩
  rw [h.during a]
  exact h.fit.spool.during h.ok.tape_ok h.ok.physical h.clock (h.ready.q_mem a)

lemma close (ht : t ∈ s.showtime T) (b p) :
    ‖s.motion t b p - s.p.chart t b p‖ ≤ s.e.L⁻¹ ^ 30 * δ ^ 2 := by
  have g := (h.fit_time ht).spool
  change ‖s.p.chart _ _ (p + _) - _‖ ≤ _
  apply ((h.ready.chart_band t b).norm_sub_le ..).trans
  rw [add_sub_cancel_left]
  trop [s.e.one_lt, g.x b p, g.pos]

lemma jac_close (ht : t ∈ s.showtime T) (b p) :
    ‖jacobianWithin univ (s.motion t b) p - jacobianWithin univ
      (s.p.chart t b) p‖ ≤ s.e.L⁻¹ ^ 29 * δ := by
  have g := (h.fit_time ht).spool
  have j := (h.ready.chart_band t b).cjac
  obtain ⟨_, a⟩ := exists_now ht
  change ‖jacobianWithin univ (Chart.motion (s.p.chart t) (s.atTime t).w b) p - _‖ ≤ _
  rw [(h.ready.fits a).1.motion_jac g.state, g.state.X_jac, mul_add, mul_one, add_sub_right_comm]
  apply um_add
  · apply (j.norm_sub_le ..).trans
    rw [State.X, add_sub_cancel_left]
    trop [s.e.one_lt, g.x b p, g.pos, g.small]
  · apply (norm_matMul_le ..).trans
    trop [j.bound ((s.atTime t).w.X b p), g.dx b p, s.e.one_lt, g.pos]

lemma second (ht : t ∈ s.showtime T) (b p v) :
    ‖dirDerivWithin univ v (jacobianWithin univ (s.motion t b)) p‖ ≤
      max (s.e.L ^ 2) (s.e.R * δ) * ‖v‖ := by
  have y := h.ready.chart_band t b
  have m := (h.ready.motion_band ht b).cjac
  have j := y.cjac
  have d := (m.sub (y.shrink s.e.inv_pos s.e.inv_range).cjac).rebind (h.jac_close ht b)
  have a := (d.cd v).bound p
  rw [(m.reg.regAt univ_mem).cdr.dirDerivWithin_sub (j.reg.regAt univ_mem).cdr] at a
  refine um_pass (a.trans ?_) (((j.cd v).bound p).trans ?_)
  · trop [s.e.one_lt, s.e.R_pos, h.fit.spool.pos]
  · trop [s.e.one_lt]

lemma curl (ht : t ∈ s.showtime T) (x) :
    ‖(s.raw t).ω x‖ ≤ s.e.L⁻¹ ^ 32 * δ :=
  (h.ready.strength ht (h.fit_time ht).spool.curl x).trans (by
    eval_bound s.e h.fit.spool.pos.le)

lemma vel (ht : t ∈ s.showtime T) (x) :
    ‖(s.raw t).b x‖ ≤ s.e.L⁻¹ ^ 32 * δ ^ 2 := by
  rw [h.ready.b_eq ht]
  exact ((h.ready.sized ht).vel_bound (h.ready.fine ht).state (h.fit_time ht).spool.N x).trans (by
    eval_bound s.e h.fit.spool.pos.le)

end Small
end Shot

namespace Shot

variable {s s' : Shot} {W T δ δ' : ℝ} {τ t t' : 𝓡}

lemma Ready.nominal (h : s.Ready W T τ) (ht : t ∈ s.showtime T) : Chart (s.p.chart t) :=
  (h.fits (exists_now ht).choose_spec).1

lemma Small.seam [NearlyInternal.ColKernelTheory] {p : Pass} (hp : p.OK s.e)
    (h : s.Small W T δ τ) (ht : t ∈ s.showtime T)
    (h' : s'.Small W T δ' τ) (ht' : t' ∈ s'.showtime T)
    (hm : (s.atTime t).toSpool.Match p (s'.atTime t').toSpool)
    (hb : (s'.atTime t').badge = (s.atTime t).badge.carried p)
    (he : ∀ b, ∀ x ∈ tube (17 / 20), s'.p.chart t' b (p.E x) = s.p.chart t b x) :
    Series.Seam s t s' t' p.E := by
  have f := h.fit_time ht
  have g := h'.fit_time ht'
  have y := h.ready.nominal ht
  have z := h'.ready.nominal ht'
  have al := hm.align hp f.spool.state g.spool.state y z he
  refine ⟨?_, fun b _ hx => (al.eq b _ hx).symm, ?_⟩
  · exact Pass.Align.raw al (h.ready.fine ht) (h'.ready.fine ht')
      (al.impulse hm f.spool g.spool.state) f.horizontal hb
  · intro b x hx
    rw [n, hm.N b hx, Matrix.mulVec_mulVec, hp.cov_left, Matrix.one_mulVec]
    rfl

lemma seam_id (a : s'.atTime t' = s.atTime t) (b : s'.p.chart t' = s.p.chart t) :
    Series.Seam s t s' t' id where
  raw := by unfold raw; rw [a, b]
  motion _ _ _ := by simp [motion, a, b]
  n _ _ _ := by simp [n, a, jacobianWithin_id]

end Shot

/-! ### Moments -/

namespace Roll

variable {f g : AsymptoticVector3 → 𝓡}

lemma sub (hf : Roll f) (hg : Roll g) : Roll (fun p => f p - g p) :=
  ⟨hf.reg.sub hg.reg, .of_zero fun p hp => by rw [hf.tube.eq_zero hp, hg.tube.eq_zero hp, sub_self]⟩

lemma diff (hf : Roll f) (v) : Roll (dirDerivWithin univ v f) :=
  ⟨hf.reg.cd uniqueDiffOn_univ v, .of_zero fun p hp => by
    exact (cds_congr_nhds (hf.tube.eventually_zero hp) [v]).trans (dirDerivWithin_const ..)⟩

lemma bound (hf : Roll f) {K} (hk : ∀ p, ‖f p‖ ≤ K) : ‖spoolIntegral f‖ ≤ K := by
  simpa [spoolIntegral] using norm_intervalIntegral_le hf.total (fun t _ =>
    norm_spaceIntegral_le (hf.slice t).1 zero_le_one (hf.unit.slice_off t) (fun _ => hk _))

lemma sub_eq (hf : Roll f) (hg : Roll g) :
    spoolIntegral f - spoolIntegral g = spoolIntegral (fun p => f p - g p) := by
  unfold spoolIntegral
  rw [← intervalIntegral_sub hf.total hg.total]
  exact congrArg _ <| funext fun t => (spaceIntegral_sub
    (hf.slice t) (hg.slice t)).symm

lemma zero (hf : Roll f) (i : Fin 2) :
    spoolIntegral (dirDerivWithin univ (asymptoticUnitVec i.castSucc) f) = 0 := by
  have h t : spaceIntegral (fun y => dirDerivWithin univ
    (asymptoticUnitVec i.castSucc) f (mk3 y t)) = 0 := by
    have m : Regular (fun y => mk3 y t) := RegOn.mk3 RegularOn.id (.const t)
    refine Eq.trans (congrArg spaceIntegral (funext fun y => ?_)) (spaceIntegral_dirDerivWithin
      (hf.reg.comp m (mapsTo_univ ..)) ⟨1, hf.unit.slice_off t⟩ (asymptoticUnitVec i))
    rw [(hf.reg.regAt univ_mem).cdr.dirDerivWithin_comp (m.regAt univ_mem).cdr (mapsTo_univ ..),
      (CDAt.mk3 HasRegularDerivAlongAt.id (HasRegularDerivAlongAt.const t)).eqn,
      show mk3 (asymptoticUnitVec i) 0 = asymptoticUnitVec
        i.castSucc by ext k; fin_cases i <;> fin_cases k <;> simp [asymptoticUnitVec]]
  simp [spoolIntegral, h]

lemma bound_adjusted {j k} (hf : Roll f) (hg : Roll g) (hj : Roll j) (hk : Roll k) {A}
    (h : ∀ p, ‖f p - g p - dirDerivWithin univ (asymptoticUnitVec 0) j p -
      dirDerivWithin univ (asymptoticUnitVec 1) k p‖ ≤ A) :
    ‖spoolIntegral f - spoolIntegral g‖ ≤ A := by
  rw [hf.sub_eq hg, ← sub_zero (spoolIntegral _), ← hj.zero 0, (hf.sub hg).sub_eq (hj.diff _),
      ← sub_zero (spoolIntegral _), ← hk.zero 1,
      ((hf.sub hg).sub (hj.diff _)).sub_eq (hk.diff _)]
  exact (((hf.sub hg).sub (hj.diff _)).sub (hk.diff _)).bound h

variable {e : EvalParams} {M : ℝ}

private lemma dot {w : AsymptoticVector3 → AsymptoticVector3} {n}
    {z} (hw : Regular w) (hn : Spool.Pad e M n) (hz : ‖z‖ < 1) :
    Roll (fun p => w p ⬝ᵥ n z p) where
  reg := hw.dot (hn.band hz).reg
  tube := .of_zero fun p hp => by rw [(hn.tube hz).eq_zero hp, dotProduct_zero]

lemma estimate {w n} {z} (hw : Band e.L⁻¹ w (e.L ^ 2))
    (hn : Spool.Negative e M n) (hz : ‖z‖ < 1) (hf : Roll f) (hg : Roll g)
    (err : ∀ p, ‖f p - g p - w p ⬝ᵥ n z p‖ ≤ e.L ^ 3 * M) :
    ‖spoolIntegral f - spoolIntegral g‖ ≤ e.L ^ 3 * M := by
  obtain ⟨a, j, k, ha, hj, hk, he⟩ := hn
  refine hf.bound_adjusted hg (dot hw.reg hj hz) (dot hw.reg hk hz) ?_
  intro p
  have d := (hw.reg.regAt (x := p) univ_mem).cdr
  rw [d.dirDerivWithin_dot (((hj.band hz).reg.regAt univ_mem).cdr),
    d.dirDerivWithin_dot (((hk.band hz).reg.regAt univ_mem).cdr)]
  have err := err p
  rw [he _ hz, dotProduct_add, dotProduct_add] at err
  have weak (u v : AsymptoticVector3) (hu : ‖u‖ ≤ e.L ^ 3) (hv : ‖v‖ ≤ M) :=
    (norm_dotProduct_le u v).trans (mul_le_mul hu hv (norm_nonneg _) (pow_nonneg e.L_pos.le 3))
  have c (i) : ‖dirDerivWithin univ (asymptoticUnitVec i) w p‖ ≤ e.L ^ 3 :=
    ((hw.dirDerivWithin_asymptoticUnitVec i).bound p).trans (by eval_bound e)
  have a' := weak _ _ ((hw.bound p).trans (by eval_bound e)) ((ha.band hz).bound p)
  have b' := weak _ _ (c 0) ((hj.band hz).bound p)
  have c' := weak _ _ (c 1) ((hk.band hz).bound p)
  exact le_trans (congrArg norm (by abel)).le (um_sub (um_sub (um_add err a') b') c')

end Roll

namespace Exterior

variable [NearlyInternal.ColKernelTheory] (i j : Fin 3) {x : AsymptoticVector3}

lemma band {e : EvalParams} {y : AsymptoticVector3 → AsymptoticVector3}
    (hy : Band e.L⁻¹ y 1) (hx : 1 < ‖x‖) :
    Band e.L⁻¹ (fun p => weight i j x (y p) (jacobianWithin univ y p)) (e.L ^ 2) := by
  have jac : Band e.L⁻¹ (jacobianWithin univ y) e.L := by simpa using hy.cjac
  have test (p) {v} (hv : ‖v‖ ≤ e.L⁻¹) :=
    disc_weight i j hx (hy.bdisc p hv) (jac.bdisc p hv)
  exact {
    pos := e.Linv_pos
    periodic := fun p => by dsimp; rw [hy.periodic, jac.periodic]
    ni := (regular_weight i j hx hy.reg hy.bound jac.reg).ni
    bound := fun p => by
      have b := test p (v := 0) (by rw [norm_zero]; exact e.Linv_pos.le)
      simpa using b.norm_le (show ‖(0 : 𝓡)‖ < 1 by simp)
    line := fun p _ hv => (test p hv).disc
  }

lemma diff (hx : 1 < ‖x‖) {y y' : AsymptoticVector3}
    {D D' : AsymptoticMatrix3} {A r : ℝ} (ha : 1 ≤ A) (hr : r < 1)
    (hy : ‖y‖ ≤ 1) (hd : ‖D‖ ≤ A) (dy : ‖y' - y‖ ≤ r) (dd : ‖D' - D‖ ≤ r) :
    ‖weight i j x y' D' - weight i j x y D‖ ≤ r * A ^ 2 := by
  let f := Function.uncurry (weight i j x)
  have line (u : AsymptoticVector3 × AsymptoticMatrix3) (hu : ‖u‖ ≤ 1) :
      WDisc (f (y, D)) (A ^ 2) (fun z => f ((y, D) + z • u)) := by
    apply WDisc.of_bdisc _ (by simp)
    exact disc_weight i j hx
      ((WDisc.line y ((norm_fst_le u).trans hu)).bdisc hy)
      ((WDisc.line D ((norm_snd_le u).trans (hu.trans ha))).bdisc hd)
  have d : ‖(y', D') - (y, D)‖ ≤ r := max_le dy dd
  have hit := WDisc.norm_sub_of_line line (d.trans_lt hr)
  rw [div_one] at hit
  exact hit.trans (mul_le_mul_of_nonneg_right d (sq_nonneg A))

end Exterior

section
variable [NearlyInternal.ColKernelTheory]
  {e : EvalParams} {W T δ K : ℝ}

lemma Shot.Small.error {s : Shot} {τ t : 𝓡}
    (h : s.Small W T δ τ) (ht : t ∈ s.showtime T)
    (i j : Fin 3) {x} (hx : 1 < ‖x‖) (hk : 1 ≤ K) (b p) :
    ‖(s.still t).test i j x b p -
      weight i j x (s.p.chart t b p) (jacobianWithin univ (s.p.chart t b) p) ⬝ᵥ s.n t b p‖ ≤
        s.e.L ^ 3 * (K * δ ^ 3) := by
  have y := h.ready.chart_band t b
  have m := (h.fit_time ht).spool
  have g := Exterior.diff i j hx s.e.one_lt.le
    (by trop [m.pos, m.small, s.e.one_lt]) (y.bound p)
    ((y.cjac.bound p).trans (by eval_bound s.e))
    ((h.close ht b p).trans ?_) (h.jac_close ht b p)
  · change ‖_ ⬝ᵥ s.n t b p - _‖ ≤ _
    rw [← sub_dotProduct]
    apply (norm_dotProduct_le ..).trans
    apply (mul_le_mul g (m.N b p) (norm_nonneg _) ((norm_nonneg _).trans g)).trans
    trop [s.e.one_lt, m.pos, hk]
  · trop [s.e.one_lt, m.pos, m.small]

/-- Launch hypotheses needed for far-field moments. -/
structure Cassette.Batch (e : EvalParams) (δ K : ℝ) (σ : 𝓡 → 𝓡) (c : 𝓡 → Cassette) : Prop where
  fit {z} : ‖z‖ < 1 → (c z).Fit e δ (σ z)
  plot : Plot c
  weak : Spool.Weak e δ K (fun z => (c z).toSpool)

variable {σ : 𝓡 → 𝓡} {c : 𝓡 → Cassette}

omit [NearlyInternal.ColKernelTheory] in
lemma Cassette.Launch.batch (h : Launch e δ K σ c) : Batch e δ K σ c :=
  ⟨h.fit, h.plot, h.weak⟩

lemma Playback.OK.far {p : Playback} {u}
    (h : p.OK e W T) (clock : ‖u‖ ≤ 1) (hc : Cassette.Batch e δ K σ c) :
    Shot.FarChange (fun z => .mk p e u (c z)) T δ K := by
  let s z := Shot.mk p e u (c z)
  have brief {z} (hz : ‖z‖ < 1) : (s z).Small W T δ (σ z) := ⟨h, clock, hc.fit hz⟩
  have h0 : ‖(0 : 𝓡)‖ < 1 := by simp
  intro z hz t ht x hx
  obtain ⟨a, g⟩ := Shot.exists_now ht
  have weak := hc.weak.during hc.plot.spool
    (fun _ hz => (hc.fit hz).spool) h.tape_ok h.physical clock ((brief h0).ready.q_mem g)
  let F z := (s z).still t
  have fine {z} (hz : ‖z‖ < 1) : (F z).Fine e := (brief hz).ready.fine ht
  have payload {z} (hz : ‖z‖ < 1) :
      ((c z).toSpool.during p.tape e u ((s 0).q a t)).w.N = (s z).n t :=
    congrArg (fun r => r.w.N) ((brief hz).during (i := a) (t := t) g).symm
  change ‖(F z).raw.b x - (F 0).raw.b x‖ ≤ K * e.L ^ 64 * (e.R * δ) * δ ^ 3
  have fit := (hc.fit h0).spool
  have pos : 0 ≤ e.L ^ 3 * (K * δ ^ 3) := by trop [weak.ample, e.one_lt, fit.pos]
  apply le_trans (b := e.L ^ 3 * (K * δ ^ 3)) _ (by
    trop [e.one_lt, e.R_pos, fit.pos, fit.floor, weak.ample])
  refine (pi_norm_le_iff_of_nonneg pos).mpr fun i => ?_
  rw [Pi.sub_apply, (fine hz).exterior i hx, (fine h0).exterior i hx, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun b _ => ?_
  have roll {z} (hz : ‖z‖ < 1) : Roll ((F z).test i j x b) :=
    ⟨(fine hz).regular_test i j hx b, (fine hz).supp_test i j x b⟩
  have y : Band e.L⁻¹ (p.chart t b) 1 := (brief h0).ready.chart_band t b
  refine Roll.estimate (Exterior.band i j y hx) (weak.neg b) hz (roll hz) (roll h0) ?_
  intro q
  rw [payload hz, payload h0, Pi.sub_apply, dotProduct_sub, sub_sub_sub_comm]
  exact um_sub ((brief hz).error ht i j hx weak.ample b q)
    ((brief h0).error ht i j hx weak.ample b q)

end

namespace Cassette

variable [NearlyInternal.ColKernelTheory]
  {e : EvalParams} {δ K : ℝ} {σ : 𝓡 → 𝓡} {c : 𝓡 → Cassette}
  {T : Tape} {u : 𝓡}

def run (c : Cassette) (T : Tape) (e : EvalParams) (u : 𝓡) : Cassette :=
  ⟨c.toSpool.run T e u, c.badge⟩

lemma Fit.run {a : Cassette} {τ} (h : a.Fit e δ τ)
    (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1) :
    (a.run T e u).Fit e δ τ :=
  ⟨h.spool.run ht hp hu, h.badge, h.horizontal⟩

lemma Plot.run (h : Plot c) (hf : ∀ z, ‖z‖ < 1 → (c z).toSpool.Fit e δ)
    (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1) :
    Plot (fun z => (c z).run T e u) :=
  ⟨h.spool.run hf ht hp hu, h.badge⟩

lemma Batch.run (h : Batch e δ K σ c)
    (ht : T.OK e) (hp : T.Physical e) (hu : ‖u‖ ≤ 1) :
    Batch e δ K σ (fun z => (c z).run T e u) where
  fit hz := (h.fit hz).run ht hp hu
  plot := h.plot.run (fun _ hz => (h.fit hz).spool) ht hp hu
  weak := h.weak.during h.plot.spool (fun _ hz => (h.fit hz).spool)
    ht hp hu T.end_mem

variable {P Q : Page} {p : Pass} {e' : EvalParams}

def latch (c : Cassette) (P : Page) (e : EvalParams) (u : 𝓡) : Cassette :=
  ⟨P.latch c.toSpool e u, c.badge⟩

lemma Fit.latch {a : Cassette} {τ} (h : a.Fit e δ τ)
    (g : P.OK e) (ha : P.Above e e' p Q) (hu : ‖u‖ ≤ 1) :
    (a.latch P e u).Fit e δ τ :=
  ⟨g.latch h.spool hu ha, h.badge, h.horizontal⟩

lemma Plot.latch (h : Plot c) (hf : ∀ z, ‖z‖ < 1 → (c z).toSpool.Fit e δ)
    (g : P.OK e) (ha : P.Above e e' p Q) (hu : ‖u‖ ≤ 1) :
    Plot (fun z => (c z).latch P e u) :=
  have a := ha.correction g
  (h.run hf (g.ok.tape_ok a) (g.tape_phys rfl a) hu).run
    (fun _ hz => g.correct (hf _ hz) hu a)
    (g.ok.tape_ok ha.graft) (g.tape_phys rfl ha.graft) hu

lemma Batch.latch (h : Batch e δ K σ c)
    (g : P.OK e) (ha : P.Above e e' p Q) (hu : ‖u‖ ≤ 1) :
    Batch e δ K σ (fun z => (c z).latch P e u) :=
  have a := ha.correction g
  (h.run (g.ok.tape_ok a) (g.tape_phys rfl a) hu).run
    (g.ok.tape_ok ha.graft) (g.tape_phys rfl ha.graft) hu

end Cassette

end


section
variable [Scale]

lemma Cassette.eq {a b : Cassette} (hab : a.toSpool = b.toSpool)
    (ht : a.badge = b.badge) : a = b := by
  cases a; cases b
  exact congrArg₂ _ hab ht

namespace Shot.Ready

structure Ends (s : Shot) (T : ℝ) (d : 𝓡) : Prop where
  zero : (0 : 𝓡) ∈ s.showtime T
  d_mem : d ∈ s.showtime T
  first : s.atTime 0 = s.r
  last : s.atTime d = s.r.run s.p.tape s.e s.u

lemma ends [NearlyInternal.ColKernelTheory] {s : Shot} {W T τ d A B} (h : s.Ready W T τ)
    (g : s.p.Schedule s.e W T d A B) : Ends s T d where
  zero := g.line0 ▸ subset_thicken h.pos s.line.start_mem
  d_mem := g.lined ▸ subset_thicken h.pos s.line.stop_mem
  first := g.line0 ▸ h.start
  last := g.lined ▸ Cassette.eq (Spool.ext h.stop rfl) rfl

end Shot.Ready

namespace Series

def showOf (s : Series) (i : ℕ) := s.theater.playback (s.base i)

def anchor (s : Series) (i : ℕ) (d : 𝓡) (l) (b) (x) :=
  s.theater.D.anchor (s.base i) d l (s.hub i b x)

def shortShow (s : Series) (i : ℕ) (d) := s.showOf i d (s.loom.short i)

def joinShow (s : Series) (i : ℕ) := s.showOf (i + 1) 0 (s.loom.join i)

namespace Good

variable {s : Series} {W T : ℝ} {i : ℕ} (h : s.Good W T)
include h

lemma rate_i (hi : i ≤ s.top) : (s.e i).L⁻¹ ≤ T :=
  (h.skein_ok.L_eq hi).symm ▸ h.rate

lemma base_norm (i) : ‖s.base i‖ = 1 := h.theater_law.base_norm h.norm i

lemma base_pos (i) : 0 < s.base i := h.theater_law.base_pos h.pos i

lemma reads (hi : i ≤ s.top) : s.theater.Reads (s.base i) (s.e i) :=
  h.theater_law.reads (h.base_pos i) (h.base_norm i) (h.ladder.room hi)

lemma schedule (hi : i ≤ s.top) {U a b}
    (hc : s.theater.D.Can (s.base i) U s.loom.tick s.loom.d.cap a b)
    (hf : s.loom.d.Fits U) (d) :
    (s.showOf i d U).Schedule (s.e i) W T U.time (s.anchor i d a) (s.anchor i d b) :=
  h.theater_law.schedule h.work (h.base_pos i) hc hf (h.ladder.room hi)
    (h.rate_i hi) h.width d

lemma nil (i d) : s.anchor i d .nil = s.hub i := by
  unfold anchor
  rw [h.theater_law.alignment.anchor_nil (h.base_norm _)]
  rfl

lemma short_show (hi : i ≤ s.top) (d) :
    (s.shortShow i d).Schedule (s.e i) W T (s.loom.short i).time (s.hub i) (s.hub i) := by
  rw [← h.nil i d]
  exact h.schedule hi (h.theater_law.can_short (h.base_norm i) hi)
    (h.theater_law.laws.short hi).1 d

lemma join_show (hi : i < s.top) :
    (s.joinShow i).Schedule (s.e (i + 1)) W T (s.loom.join i).time
      (s.anchor (i + 1) 0 (s.loom.stem 1)) (s.hub (i + 1)) := by
  rw [← h.nil (i + 1) 0]
  exact h.schedule hi (h.theater_law.can_join (h.base_norm _) hi)
    (h.theater_law.laws.join hi).1 0

variable [NearlyInternal.ColKernelTheory]

lemma loop_ready (hi : i ≤ s.top)
    {τ} {a : Cassette} (ha : a.OK (s.e i) τ)
    (hu : ‖s.u‖ ≤ (s.e i).R⁻¹ ^ 6 ∨ a.w.SmallCurl (s.e i)) (d) :
    (s.loop i d a).Ready W T τ ∧ (s.loop i d a).raw 0 = a.read (s.hub i) ∧
      a.Photo (s.e i) (s.hub i) := by
  have g := h.short_show hi d
  have r : (s.loop i d a).Ready W T τ := ⟨g.toOK, h.clock, ha, hu⟩
  have ends := r.ends g
  have ec : (s.loop i d a).p.chart 0 = s.hub i := g.first
  have photo := r.photo ends.zero
  rw [ends.first, ec] at photo
  exact ⟨r, by rw [Shot.raw, ends.first, ec]; rfl, photo⟩

lemma loop_alias (hi : i ≤ s.top) (hu : ‖s.u‖ < (s.e i).R⁻¹ ^ 6)
    {τ} {a : Cassette} (ha : a.OK (s.e i) τ) (d) :
    (s.loop i d a).raw (s.loom.short i).time =
      (s.loop i 0 a).raw (s.loom.short i).time := by
  have end_eq (d) :
      (s.loop i d a).raw (s.loom.short i).time =
        (a.run (s.shortShow i d).tape (s.e i) s.u).read (s.hub i) := by
    have g := h.short_show hi d
    have r : (s.loop i d a).Ready W T τ := ⟨g.toOK, h.clock, ha, .inl hu.le⟩
    rw [Shot.raw, (r.ends g).last,
      show (s.loop i d a).p.chart _ = s.hub i from g.last]
    rfl
  rw [end_eq, end_eq]
  suffices a.run (s.shortShow i d).tape (s.e i) s.u = a.run (s.shortShow i 0).tape (s.e i) s.u by
    rw [this]
  rw [← EvalParams.norm_clock] at hu
  have hp := (norm_nonneg _).trans_lt hu
  have hv : ‖s.u / (s.e i).clock‖ < 1 := by rw [norm_div]; exact (div_lt_one hp).mpr hu
  have eq := (h.reads hi).aliasing (h.theater_law.laws.short hi).1
    (h.theater_law.laws.child hi).sym ha.force ha.state d hv
  rw [mul_div_cancel₀ _ (norm_pos_iff.mp hp)] at eq
  exact Cassette.eq (Spool.ext eq rfl) rfl

lemma plot_join (hi : i < s.top) {δ} {a : 𝓡 → Cassette}
    (hp : Cassette.Plot (fun z => s.node (i + 1) (a z)))
    (hf : ∀ z, ‖z‖ < 1 → ∃ τ, (s.node (i + 1) (a z)).Fit (s.e (i + 1)) δ τ) :
    Cassette.Plot (fun z => (s.join i (a z)).r) :=
  hp.latch (fun _ hz => (hf _ hz).choose_spec.spool)
    (h.skein_ok.page hi) (h.skein_ok.above hi) h.clock

omit [NearlyInternal.ColKernelTheory] in
lemma short_small (hi : i ≤ s.top) {a δ τ} (ha : (s.node i a).Fit (s.e i) δ τ) :
    (s.short i a).Small W T δ τ :=
  ⟨(h.short_show hi 0).toOK, h.clock, ha⟩

lemma join_small (hi : i < s.top) {a δ τ}
    (ha : (s.node (i + 1) a).Fit (s.e (i + 1)) δ τ) :
    (s.join i a).Small W T δ τ :=
  ⟨(h.join_show hi).toOK, h.clock,
    ha.latch (h.skein_ok.page hi) (h.skein_ok.above hi) h.clock⟩

lemma linked {δ τ a} (ha : s.Fits δ τ a) : s.Linked a := by
  suffices ∀ i < s.top,
      Seam (s.join i a) 0 (s.short i a) (s.loom.short i).time s.pass.E ∧
      Seam (s.join i a) (s.loom.join i).time
        (s.short (i + 1) a) (s.loom.short (i + 1)).time id by
    exact ⟨fun hi => (this _ hi).1, fun hi => (this _ hi).2⟩
  intro i hi
  have above := h.skein_ok.above hi
  have parent := h.skein_ok.page hi
  have child := h.skein_ok.page hi.le
  have fp := ha _ hi
  have fc := ha _ hi.le
  have cor := parent.correct fp.spool h.clock (above.correction parent)
  obtain ⟨enter, leave⟩ := parent.seam child above h.clock fp.spool fc.spool (by
    rw [s.node_descend hi]
    exact cor.match_carried above.ok)
  have join := h.join_small hi fp
  have cp := h.short_small hi fp
  have cc := h.short_small hi.le fc
  have gj := h.join_show hi
  have gp := h.short_show hi 0
  have gc := h.short_show hi.le 0
  have ej := join.ready.ends gj
  have ec := cc.ready.ends gc
  constructor
  · apply Shot.Small.seam above.ok join ej.zero cc ec.d_mem
    · rw [ej.first, ec.last]; exact enter
    · exact congrArg Cassette.badge (s.node_descend hi a)
    · change ∀ b x, _ → (s.shortShow i 0).chart _ b _ = (s.joinShow i).chart _ b x
      rw [gc.last, gj.first]
      exact fun b _ hx => (h.theater_law.anchor_stem h.pos hi b (tube_mono (by norm_num) hx)).symm
  · refine Shot.seam_id ?_ (gp.last.trans gj.last.symm)
    rw [(cp.ready.ends gp).last, ej.last]
    exact Cassette.eq leave.symm rfl

lemma far_short (hi : i ≤ s.top) {δ K σ} {a : 𝓡 → Cassette}
    (ha : Cassette.Launch (s.e i) δ K σ (fun z => s.node i (a z))) :
    Shot.FarChange (fun z => s.short i (a z)) T δ K :=
  (h.short_show hi 0).far h.clock ha.batch

lemma far_join (hi : i < s.top) {δ K σ} {a : 𝓡 → Cassette}
    (ha : Cassette.Launch (s.e (i + 1)) δ K σ (fun z => s.node (i + 1) (a z))) :
    Shot.FarChange (fun z => s.join i (a z)) T δ K :=
  (h.join_show hi).far h.clock (ha.batch.latch (h.skein_ok.page hi) (h.skein_ok.above hi) h.clock)

end Good
end Series
end

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
