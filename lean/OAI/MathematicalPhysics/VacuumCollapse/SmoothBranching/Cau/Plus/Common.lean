module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.GeoExit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# Causal supplements

Using the workspace escapes to get the last of the crossing claims
(all distant launches). Bringing in the recognition propositions under
the hypotheses of A and C; reducing the exit-diamond results to the
corresponding canonical horizon diamonds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false

open Set Filter Lor World
open scoped ContDiff Topology

public class HessAPI : Prop where
  zero {N : Mfd 4} {g h : Lor N} {P D : Set N} {F : Sky N} :
    F.Frame g h P D → Collar.Good ⟨g, h, F.Ω, P, D⟩ →
    g.RicciFlat 2 P → Sky.Strong h P D → HessZero h P D F.Ω

section Further
variable {w : Workspace} {B : Set w.N} {F : Sky w.N}

/-! ## Distant launch -/

lemma bounded_start (hw : w.Frame) (hemb : Topology.IsEmbedding w.σ) :
    ∃ R, ∀ q, w.σ q ∈ w.I → ‖q‖ ≤ R := by
  have hc : IsCompact (w.σ ⁻¹' w.I) := by
    rw [hemb.isCompact_iff, image_preimage_eq_inter_range, hw.range_σ]
    refine Eq.mp (congrArg IsCompact ?_) (hw.ibox.isCompact (isCompact_singleton (x := 0)))
    ext x
    exact and_congr_right fun hx =>
      (hw.start_i hx).symm.trans ⟨fun h => ⟨hw.i_W hx, h⟩, fun h => h.2⟩
  exact hc.exists_bound_of_continuousOn continuousOn_id

variable [GeoAPI]
local notation "M" => B ∩ w.P

lemma cross (hw : w.Good) (hg : w.g.Regular 2 M) (l : Initial) {x}
    (hx : x ∈ w.P) :
    let p := w.g.launch w.σ l
    p.base ∈ M → p.vec ≠ 0 →
    Tendsto (w.g.pos M p) (upperEnd (w.g.life M p)) (𝓝 x) →
    l ∈ w.g.crossings w.P M (w.P ∩ frontier M) w.σ := by
  intro p hp hv ht
  let s := w.g.life M p
  have h0 : 0 ∈ s := hg.lives_zero hp
  have ne : s.Nonempty := ⟨0, h0⟩
  have oc := w.g.life_ordConnected M p
  have := upperEnd_neBot ne
  -- Endpoint in P gives regular continuation and is outside M.
  have hxn : x ∉ M := fun h => hg.no_endpoint hp hv (.inl rfl) h ht
  obtain ⟨b, hb, hbl, he⟩ := hw.regular.endpoint hv oc ne
    (life_mono inter_subset_right) (.inl rfl) hx (ht.congr' <|
      (upperEnd_mem s).mono fun _ h => (Lives.pos_mono h hw.regular inter_subset_right).symm)
  have hlt : 0 < b := by
    refine (ge_of_tendsto hb (upperEnd_ge h0)).lt_of_ne ?_
    rintro rfl
    exact hxn (he ▸ by simpa)
  refine ⟨b, hlt, hbl, ?_, he.symm ▸ hxn, he.symm ▸ ?_⟩
  · intro t h
    obtain ⟨u, hu, hlu⟩ := ((upperEnd_mem s).and (hb.eventually (lt_mem_nhds h.2))).exists
    have hlive : w.g.Lives M p t := oc.out h0 hu ⟨h.1, le_of_lt hlu⟩
    exact hlive.pos_mono hw.regular inter_subset_right ▸ hlive.pos_mem
  · rw [hg.isOpen.frontier_eq]
    exact ⟨hx, isClosed_closure.mem_of_tendsto ht ((upperEnd_mem s).mono fun _ h =>
      subset_closure (Lives.pos_mem h)), hxn⟩

variable [PathTheory] [LimitAPI] [ObserverAPI]

lemma distant (hw : w.Good) (hb : w.Pre B)
    (mg : w.g.MG M w.σ) (ends : w.g.Ends M w.P w.D) : Distant w.g M w.σ w.P := by
  obtain ⟨R, hR⟩ := bounded_start hw.toFrame mg.embedding
  refine ⟨R, fun l hl => ?_⟩
  let p := w.g.launch w.σ l
  have hp' : p.base ∈ range w.σ := mem_range_self l.1
  have hp := hb.range_M hw hp'
  have hg : w.g.Regular 2 M := hw.regular.mono mg.isOpen inter_subset_right
  have hσ : w.g.InitialSlice w.σ := ⟨(cdOn_univ.mp mg.cd).of_le (by decide), mg.spacelike⟩
  have hu : w.g.UnitTime p := hσ.launch_unit hg (hb.range_M hw) l
  have hc : w.g.IsCausal p := (hg.good _ hp).causal_of_time hu.1
  have hv := (hg.good _ hp).ne_zero hu.1
  have hc' := hg.causalOn_pos hc
  rw [hw.same.causalOn] at hc'
  let s := w.g.life M p
  have h0 : 0 ∈ s := hg.lives_zero hp
  have ne : s.Nonempty := ⟨0, h0⟩
  have oc := w.g.life_ordConnected M p
  have := upperEnd_neBot ne
  have ht := hb.exit hw oc ne hc' (mapsTo_pos.mono_right inter_subset_left)
  obtain ⟨x, hxd, ht⟩ := ht.resolve_right (by
    rintro ⟨hi, _⟩
    obtain ⟨t, hi, hm, he⟩ := (hi.and ((upperEnd_mem s).and (upperEnd_ge h0))).exists
    have c := hg.causal_pos hc h0 hm he
    rw [hw.same.causal_rel, pos_zero] at c
    rw [hw.range_σ] at hp'
    exact hl.not_ge (hR l.1 (hw.past_I
      (c.mono (inter_subset_left.trans (hb.subset_W hw))) hi hp'.2.ge)))
  have hx : x ∈ w.P := by
    by_contra hx
    obtain ⟨_, he⟩ := ends
    have h := (he.edge hp hc ⟨hxd, hx⟩ ht).2
    rw [hu.2] at h
    norm_num at h
  exact cross hw hg l hx hp hv ht

/-! ## Common supplement -/

public theorem further [RecognitionAPI] [SkyTestAPI] [HessAPI]
    (hw : w.Good) (hb : w.Pre B)
    (mg : w.g.MG M w.σ) (complete : w.g.PastComplete M) (ends : w.g.Ends M w.P w.D)
    (strong : w.g.StronglyCausal w.P)
    (sky : F.End w.g w.h M B w.P w.D) (edge : F.Ok w.g w.h w.P w.D)
    (exh : w.g.Exhausts M w.P w.D)
    (ok : Collar.Strong ⟨w.g, w.h, F.Ω, w.P, w.D⟩ ∧ WaveZero w.h w.P w.D F.Ω)
    (vac : w.g.RicciFlat 2 w.P)
    {prof : Emitter.Profile} {wind : Bool}
    (dom : prof.D = disk)
    (facts : Emitter.Facts prof w.ic w.g M wind) :
    Further w.g M w.σ w.P w.h B F := by
  have ne := mg.connected.nonempty
  have past := hb.pastSet_physical hw
  have gh := mg.cauchy.gh mg.toGoodOn mg.isOpen
  obtain ⟨h, h'⟩ := SkyTestAPI.test ok.1 edge sky ne mg.isOpen past exh
  refine ⟨distant hw hb mg ends,
    RecognitionAPI.recognized hw.regular strong ne mg.isOpen inter_subset_right
      past gh complete ends, h, h', ?_, ?_⟩
  · -- Finite parameter, timelike
    intro p hp hc hn
    have hv : p.vec ≠ 0 := by
      intro h
      exact hn (by rw [normSq, h, bil_zero_left])
    rcases hb.exit_geo hw dom facts hp hc hv
      with ⟨x, hx, ht⟩ | ⟨hb, -⟩
    · have hxp : x ∈ w.P := by
        by_contra h
        obtain ⟨_, he⟩ := ends
        exact hn (he.edge hp hc ⟨hx, h⟩ ht).2
      have ne : (w.g.life M p).Nonempty := ⟨0,
        (hw.regular.mono mg.isOpen inter_subset_right).lives_zero hp⟩
      have := upperEnd_neBot ne
      obtain ⟨b, hb, -⟩ := hw.regular.endpoint hv (w.g.life_ordConnected M p) ne
        (life_mono inter_subset_right) (.inl rfl) hxp (ht.congr' <|
          (upperEnd_mem _).mono fun _ h =>
            (Lives.pos_mono h hw.regular inter_subset_right).symm)
      exact ⟨b, fun _ ht => ge_of_tendsto hb (upperEnd_ge ht)⟩
    · exact hb
  · intro D hd
    have he : D = w.D := by
      rw [← sdiff_union_of_subset hd.sub, ← hd.image, edge.image,
        sdiff_union_of_subset edge.sub]
    subst D
    exact ⟨ok.2, HessAPI.zero hd ok.1.toGood vac⟩

end Further

/-! ## Large values -/
open MeasureTheory
open scoped ENNReal

lemma patches {α : Type} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (score : α → ℝ) {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ n : ℝ, ∃ S : Set α, ∃ v, MeasurableSet S ∧
      c ≤ v * μ S ∧ ∀ x ∈ S, n < score x ∧ v ≤ f x) :
    (∫⁻ x, f x ∂μ) = ⊤ := by
  choose S v hM hS h using fun n : ℕ => h n
  by_contra hfin
  have ht : Tendsto
      (fun n => ∫⁻ x, (S n).indicator (fun _ => v n) x ∂μ)
      atTop (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence f
      (fun n => measurable_const.indicator (hM n)) _ hfin
    · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' <|
        (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (score x))).mono
          fun n hn => (indicator_of_notMem (fun hx => hn.not_gt (h n x hx).1) _).symm
    · exact fun n => Eventually.of_forall <|
        indicator_le (fun x hx => (h n x hx).2)
  simp only [lintegral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  rw [lintegral_indicator_const (hM n)] at hn
  exact hn.not_ge (hS n)

lemma dt_divergence (f : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, c ≤ f t) :
    (∫⁻ t in Ioi 0, f t / ENNReal.ofReal t) = ⊤ := by
  apply patches _ _ id (c := c / 2) (ENNReal.div_pos hc.ne' (by simp))
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  intro n
  obtain ⟨a, ha⟩ := exists_gt (max (max b n) 0)
  rw [max_lt_iff, max_lt_iff] at ha
  refine ⟨Ioc a (2*a), c / 2 / ENNReal.ofReal a, measurableSet_Ioc, ?_, ?_⟩
  · rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left
      (show Ioc a (2*a) ⊆ Ioi 0 from fun _ hx => ha.2.trans hx.1), Real.volume_Ioc, show 2*a-a = a by ring,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr ha.2).ne' ENNReal.ofReal_ne_top]
  · intro t ht
    refine ⟨ha.1.2.trans ht.1, ?_⟩
    refine le_trans (?_ : _ ≤ c / ENNReal.ofReal (2*a))
      (ENNReal.div_le_div (hb _ (ha.1.1.trans ht.1).le) (ENNReal.ofReal_le_ofReal ht.2))
    simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      div_eq_mul_inv]
    rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc]

lemma divergence_of_lower {μ : Measure (V 4)} {k : V 4 → ℝ} {c : ℝ≥0∞} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, ∃ S : Set (V 4), MeasurableSet S ∧
      c ≤ ENNReal.ofReal t * μ S ∧ S ⊆ {u | t < k u}) : Divergence μ k := by
  have lo : ∀ᶠ t in atTop, c ≤ ENNReal.ofReal t * μ {u | t < k u} := by
    filter_upwards [h] with t ⟨_, _, hm, hs⟩
    exact hm.trans (mul_le_mul_right (measure_mono hs) _)
  refine ⟨⟨c, hc, lo⟩, patches _ _ k hc (fun n => ?_), fun q hq => ?_⟩
  · obtain ⟨t, ⟨S, hm, hlo, hh⟩, ht⟩ := (h.and (eventually_ge_atTop n)).exists
    exact ⟨S, _, hm, hlo, fun _ hx => ⟨lt_of_le_of_lt ht (hh hx),
      ENNReal.ofReal_le_ofReal (le_of_lt (hh hx))⟩⟩
  · refine dt_divergence _ (c := c ^ (q / 2)) ?_ ?_
    · positivity
    exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually lo).mono fun _ h =>
      ENNReal.rpow_le_rpow h (by positivity)

variable {N X : Mfd 4}

/-- Peak boxes for one diamond *to the canonical horizon*. -/
@[expose] public def Flares (g : Lor N) (M P : Set N)
    (e : OpenPartialHomeomorph N (V 4)) (S : Set N) (x y : N) : Prop :=
  ∀ f : ℂ → ℝ, Test f →
  ∃ c > (0 : ℝ≥0∞), ∀ᶠ t in atTop,
    ∃ J : Set (V 4), MeasurableSet J ∧ J ⊆ e.target ∧
      c ≤ ENNReal.ofReal t *
        ∫⁻ u in J, ENNReal.ofReal (√|((g.inChart e).mat u).det|) ∧
      ∀ u ∈ J,
        let p := e.symm u
        p ∈ S ∧ g.Chron M x p ∧ g.Chron P p y ∧ t < f (g.curvaturePair e p)

/-! ## From canonical horizon diamonds to exit diamonds -/

variable {g : Lor N} {M P : Set N} {G : Lor X} {i : N → X}
  {z : X} {e : OpenPartialHomeomorph N (V 4)} {S : Set N}

public lemma Extension.chron [PathCalc] (he : Extension g M G i)
    {x y} (hc : g.Chron M x y) : G.Chron univ (i x) (i y) :=
  hc.map (mapsTo_univ ..) (fun _ hx => he.iso.cdAt hx) fun _ hx _ => (he.iso.time_iff hx).mpr

/-- A first exit point gives y on the canonical horizon. Anything signaling
to y signals all the way to z in the extension. -/
lemma Recognized.exit [PathTheory]
    (recogn : Recognized g M P) (he : Extension g M G i)
    (hg : g.Regular 2 P) (past : g.PastSet P M)
    (hz : z ∈ G.chronFuture univ (i '' M) \ i '' M) :
    ∃ y ∈ P ∩ frontier M, ∀ p, g.Chron P p y → G.Chron univ (i p) z := by
  obtain ⟨⟨S, F, J, hf⟩, -⟩ := recogn he
  obtain ⟨⟨_, h0, path, ht, -, rfl, rfl⟩, h1⟩ := hz
  obtain ⟨a, ha, hy, hm⟩ := firstExit ht.continuousOn zero_le_one he.iso.isOpen_image h0 h1
  rw [he.iso.isOpen_image.frontier_eq] at hy
  set y := F (path a)
  obtain ⟨hyP, hycl⟩ := hf.subset (hf.mapsTo hy.1)
  have hyn : y ∉ M := by
    intro h
    exact hy.2 ⟨y, h, hf.inv.1.injOn (subset_closure (mem_image_of_mem i h)) hy.1 (hf.id h)⟩
  rw [he.iso.isOpen.frontier_eq]
  refine ⟨y, ⟨hyP, hycl, hyn⟩, fun p hp => ?_⟩
  have ev : ∀ᶠ t in 𝓝[<] a, t ∈ Ico 0 a := Ico_mem_nhdsLT ha.1
  have sub : Ico 0 a ⊆ Icc 0 1 := fun _ h => ⟨h.1, h.2.le.trans ha.2⟩
  have hlim : Tendsto (F ∘ path) (𝓝[<] a) (𝓝 y) :=
    (hf.continuous _ hy.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(ht.continuousOn _ ⟨ha.1.le, ha.2⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset ev sub)),
        ev.mono fun _ h => subset_closure (hm h)⟩)
  obtain ⟨t, ht', hc⟩ := (ev.and (hlim.eventually
    (hp.eventually_right hg.toGoodOn hg.isOpen))).exists
  obtain ⟨q, hq, eq⟩ := hm ht'
  change g.Chron P p (F (path t)) at hc
  rw [← eq, hf.id hq] at hc
  apply (he.chron (past.chron hg.toGoodOn hc hq)).trans
  rw [eq]
  exact (ht.mono (Icc_subset_Icc ht'.1 le_rfl)).chron (ht'.2.trans_le ha.2) (mapsTo_univ ..)

public lemma test_re : Test Complex.re where
  continuous := Complex.continuous_re
  smul := by intros; simp
  pos := ⟨1, by simp⟩

public lemma test_neg_re : Test (fun z => -z.re) where
  continuous := Complex.continuous_re.neg
  smul := by intros; simp
  pos := ⟨-1, by simp⟩

public lemma test_abs_re : Test (fun z => |z.re|) where
  continuous := Complex.continuous_re.abs
  smul := by intro r z hr; simp [abs_mul, abs_of_pos hr]
  pos := ⟨1, by simp⟩

lemma Recognized.diamond_not_isCompact [KAPI]
    (recogn : Recognized g M P) (he : Extension g M G i)
    (hg : g.Regular 2 P) (A : Set N) (hA : A ⊆ M)
    (h : ∀ C, ∃ p ∈ A, C < g.kretsch p) :
    ¬ IsCompact (closure (i '' A)) := by
  intro hc
  obtain ⟨⟨S, F, J, hf⟩, -⟩ := recogn he
  have sub := closure_mono (image_mono (f := i) hA)
  have cont : ContinuousOn (g.kretsch ∘ F) (closure (i '' A)) :=
    fun _ hx => (hg.kretsch_continuousAt
      (hf.subset (hf.mapsTo (sub hx))).1).comp_continuousWithinAt
        ((hf.continuous _ (sub hx)).mono sub)
  obtain ⟨C, hb⟩ := hc.exists_bound_of_continuousOn cont
  obtain ⟨p, hp, hlt⟩ := h C
  have le := hb _ (subset_closure (mem_image_of_mem _ hp))
  rw [Function.comp_apply, hf.id (hA hp)] at le
  exact hlt.not_ge ((le_abs_self _).trans le)

public lemma Flares.divergence [PathCalc] {x y : N}
    (he : Extension g M G i) (h : Flares g M P e S x y)
    (signal : ∀ p, g.Chron P p y → G.Chron univ (i p) z) :
    ∀ f, Test f →
      Divergence (volumeIn g e (S ∩ diamond G i M x z)) (f ∘ g.curvaturePair e ∘ e.symm) := by
  intro f hf
  obtain ⟨c, hc, h⟩ := h _ hf
  apply divergence_of_lower hc
  filter_upwards [h] with C ⟨J, hm, heJ, hlo, hJ⟩
  have subJ : J ⊆ e '' (S ∩ diamond G i M x z) := by
    intro u hu
    obtain ⟨hs, hp, hpy, -⟩ := hJ u hu
    exact ⟨_, ⟨hs, hp.right_mem, he.chron hp, signal _ hpy⟩, e.right_inv (heJ hu)⟩
  refine ⟨J, hm, ?_, fun _ hu => (hJ _ hu).2.2.2⟩
  rwa [volumeIn, Measure.restrict_apply hm, inter_eq_self_of_subset_left subJ,
    withDensity_apply _ hm]

public theorem Recognized.diamonds [PathTheory] [KAPI]
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
    (recogn : Recognized g M P)
    (hg : g.Regular 2 P) (sub : M ⊆ P) (past : g.PastSet P M)
    (hchart : IsChart N 3 e)
    (hc : IsConnected S) (hcl : IsClosed S) (hS : S ⊆ e.source ∩ M)
    (flares : ∀ y ∈ P ∩ frontier M, ∀ b, ∀ t ∈ Ioo (a b) 0, ∀ x,
      g.Causal M x (γ b t).base → Flares g M P e S x y) :
    Diamonds g M a γ := by
  refine ⟨e, hchart, S, hc, hcl, hS, ?_⟩
  intro X G i he z hz b t ht x hx
  obtain ⟨y, hy, signal⟩ := recogn.exit he hg past hz
  have big (C) : ∃ p ∈ diamond G i M x z, C < g.kretsch p := by
    obtain ⟨c, hc, h⟩ := flares y hy b t ht x hx _ test_re
    obtain ⟨_, ⟨J, -, -, hm, hJ⟩, ht⟩ := (h.and (eventually_ge_atTop C)).exists
    obtain ⟨u, hu⟩ : J.Nonempty := by
      by_contra! h
      simp [h] at hm
      exact hc.ne' hm
    obtain ⟨hs, hp, hpy, hk⟩ := hJ u hu
    refine ⟨_, ⟨hp.right_mem, he.chron hp, signal _ hpy⟩, ?_⟩
    rw [hg.kretsch_chart (sub hp.right_mem) hchart (hS hs).1]
    exact ht.trans_lt hk
  obtain ⟨_, ⟨-, hxp, hpz⟩, -⟩ := big 0
  exact ⟨hxp.trans hpz,
    recogn.diamond_not_isCompact he hg _ (fun _ hp => hp.1) big,
    (flares y hy b t ht x hx).divergence he signal⟩

/-! ## Exhaustion and peaks (Gb6, Gb5) -/

lemma Recognized.access [PathTheory] (recogn : Recognized g M P)
    (he : Extension g M G i) :
    closure (i '' M) ⊆ G.chronFuture univ (i '' M) := by
  intro x hx
  obtain ⟨y, hy⟩ := (he.continuous.frequent_chron (x := x) univ_mem).2.exists
  exact ⟨y, (recogn he).2 ⟨x, hx, hy⟩, hy⟩

lemma Diamonds.obstruction [PathTheory] {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
    (d : Diamonds g M a γ) {b t} (ht : t ∈ Ioo (a b) 0)
    (hx : (γ b t).base ∈ M)
    (recogn : Recognized g M P)
    (he : Extension g M G i) (gh : G.GH univ) :
    IsClosed (i '' M) := by
  obtain ⟨_, -, _, -, -, -, h⟩ := d
  apply isClosed_of_closure_subset
  intro z hz
  by_contra hz'
  apply (h he z ⟨recogn.access he hz, hz'⟩ b t ht _ (Causal.refl hx)).2.1
  have c := gh.diamond (isCompact_singleton (x := i (γ b t).base)) (subset_univ _)
    (isCompact_singleton (x := z)) (subset_univ _)
  apply c.of_isClosed_subset isClosed_closure
  apply closure_minimal _ c.isClosed
  rintro _ ⟨_, ⟨-, h, h'⟩, rfl⟩
  exact ⟨⟨_, rfl, h.causal he.continuous⟩, _, rfl, h'.causal he.continuous⟩

public lemma exhaustion [PathTheory] [GeoAPI] [ObserverAPI]
    {w : Workspace} {B : Set w.N} {a : Bool → ℝ} {γ : Bool → ℝ → Tangent w.N}
    (hw : w.Good) (hb : w.Pre B) (mg : w.g.MG (B ∩ w.P) w.σ)
    (recogn : Recognized w.g (B ∩ w.P) w.P)
    (d : Diamonds w.g (B ∩ w.P) a γ)
    (emit : ∀ i, w.g.IsEmitter (B ∩ w.P) true i (a i) (γ i)) :
    Exhaustion w.g (B ∩ w.P) w.σ w.P := by
  intro X G i he
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr (emit true).neg
  refine ⟨recogn.access he, d.obstruction ht ((emit true).mem t ht) recogn he,
    fun l x ht => ?_⟩
  obtain ⟨_, F, _, hf⟩ := (recogn he).1
  let p := w.g.launch w.σ l
  let M := B ∩ w.P
  have hp : p.base ∈ M := hb.range_M hw (mem_range_self l.1)
  have hg : w.g.Regular 2 M := hw.regular.mono mg.isOpen inter_subset_right
  have hσ : w.g.InitialSlice w.σ := ⟨(cdOn_univ.mp mg.cd).of_le (by decide), mg.spacelike⟩
  have hv := (hg.good _ hp).ne_zero (hσ.launch_unit hg (hb.range_M hw) l).1
  have ne : (w.g.life M p).Nonempty := ⟨0, hg.lives_zero hp⟩
  have := upperEnd_neBot ne
  have hu := upperEnd_mem (w.g.life M p)
  have ev := hu.mono fun _ h => subset_closure (mem_image_of_mem i (Lives.pos_mem h))
  have hx := isClosed_closure.mem_of_tendsto ht ev
  exact cross hw hg l (hf.subset (hf.mapsTo hx)).1 hp hv
    (((hf.continuous _ hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, ev⟩)).congr'
      (hu.mono fun _ h => hf.id (Lives.pos_mem h)))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
