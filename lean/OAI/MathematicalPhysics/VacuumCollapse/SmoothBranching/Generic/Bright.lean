module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Stadium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Optics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.SenseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserRayLabel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal

/-!
# Lighting the gallery

Reserve enough room in the page box to include label positions
of the closed gallery. Keep it throughout a smaller atelier by
continuity of labels (zoom theorem).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set Stab Cal Ultra SmoothBranching.Frame Ultra.Frame Bichar Filter Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

sb_fix_matrix

variable {θ : Turf}

namespace Light
open scoped Ultra.UPar

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E → F} {m n : ℕ}

theorem cd (hf : (Gauge.ofNorm.cube m univ).mem f) (hn : n < m) : ContDiff ℝ n f :=
  hf.elim fun _ h => contDiffOn_univ.mp (Ground.cube_contDiffOn (Gauge.cube_of_le h hn)
    isOpen_univ)

theorem tends {g : Hy (E → F)}
    (h : g - f ≺₀g[Gauge.ofNorm.cube m univ] 1)
    (hn : n < m) (hf : ContDiff ℝ n f) (x : E) :
    TendsCAt n uf @g f x := by
  obtain ⟨b, hb, ht⟩ := h
  refine .of_tendsto_jnorm_sub hf.contDiffAt ?_ ?_
  · filter_upwards [tendsto_fst.eventually hb] with y hy
    exact sub_add_cancel (@g y.1) f ▸ ((cd ⟨_, hy⟩ hn).add hf).contDiffAt
  · have h₀ : Near (𝓝 0) b := near_zero_iff.mpr (little_one_iff.mp (Budget.little_base.mp ht))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h₀.tendsto.comp tendsto_fst)
      (.of_forall fun _ => jnorm_nonneg ..) ?_
    filter_upwards [tendsto_fst.eventually hb] with y hy
    exact Ground.cube_jnorm (Gauge.cube_of_le hy hn) isOpen_univ (mem_univ _)

end

section
open SmoothBranching.Extensions

theorem depth (h : θ.Valid) :
    1 + θ.a + 4 < θ.sound ∧ 1 + θ.a + 4 < θ.S - 100 ∧ 1 + 1 < θ.pitch := by
  unfold Turf.pitch Turf.sound Turf.cash
  refine ⟨?_, ?_, ?_⟩ <;> upar at h.tower

variable [Cusp.Engine] {τ : Take θ} {σ : Hy (Take θ)}

theorem smooth (h : τ.On) : ContDiff ℝ (1 + θ.a + 4 : ℕ) τ.u.uncurry :=
  cd h.sound (depth h.valid).1

theorem ready (h : τ.On) : Ready τ.P τ.I τ.rates τ.frame :=
  ⟨h.aligned, fun _ _ => EAlg.Reduced.decode_cd ((smooth h).contDiffAt.of_le
    (Nat.cast_le.mpr (by omega)))⟩

theorem plot (h : τ.On) (hc : τ.Near σ) {z} (hz : Regular τ.I z) :
    PlotAt (1 + θ.a + 4 : ℕ) uf (fun i (_ : ℝ) => (@σ i).I) (fun _ => τ.I) (0, z) := by
  refine plotAt_of_symm ?_ (by norm_cast; omega) hz.sliced
    (.of_forall fun _ => EAlg.Reduced.decode_sym _)
    (.of_forall fun _ => EAlg.Reduced.decode_sym _)
  have ht : TendsCAt (1 + θ.a + 4 : ℕ) uf (fun i => (@σ i).u.uncurry) τ.u.uncurry z :=
    tends (g := σ.u.uncurry) (by
      exact hc.image.map (.of_forall fun _ g => g.1)) (depth h.valid).2.1 (smooth h) z
  exact contDiffAt_snd.tendsCAt.andThen (ht.andThen (EAlg.Reduced.decode_cd contDiffAt_id).tendsCAt)

theorem zoom (h : τ.On) (hc : τ.Near σ) (hs : Ev σ.On) :
    ZoomPlot 1 uf
      (fun i _ => (@σ i).P) (fun i _ => (@σ i).I)
      (fun i _ => (@σ i).rates) (fun i _ => (@σ i).frame)
      (fun _ => τ.P) (fun _ => τ.I) (fun _ => τ.rates) (fun _ => τ.frame)
      (0 : ℝ) where
  ready := .of_forall fun _ => ready h
  eventually_ready := (tendsto_fst.eventually hs).mono fun _ => ready
  plot t := plot h hc (h.aligned.good t).reg
  tends_P := tendsCAt_const (tendsto_const_nhds.congr' (hc.period.mono fun h => h.symm))
  tends_r := tendsCAt_const (Near.tendsto (near_nhds_iff.mpr (by
    simpa only [dist_eq_norm] using little_one_iff.mp hc.rates)))
  tends_s t := by
    have hn := (depth h.valid).2.2
    have ht := tends (g := σ.slots) (f := τ.slots)
      (by exact hc.image.map (.of_forall fun _ g => g.2.1)) hn (cd h.pitch hn) t
    exact contDiffAt_snd.tendsCAt.andThen (ht.andThen contDiffAt_fst.tendsCAt)

variable [ZoomAPI] {R : ℝ}

lemma shift (h : τ.On) {z q q'} (ha : Spot τ R z q) (he : dir q' = dir q) :
    Spot τ R z q' := by
  have hh := ha.has.spec
  have hq : q ≠ 0 := (hh.lives _ le_rfl).start.2
  have hq' : q' ≠ 0 := dir_eq_zero.not.mp (he.symm ▸ dir_eq_zero.not.mpr hq)
  let b := rad q' * (rad q)⁻¹
  have e : rescale b (sp z, q) = (sp z, q') :=
    Prod.ext rfl (by change (rad q' * _) • q = _; rw [mul_smul, ← dir, ← he, rad_smul_dir])
  have hc := (hh.facts (ready h)).rescaled (b := b)
    (mul_pos (rad_pos_iff.mpr hq') (inv_pos.mpr (rad_pos_iff.mpr hq)))
  rw [e] at hc
  refine ⟨hc.hasLabel, ?_, ?_⟩ <;> rw [hc.label_eq]
  · exact ha.angle
  · exact ha.box

lemma persists (h : τ.On) (hc : τ.Near σ) (hs : Ev σ.On)
    {z q} (ha : Spot τ R z q)
    {x : Hy (V 4)} {p : Hy (V 3)} (hn : Near (𝓝 (z, q)) (x, p)) :
    Ev (Spot σ R x p) := by
  have hh := ha.has.spec
  have hL := ((zoom h hc hs).facts le_rfl).labeled hh fun t ht =>
    (plot h hc (hh.lives _ ht).finish.1).of_le (Nat.cast_le.mpr (by omega))
  rw [nhds_prod_eq] at hn
  have hx := hn.tendsto.fst
  have hp := hn.tendsto.snd
  have ht : Near (uf ×ˢ 𝓝 ((0 : ℝ), z 0, sp z, q)) (‹UIdx›, 0, x 0, sp x, p) :=
    tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds
      ((((continuous_apply 0).tendsto z).comp hx).prodMk_nhds
        (((continuous_sp.tendsto _).comp hx).prodMk_nhds hp)))
  have hp := (continuous_fst.tendsto _).comp (hL.tends_label.tendsto.comp ht.tendsto)
  filter_upwards [ht.tendsto.eventually hL.eventually_hasLabel,
    ((continuous_sp.tendsto _).comp hp).eventually (isOpen_ne.mem_nhds ha.angle),
    hp.eventually (isOpen_interior.mem_nhds ha.box)]
  exact fun _ h a b => ⟨h, a, b⟩

lemma persists_bright (h : τ.On) (hc : τ.Near σ) (hs : Ev σ.On)
    {G : Gallery} (ha : Bright τ R G) (hK : IsCompact (closure G)) :
    Ev (Bright σ R G) := by
  refine ev_forall.mpr fun x => ev_forall.mpr fun p => ev_forall.mpr fun r =>
    ev_imp.mpr fun hxp => ev_imp.mpr fun he => ?_
  obtain ⟨⟨z, q⟩, hk, hn⟩ := hK.ultrafilter_le_nhds
    (ultra.map (fun i => (@x i, @p i))) (le_principal_iff.mpr hxp)
  filter_upwards [hs, persists h hc hs (ha _ _ _ hk rfl) (x := x) (p := p) hn,
    he] with _ hs hh he
  exact shift hs hh he

end

theorem bigger {K : Set (V 3)} (hc : IsCompact K) (ha : ∀ x ∈ K, sp x ≠ 0) :
    ∃ R > 0, K ⊆ interior (Page.box R) := by
  let f (x : V 3) := max |x 0| (max ‖sp x‖ ‖sp x‖⁻¹)
  obtain ⟨C, hC⟩ := hc.bddAbove_image (f := f)
    ((continuous_apply _).abs.continuousOn.sup (continuous_sp.norm.continuousOn.sup
      (continuous_sp.norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr (ha x hx)))))
  obtain ⟨R, hR, hc⟩ := exists_gt (max 0 C) |>.imp (fun _ h => max_lt_iff.mp h)
  refine ⟨R, hR, fun x hx => ?_⟩
  have h : f x < R := lt_of_le_of_lt (hC ⟨_, hx, rfl⟩) hc
  simp only [f, max_lt_iff] at h
  refine mem_interior_iff_mem_nhds.mpr (inter_mem ?_ ?_)
  · exact (continuous_sp.norm.tendsto _).eventually (Icc_mem_nhds
      ((inv_lt_comm₀ hR (norm_pos_iff.mpr (ha x hx))).mpr h.2.2) h.2.1)
  · exact ((continuous_apply _).abs.tendsto _).eventually (ge_mem_nhds h.1)

variable [SiteCore] [SiteData] [Laser.Ray.LabelAPI]
    {e : Env} {s : Console e.θ} {G : Gallery}

def posn (τ : Take θ) (x : V 4 × V 3) : V 3 :=
  (label τ.I τ.rates τ.frame (x.1 0) (sp x.1, x.2)).1

omit [SiteCore] [SiteData] [Laser.Ray.LabelAPI] in
lemma high {θ : Turf} (h : θ.Valid) : θ.a + 20 ≤ θ.display := by
  unfold Turf.display Turf.xt
  upar at h.tower

lemma eligiblePos (h : Story e true s.toShow) (hg : Grand e true s.site G)
    {x} (hx : x ∈ closure G) :
    HasLabel s.I s.rates s.frame (x.1 0) (sp x.1, x.2) ∧
      sp (posn s.toTake x) ≠ 0 := by
  have head := h.posture.header
  have ha : Aligned s.site.P s.site.i s.rates s.frame := h.period ▸ h.aligned
  have hd : ContDiff ℝ (e.θ.a + 20 : ℕ) s.site.i :=
    (Cyl.contDiff_back (WithTop.coe_le_coe.mpr le_top)
      (fun _ hx => (h.display.contDiffAt hx).contDiffWithinAt) .i).of_le
        (Nat.cast_le.mpr (high head.farm.turf))
  have ha' := head.angle_ne ha h.seam (fun _ => hd.contDiffAt) (hg.beam hx)
  have hl := head.label_copy ha h.seam (fun _ => hd.contDiffAt) (hg.beam hx) s.I
    (fun z hz => (h.mantle.i z (hz.le.trans (by norm_num))).symm)
  refine ⟨hl.hasLabel, ?_⟩
  unfold posn
  rw [hl.label_eq]
  exact ha'

variable [ZoomAPI] [Cusp.Engine]

theorem bright (h : Story e true s.toShow) (hg : Grand e true s.site G) (hon : s.On) :
    ∃ R > 0, Bright s.toTake R G := by
  have hc : ContinuousOn (posn s.toTake) (closure G) := by
    intro x hx
    have hl := (eligiblePos h hg hx).1.spec
    have cd := (hl.facts (ready hon)).cd_label.continuousAt
    have hj : Continuous (fun x : V 4 × V 3 => (x.1 0, sp x.1, x.2)) :=
      ((continuous_apply _).comp continuous_fst).prodMk
        ((continuous_sp.comp continuous_fst).prodMk continuous_snd)
    exact ((cd.comp (f := fun x : V 4 × V 3 => (x.1 0, sp x.1, x.2))
      (hj.continuousAt (x := x))).fst).continuousWithinAt
  obtain ⟨R, hr, hR⟩ := bigger (hg.compact.image_of_continuousOn hc)
    (forall_mem_image.mpr fun x hx => (eligiblePos h hg hx).2)
  refine ⟨R, hr, fun z q q' hx he => shift hon ?_ he⟩
  obtain ⟨hl, ha⟩ := eligiblePos h hg hx
  exact ⟨hl, ha, hR ⟨_, hx, rfl⟩⟩

variable [Costumer] [Tracks] [Gear.Climate] [Stage] [DressAPI] [PrimedAPI] [StoryAPI]

theorem reserve_chart (h : Primed e s) :
    ∃ n B a R U W G, Eligible ⟨e, n, B, s, a, R, U, W, G⟩ := by
  obtain ⟨G, hg⟩ := h.grand
  have hon : s.On := by
    obtain ⟨_, _, _, _, _, ha, _⟩ := DressAPI.dress h hg 1 one_pos
    have hi := ha.chart.air ha.chart.zero
    rw [ha.chart.play_zero] at hi
    exact hi.on
  obtain ⟨R, hr, hb⟩ := bright h.rendered.bare.story hg hon
  obtain ⟨n, B, a, U, V, ha, hp⟩ := DressAPI.dress h hg R hr
  have hm := ha.chart.open_u.mem_nhds ha.chart.zero
  have he : ∀ᶠ x in 𝓝 0, Bright (a.play x).toTake R G := by
    refine eventually_iff_near.mpr fun x hx => persists_bright hon
      (ha.chart.close_zero hx).near ?_ hb hg.compact
    exact (hx.tendsto.eventually hm).mono fun _ hx => (ha.chart.air hx).on
  obtain ⟨W, hw, ho, hz⟩ := mem_nhds_iff.mp (inter_mem hm he)
  have hu : W ⊆ U := fun _ hx => (hw hx).1
  exact ⟨n, B, a, R, W, V ∩ a.release ⁻¹' W, G, hr,
    ha.restrict hu ho hz, fun h => hp _ (hu h), fun h => (hw h).2⟩

end Light

attribute [local instance] stadium spotlight
open scoped Weyl

section

variable [Costumer] [Cusp.Engine] [Tracks] [Gear.Climate] [OpticsAPI] [SensorAPI]

theorem selected (u : Arena) (h : Eligible u) :
    ∃ t, Primed u.env t ∧ Featured u.env t ∧ t.Preserves u.s := by
  have ho : ∀ᶠ p in residual Page, u.Has p → Reserve u.env.plan →
      GeneralPosition (u.star p).toConsole := by
    by_cases hr : Reserve u.env.plan
    · exact (OpticsAPI.optical u h hr).mono fun _ ha hp _ => ha hp
    · exact .of_forall fun _ _ hx => False.elim (hr hx)
  have he : ∀ᶠ p in residual Page, u.Has p → Featured u.env (u.star p).toConsole := by
    filter_upwards [ho, SensorAPI.residual u h] with p ho hs hp
    exact ⟨ho hp, hs hp⟩
  have hp : IsOpen {p | u.Has p} :=
    h.dress.chart.open_u.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨p, hp, he⟩ := (dense_of_mem_residual he).inter_open_nonempty _ hp ⟨0, h.dress.chart.zero⟩
  exact ⟨(u.star p).toConsole, h.dress.primed hp, he hp, h.dress.chart.preserves hp⟩

public theorem playSpotlight [SiteCore] [SiteData] [Laser.Ray.LabelAPI] [ZoomAPI] [Stage]
    [DressAPI] [PrimedAPI] [StoryAPI] : SpotlightAPI where
  select _ _ h := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := Light.reserve_chart h
    exact selected _ h

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.playSpotlight

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
