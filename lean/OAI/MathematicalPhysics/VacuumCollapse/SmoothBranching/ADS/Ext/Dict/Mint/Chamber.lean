module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintCovariance

/-!
# Chambers for a pressure request

Boosted chart at each ray. Duties:
* The hop: work on the very leaf of an emission, with no tile shifts
  across the boost window. Real commands have the large widths required
  in these coordinates.
* The static geometry: the estimates for stage iteration and
  the boost rules on-demand in these windows. In particular,
  the stage accurately reflects charged defect and divergence.
* Banking and noting a neutral column. Thus a clean reduction
  (`Live.serves`) of pressure matching to column requests.

All assertions about the overlap with the accuracy apron are made
at sufficiently high canvas. Widths and the static geometry are
available more widely, throughout the working area.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Function

-- Internal implementation; group contract assumptions.

set_option linter.unusedSectionVars false

variable [Zoom]

theorem axis (t : K) : Actor.axis t = PoseChart.axis t := by
  ext i
  fin_cases i <;> simp [Actor.axis,PoseChart.axis]

variable [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
variable {y : Year} {ι : Type}

namespace Shop
open scoped Pen
variable (s : Shop y ι) {j : ℕ}

/-! ## Hop calculations -/

theorem hop_axis (r t) : s.hop r (Actor.axis t) = (r,t) := by
  rw [hop,axis,PoseChart.Z_axis,PoseChart.a_axis,PoseChart.axis_end]
  rfl

theorem hop_clock (r z) : s.clock (s.hop r z).1 = s.clock r := by
  let l := (s.hop r z).1.l
  change _ * ((r.z + ((s.wing r.i).theta l - (s.wing r.i).theta r.l))
    - (s.wing r.i).theta l) = Wing.sign (s.e r.i) * _
  rw [add_sub_assoc, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg]
  rfl

theorem cost_hop (F r z) :
    s.cost F (s.hop r z) =
      ((s.chart r).boostFrame z).charge (F r.i (s.clock r) ((s.chart r).hit z)) := by
  rw [← s.hop_clock r z]; rfl

theorem metric_hop (F r z) :
    uncurry (s.metric F) (s.hop r z) =
      ((s.chart r).boostFrame z).metric (F r.i (s.clock r) ((s.chart r).hit z)) := by
  rw [← s.hop_clock r z]; rfl

theorem center (x) : Actor.axis x.2 ∈ s.stage.rect x := mem_box_self

variable {x : Site ι} {z : K4}

theorem neighborhood (hz : z ∈ s.stage.rect x) : s.stage.rect x ∈ nhdsZ z :=
  mem_nhdsZ.mpr ((WideZ.box _ _).near hz)

theorem rect_last (hz : z ∈ s.stage.rect x) : z 3 ∈ disc (s.key.w 20) x.2 :=
  mem_box.mp hz 3

private theorem ax (i : Fin 3) (t : K) : Actor.axis t i.castSucc = 0 := by
  fin_cases i <;> rfl

theorem panel (hz : z ∈ s.stage.rect x) :
    PoseChart.trans z ∈ PoseChart.panel (s.key.w 400000) := by
  change High _ _
  refine high_pi_iff.mpr fun i => ?_
  have hi := mem_box.mp hz i.castSucc
  rw [Actor.Stage.width, ite_eq_right (show i.castSucc ≠ 3 from i.castSucc_ne_last), ax, sub_zero] at hi
  exact hi.mono (by dsimp only [stage]; penfee [])

theorem box_of (ht : High (-(1000*s.key.w 200000)) (PoseChart.trans z))
    (h3 : z 3 ∈ disc (s.key.w 20) x.2) : z ∈ s.stage.rect x := by
  apply mem_box.mpr
  refine Fin.lastCases h3 ?_
  intro i
  rw [Actor.Stage.width, ite_eq_right (show i.castSucc ≠ 3 from i.castSucc_ne_last), ax, sub_zero]
  exact high_pi_iff.mp ht i

theorem rect_axis {t} (ht : t ∈ disc (s.key.w 20) x.2) :
    Actor.axis t ∈ s.stage.rect x :=
  s.box_of (by rw [axis,PoseChart.trans_axis]; simp) ht

/-! ## Regularity through chamber -/

namespace Live

variable {s} (h : s.Live)
include h

variable [Stave.Theory] [ArcTheory] [PoseChart.Theory]

theorem b_le (i) : (s.gear i).b ≤ s.key.w 2 := h.licensed.b_le _

theorem fee (i) : PoseChart.fee (s.gear i) ≤ s.key.w 20 := by
  unfold PoseChart.fee; penfee [h.b_le i]

theorem boost (r) : ExactPrice (s.key.w 400000) (s.chart r).β :=
  (h.lic.built _).fine.dials.α.toExactPrice

theorem lit (hx : x ∈ s.stage.D) : (s.chart x.1).Lit x.2 :=
  h.licensed.lit hx

theorem strip : s.stage.rect x ⊆ PoseChart.strip (s.gear x.1.i) (s.key.w 400000) x.2 :=
  fun _ hz => ⟨s.panel hz, High.mono (s.rect_last hz) (h.fee _)⟩

open Stave

private theorem band (hx : x ∈ s.stage.D) :
    x.1.z ∈ (s.gear x.1.i).band (-9/10) (9/10) := by
  have hp := (h.lic.built x.1.i).valid.port_pos
  have hz := h.set.shade.band hx.1
  unfold Gear.band at *
  split at hz <;> rename_i e
  · rw [ite_eq_left e]
    obtain ⟨d,hd,lo,hi⟩ := hz
    exact ⟨_,hd,by linarith,by linarith⟩
  · rw [ite_eq_right e]; trivial

theorem chart_valid (hx : x ∈ s.stage.D) :
    (s.chart x.1).Valid (s.snap x.1.i).nom (s.gear x.1.i) (s.key.w 400000) := by
  have sep := (h.lic.built x.1.i).aligned.pitch
  obtain ⟨_,_,_,_,_,v,g,e⟩ := h.lic.built x.1.i
  rw [e]
  exact PoseChart.Theory.valid g.good.stave v (s.e x.1.i)
    (by rw [← e]; rfl) (h.band hx) ⟨_,h.lit hx⟩ (h.boost _) (by penfee [sep])

theorem cell (hx : x ∈ s.stage.D) :
    s.stage.rect x ⊆ (s.chart x.1).cell (s.key.w 400000) :=
  h.strip.trans ((h.chart_valid hx).strip_sub (h.lit hx))

theorem pave_hol (hx : x ∈ s.stage.D) :
    Hol (fun z => ((s.chart x.1).Z z, (s.chart x.1).a z)) (s.stage.rect x) := by
  have m : Hol PoseChart.trans (s.stage.rect x) :=
    hol_pi_iff.mpr fun i => Hol.id.apply i.castSucc
  have q := h.chart_valid hx
  exact (q.offset_hol.comp m (fun _ => s.panel)).pair
    ((q.L_hol.comp m (fun _ => s.panel)).pair (Hol.id.apply 3))

theorem a_near (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    (s.chart x.1).a z ∈ disc (s.key.w 2) (x.1.l,x.2) := by
  rw [disc_prod]
  exact ⟨((h.chart_valid hx).L_near (s.panel hz)).high (by penfee []),
    High.mono (s.rect_last hz) (by penfee [])⟩

theorem pave (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    ((s.chart x.1).Z z, (s.chart x.1).a z) ∈ disc (s.key.w 2) (x.1.z,x.1.l,x.2) := by
  rw [disc_prod]
  exact ⟨((h.chart_valid hx).offset_near (s.panel hz)).high (by penfee []), h.a_near hx hz⟩

theorem stable : s.stage.Stable s.stage.D :=
  fun x hx _ hz =>
    h.licensed.through (i:=x.1.i) (p:=(x.1.z,x.1.l,x.2)) hx (h.pave hx hz)

theorem wide {A R : Type} [Arcs A] [Reps A R] {f : View ι A}
    (hf : s.Wide (s.key.w 2) f) : s.stage.Wide (uncurry f) :=
  fun x hx => (hf.hol (i:=x.1.i) (p:=(x.1.z,x.1.l,x.2)) hx).comp
    (h.pave_hol hx) fun _ => h.pave hx

theorem narrow {k} (hk : k ≤ s.stage.steps) : s.stage.Narrow k where
  congr _ _ e g := (h.terrain hk).congr g (fun _ _ ht => e ht)
  zero := (h.terrain hk).zero
  add _ _ g f := (h.terrain hk).add g f
  smul c _ g := (h.terrain hk).smul c g
  dot_mem _ g := (h.terrain hk).dot g
  wide _ g := h.wide ((h.terrain hk).wide g)

private theorem rating {f : View ι K} (hf : s.Wide (s.key.w 2) f)
    (g : ∀ ⦃r t⦄, s.V r t → f r t ∈ Set.Icc 0 1)
    (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    uncurry f (s.hop x.1 z) ∈ disc 0 (uncurry f x) := by
  refine (hf.hol (i:=x.1.i) (p:=(x.1.z,x.1.l,x.2)) hx).mapsTo_disc ?_ (h.pave hx hz)
  intro q hq
  have hu : q ∈ s.patch x.1.i := h.licensed.through hx hq
  exact Price.one.of_le (g hu).1 (g hu).2

theorem canvas (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    uncurry s.canvas (s.hop x.1 z) ∈ disc 0 (uncurry s.canvas x) :=
  h.licensed.canvas_small (h.a_near hx hz)

theorem gloss (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    uncurry s.gloss (s.hop x.1 z) ∈ disc 0 (uncurry s.gloss x) :=
  h.rating h.set.decor.gloss_wide (fun _ _ => h.set.decor.gloss) hx hz

theorem waste (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    uncurry s.waste (s.hop x.1 z) ∈ disc 0 (uncurry s.waste x) :=
  h.rating h.set.decor.waste_wide (fun _ _ => h.set.decor.waste) hx hz

theorem canvas_wide : s.stage.Wide (uncurry s.canvas) :=
  fun x hx => ((h.licensed.rich x.1.i).smooth.canvas.hol _).comp
    (h.pave_hol hx).snd fun _ hz => High.mono (h.a_near hx hz) (h.b_le _)

theorem stableU (j) : s.stage.Stable (s.stage.U j) :=
  fun _ hx _ hz =>
    ⟨h.stable _ hx.1 hz,hx.2.near (h.canvas hx.1 hz),hx.3.near (h.gloss hx.1 hz)⟩

theorem stableW (j) : s.stage.Stable (s.stage.W j) :=
  fun _ hx _ hz => ⟨h.stable _ hx.1 hz,hx.2.near (h.waste hx.1 hz)⟩

theorem shrinkU [ElemTheory] : s.stage.Shrink s.stage.U s.stage.cutU where
  sub _ _ _ hx := hx.1
  anti _ _ hij _ _ hx := ⟨hx.1,hx.2.anti hij,hx.3.anti hij⟩
  stable _ _ := h.stableU _
  wide j _ x hx :=
    ((hol_up j _).comp (h.canvas_wide x hx) (fun _ => h.canvas hx)).mul
      ((hol_up j _).comp (h.wide h.set.decor.gloss_wide x hx) (fun _ => h.gloss hx))
  acts j _ _ hk _ hf :=
    (((h.terrain hk).canvas.up j).mul ((h.terrain hk).gloss.up j)) hf
  price j _ x _ :=
    ((price_up j _).mul (price_up j _)).mono (by simp)
  zero _ _ _ hx n := by
    by_contra hn
    exact n ⟨hx,.of_up (left_ne_zero_of_mul hn),.of_up (right_ne_zero_of_mul hn)⟩
  one _ _ _ hx := (congrArg₂ (· * ·) hx.2.one hx.3.one).trans (mul_one _)

theorem shrinkW [ElemTheory] : s.stage.Shrink s.stage.W s.stage.cutW where
  sub _ _ _ hx := hx.1
  anti _ _ hij _ _ hx := ⟨hx.1,hx.2.anti hij⟩
  stable _ _ := h.stableW _
  wide j _ x hx :=
    (hol_down j _).comp (h.wide h.set.decor.waste_wide x hx) (fun _ => h.waste hx)
  acts j _ _ hk _ hf := (h.terrain hk).down j hf
  price j _ _ _ := price_down j _
  zero _ _ _ hx n := of_not_not fun hn => n ⟨hx,.of_down hn⟩
  one _ _ _ hx := hx.2.one

/-! ## Geometry and multipliers -/

open ZoomCalc.KC

theorem γ_acts (i j) : s.stage.Acts (fun x => s.stage.γ x i j) :=
  fun _ hk _ hf => (h.terrain hk).γ i j hf

theorem G_acts (i j) : s.stage.Acts (fun x => s.stage.G x i j) :=
  fun _ hk _ hf => (h.terrain hk).G i j hf

theorem Ginv_acts : s.stage.Acts (fun x => (s.stage.G x 0 0)⁻¹) :=
  fun _ hk _ hf => (h.terrain hk).congr ((h.terrain hk).quad hf)
    fun _ _ _ => congrArg (· * _) (ofK_inv _)

theorem ν_acts : s.stage.Acts s.stage.ν :=
  fun _ hk _ hf => (h.terrain hk).congr ((h.terrain hk).area.pow 2 hf)
    fun _ _ _ => congrArg (· * _) ((ofK_pow ..).symm)

theorem νinv_acts : s.stage.Acts (fun x => (s.stage.ν x)⁻¹) := by
  intro k hk f hf
  refine (h.terrain hk).congr ((h.terrain hk).area_inv.pow 2 hf) ?_
  intro r t _
  change ofK (s.area r t)⁻¹ ^ 2 * f (r,t) = (ofK ((s.area r t)^2))⁻¹ * f (r,t)
  rw [ofK_inv,inv_pow,ofK_pow]

theorem γ_wide : s.stage.Wide s.stage.γ :=
  fun _ hx => (((h.chart_valid hx).screen.hol (h.lit hx)).mono h.strip).cmat

theorem G_wide : s.stage.Wide s.stage.G :=
  fun _ hx => (((h.chart_valid hx).screen_inv.hol (h.lit hx)).mono h.strip).cmat

theorem ν_wide : s.stage.Wide s.stage.ν :=
  fun _ hx => hol_ofK ((((h.chart_valid hx).quarter.hol (h.lit hx)).mono h.strip).pow 2)

theorem Q_wide : s.stage.Wide s.stage.Q := by
  intro x hx
  have := (h.licensed.rich x.1.i).smooth.q.hol x.1.l
  refine (this.comp (h.pave_hol hx).snd.fst ?_).cmat
  intro z hz
  have hh := h.a_near hx hz
  rw [disc_prod] at hh
  exact High.mono hh.1 (h.b_le _)

theorem nominal (i) : Nominal (s.gear i) (s.snap i).nom :=
  (h.licensed.rich i).nominal

theorem venue (i) (w) : s.venue i w = cmat ((s.snap i).nom w) := by
  rw [h.lic.nominal]; rfl

theorem g_pull (r z) :
    s.boosted (s.hop r z) = cmat ((s.chart r).pulled (s.snap r.i).nom z) := by
  change ((s.chart r).boostFrame z).metric (s.venue r.i ((s.chart r).hit z)) = _
  rw [h.venue]
  exact (s.chart r).boostFrame_metric _ z

theorem g_wide : s.stage.Wide s.stage.g :=
  fun _ hx => (((h.chart_valid hx).pulled.hol (h.lit hx)).mono h.strip).cmat.congr
    fun _ _ => (h.g_pull ..).symm

/-! ## Covariance through a boost

Thus stage defects actually are exact boosted defects,
stage regularity is honest metric and volume regularity,
and charged fields satisfying our hypotheses correspond
as germs in the whole chamber.
-/

open Cal EE.Spot Filter

variable [Cal.ZoomTheory] [EE.Theory]

theorem venue_det (i w) : -(s.venue i w).det = ofK (-((s.snap i).nom w).det) := by
  rw [h.venue,ofK_neg,c_det]

theorem venue_vol (i w) :
    Raw.vol (s.venue i) w = ofK (Stave.volume ((s.snap i).nom w)) := by
  rw [Raw.vol,h.venue_det,sqrt_ofK (neg_pos.mpr ((h.nominal i).det_neg w))]
  rfl

theorem venue_sq (i w) :
    Raw.vol (s.venue i) w ^ 2 = -(s.venue i w).det := by
  rw [Raw.vol,h.venue_det]
  exact KC.sq_sqrt (by rw [ofK_re]; exact neg_pos.mpr ((h.nominal i).det_neg w))

theorem venue_metric (i w) : IsMetricAt (s.venue i) w where
  nice := niceM_zoom.mpr ((((h.licensed.rich i).metric_reg.hol w).cmat.congr
    fun v _ => (h.venue i v).symm).at_disc (by simp))
  eventually_isSymm := .of_forall fun v => by
    rw [h.venue]; exact congrArg cmat ((h.nominal i).symm v)
  det_ne := by
    rw [h.venue,← c_det]
    exact (map_ne_zero (algebraMap K KC)).mpr ((h.nominal i).det_neg w).ne

theorem Λ_hop (r z) : s.stage.Λ = ((s.chart r).boostFrame z).cosmo s.Λ := by
  change ofK s.mill.α ^ 2 * _ = ofK (s.snap r.i).mill.α ^ 2 * _
  rw [h.mill]

theorem posed (hx : x ∈ s.stage.D) :
    (s.wing x.1.i).Posed (s.gear x.1.i) (s.snap x.1.i).nom x.1.z (x.1.l,x.2) :=
  h.licensed.posed hx

theorem μ_hop {r} (hv : s.hop r z ∈ s.stage.D) :
    s.stage.μ (s.hop r z) =
      ((s.chart r).boostFrame z).volume (Raw.vol (s.venue r.i) ((s.chart r).hit z)) := by
  rw [h.venue_vol]
  exact ((h.posed hv).boost_volume (h.nominal _) (h.boost r).low.ne_zero).symm

theorem fits (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    Boost.Fits (s.chart x.1).boostFrame (s.chart x.1).hit z :=
  (h.chart_valid hx).fits (h.cell hx hz) (h.boost x.1).low.ne_zero

theorem fit_rect (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    ((s.chart x.1).boostFrame z).Fit (s.key.w 400000) :=
  (h.chart_valid hx).fit (h.boost x.1) (s.key.pos _).le
    ((h.fee _).trans (by penfee [])) (h.cell hx hz)

theorem fit (hx : x ∈ s.stage.D) : (s.frame x.1 x.2).Fit (s.key.w 400000) := by
  have q := h.fit_rect hx (s.center _)
  change (s.frame (s.hop x.1 (Actor.axis x.2)).1 (s.hop x.1 (Actor.axis x.2)).2).Fit _ at q
  rw [s.hop_axis] at q
  exact q

omit h in
theorem pulls (s : Shop y ι) (r z) :
    Boost.Metric (s.chart r).boostFrame (s.chart r).hit z (s.venue r.i)
      (s.stage.g ∘ s.hop r) :=
  .of_forall fun _ => rfl

theorem hop_metric (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    IsMetricAt (s.stage.g ∘ s.hop x.1) z :=
  (h.fits hx hz).isMetricAt (h.venue_metric ..) (pulls ..)

theorem hop_volume (hx : x ∈ s.stage.D) (hz : z ∈ s.stage.rect x) :
    IsVolumeAt (s.stage.g ∘ s.hop x.1) (s.stage.μ ∘ s.hop x.1) z := by
  apply (h.hop_metric hx hz).isVolumeAt_of_sq_neg
  · exact nice_zoom.mpr ((h.ν_wide x hx).at_box hz)
  · refine (eventually_mem_set.mpr (s.neighborhood hz)).mono fun w hw => ?_
    rw [comp_apply,h.μ_hop (h.stable x hx hw)]
    exact Boost.Frame.volume_sq _ (h.venue_sq ..)

theorem density_price (hx : x ∈ s.stage.U 0) (hz : z ∈ s.stage.rect x) :
    Price s.buffer (density s.stage.Λ (s.stage.μ ∘ s.hop x.1) (s.stage.g ∘ s.hop x.1) z) := by
  have hg := h.stableU _ _ hx hz
  have hμ : (s.stage.μ ∘ s.hop x.1) z = _ := h.μ_hop hg.1
  rw [h.Λ_hop x.1 z, (h.fits hx.1 hz).pull_density (h.venue_metric ..) (pulls ..) hμ]
  exact ((h.fit_rect hx.1 hz).charge (h.set.background (HereAt.apron hg))).mono s.buffer_le

theorem defect (hx : x ∈ s.stage.U 0) :
    Price (s.stage.hard - s.stage.p₀ + 16*s.stage.N) (s.stage.density x) :=
  (h.density_price hx (s.center x)).mono h.defect_budget

theorem pull_lin {F : World ι} (hn : s.Nice F) (hx : x ∈ s.stage.D)
    (hz : z ∈ s.stage.rect x) (H : K4 → KM)
    (he : H =ᶠ[nhdsZ z] uncurry (s.metric F) ∘ s.hop x.1) :
    s.cost (s.lin F) (s.hop x.1 z) =
      linDensity s.stage.Λ (s.stage.μ ∘ s.hop x.1) (s.stage.g ∘ s.hop x.1) H z := by
  have hv := h.stable _ hx hz
  have hμ : (s.stage.μ ∘ s.hop x.1) z = _ := h.μ_hop hv
  have hf : IsSymmAt (F x.1.i (s.clock x.1)) ((s.chart x.1).hit z) := by
    rw [← s.hop_clock x.1 z]; exact hn hv
  rw [s.cost_hop, h.Λ_hop x.1 z]
  exact ((h.fits hx hz).pull_lin (h.venue_metric ..) (pulls ..) hμ hf
    (he.mono fun _ e => e.trans (s.metric_hop ..))).symm

theorem pull_div {F : World ι} (hn : s.Nice F) (hx : x ∈ s.stage.D)
    (hz : z ∈ s.stage.rect x) :
    divDen (s.stage.g ∘ s.hop x.1) (s.cost F ∘ s.hop x.1) z =
      ((s.chart x.1).boostFrame z).burden
        (Raw.div (s.venue x.1.i) (F x.1.i (s.clock x.1)) ((s.chart x.1).hit z)) := by
  have hf : IsSymmAt (F x.1.i (s.clock x.1)) ((s.chart x.1).hit z) := by
    rw [← s.hop_clock x.1 z]; exact hn (h.stable _ hx hz)
  exact (h.fits hx hz).pull_div (h.venue_metric ..) (pulls ..) hf.nice
    (.of_forall (s.cost_hop F x.1))

theorem divergence {F : World ι} (hn : s.Nice F) (hx : x ∈ s.stage.D) :
    s.stage.divergence (s.cost F) x = (s.frame x.1 x.2).burden
      (Raw.div (s.venue x.1.i) (F x.1.i (s.clock x.1)) (s.hit x.1 x.2)) := by
  have q := h.pull_div hn hx (s.center x)
  rw [axis, PoseChart.hit_axis, PoseChart.boostFrame_axis, ← axis] at q
  exact q

/-! ## Plane prices -/

omit h in
private theorem screen_form (M : Wing.M4) (hs : M.IsSymm)
    (hr : ∀ i, M 3 i = if i = 0 then -1 else 0) :
    cmat (Matrix.of fun i j =>
      if (i = 0 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 0) then 0 else M i j) =
      SW.Rosen.metric (cmat (M.submatrix Wing.ys Wing.ys)) := by
  have hc (i) : M i 3 = if i = 0 then -1 else 0 := (hs.apply 3 i).trans (hr i)
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    first | rfl | simp [hr,hc,SW.Rosen.metric,SW.Rosen.vec]

theorem model {r} (hv : s.hop r z ∈ s.stage.D) :
    s.stage.m (s.hop r z) = cmat ((s.chart r).model (s.snap r.i).nom z) := by
  refine (screen_form ((s.chart r).metric (s.snap r.i).nom z) ?_
    (h.posed hv).rosen).symm
  simp only [PoseChart.metric,Wing.metric,Matrix.IsSymm,Matrix.transpose_mul,
    Matrix.transpose_transpose]
  rw [(h.nominal _).symm, mul_assoc]

theorem g_err (hx : x ∈ s.stage.D) :
    Price (1000*s.stage.N) (s.stage.g x - s.stage.m x) := by
  have q := ((h.chart_valid hx).near (h.cell hx (s.center x))).cmat
  rw [cmat_sub, ← h.g_pull, ← h.model (h.stable _ hx (s.center x)), s.hop_axis] at q
  exact q.mono (by dsimp only [stage]; penfee [])

theorem Λ_err (r : Ray ι) : Price (1000*s.stage.N) s.stage.Λ := by
  rw [h.Λ_hop r 0]
  exact (((h.boost r).ofK.price.pow 2).mul h.lic.constant).mono
    (by dsimp only [stage]; penfee [])

theorem inverse (hx : x ∈ s.stage.D) : s.stage.γ x * s.stage.G x = 1 := by
  change cmat (s.γ x.1 x.2) * cmat (s.γ x.1 x.2)⁻¹ = 1
  rw [← cmat_mul, Matrix.mul_nonsing_inv (s.γ x.1 x.2) (isUnit_iff_ne_zero.mpr
    (h.posed hx).det_screen_pos.ne'),cmat_one]

theorem ν_sq (hx : x ∈ s.stage.D) : s.stage.ν x ^ 2 = (s.stage.γ x).det := by
  have he : s.area x.1 x.2 ^ 4 = (s.γ x.1 x.2).det := (h.posed hx).area_pow
  change ofK (s.area x.1 x.2 ^ 2) ^ 2 = (cmat (s.γ x.1 x.2)).det
  rw [← c_det, ← ofK_pow, ← pow_mul, ← he]

private theorem eta (i) : (s.gear i).η ≤ s.key.w 2 :=
  (h.lic.built i).valid.η_le.trans (h.b_le i)

theorem G_low (hx : x ∈ s.stage.D) : Low s.stage.w (s.stage.G x 0 0) := by
  have q := (h.posed hx).quad_low (t := Pi.single 0 1) (p := 0) 0 (by simp; exact ExactPrice.one.low)
  simp at q
  exact q.ofK.mono ((h.eta _).trans (s.key.mono (by decide)))

omit h in
private theorem pair (A B : Wing.M2) :
    ofK (Wing.pair A B) = EE.pair (cmat A) (cmat B) := by
  simp [Wing.pair, EE.pair]

theorem Q_low (hx : x ∈ s.stage.D) : Low s.stage.w (EE.pair (s.stage.G x) (s.stage.Q x)) := by
  have q := (h.posed hx).cq_low.ofK
  rw [pair] at q
  exact q.mono ((h.b_le _).trans (s.key.mono (by decide)))

theorem base (hx : x ∈ s.stage.D) : s.stage.BaseAt x where
  hop_axis _ _ := s.hop_axis ..
  γ_symm := congrArg cmat (h.posed hx).screen_symm
  inverse := h.inverse hx
  ν_sq := h.ν_sq hx
  γ_price := (h.posed hx).screen.cmat.mono
    (neg_le_neg ((h.eta _).trans (s.key.mono (by decide))))
  G_price := (h.posed hx).screen_inv.cmat.mono
    (neg_le_neg ((h.eta _).trans (s.key.mono (by decide))))
  ν_price := ((h.posed hx).area.pow 2).ofK.mono
    (by dsimp only [stage]; penfee [h.eta x.1.i])
  ν_low := ((h.posed hx).area_low.pow 2).ofK.mono
    (by dsimp only [stage]; penfee [h.eta x.1.i])
  G_low := h.G_low hx
  Q_price := ((h.licensed.legal _).calibration (h.licensed.lit hx)).q.cmat.mono
    (neg_le_neg ((h.b_le _).trans (s.key.mono (by decide))))
  Q_low := h.Q_low hx
  metric := h.hop_metric hx (s.center x)
  volume := h.hop_volume hx (s.center x)
  g_err := h.g_err hx
  μ_err := by change Price _ (s.volume x - s.volume x); simp
  Λ_err := h.Λ_err x.1

end Live

/-! ## Banking

The broker gives linearity on paints but not on metric notes.
For notes use the **lin** covariance: the boosted payment is determined
by the metric note through the chamber, and therefore through the working area.
This is linear. No inverse-chart detour.

Also bank a neutral column after a canvas-only cut.
-/

def returnBond (M : View ι KM) : Banknote ι :=
  s.cost (s.lin (s.bond M))

def purchase (b : Bool) (f : Paint y ι) : Banknote ι :=
  s.cost (s.buy b f)

theorem cost_zero : s.cost 0 = 0 := by rw [cost, s.charge_zero]; rfl

theorem cost_add (A B) : s.cost (A+B) = s.cost A + s.cost B := by
  rw [cost,s.charge_add]; rfl

theorem cost_neg (A) : s.cost (-A) = -s.cost A := by
  rw [cost,s.charge_neg]; rfl

theorem cost_sub (A B) : s.cost (A-B) = s.cost A - s.cost B := by
  rw [cost,s.charge_sub]; rfl

theorem cost_response (M f g) :
    s.cost (s.response M f g) = s.returnBond M + s.purchase false f +
      if s.useIso then s.purchase true g else 0 := by
  rw [response,cost_add,cost_add]
  split
  · rfl
  · rw [cost_zero]; rfl

variable {s} {F : World ι}

theorem cost_symm (hx : (s.here F x.1 x.2).IsSymm) :
    (s.cost F x).IsSymm :=
  (s.frame x.1 x.2).charge_symm hx

open Cal EE.Spot Filter

theorem vac_symm {s : Pen.Staff} {l : WZ.Slip s} {c : WZ.Coupon l} (hc : c.Good) (w) :
    (c.vac w).IsSymm := by
  ext i j : 1
  rw [Matrix.transpose_apply,WZ.Coupon.vac,Clock.mean_apply_apply,Clock.mean_apply_apply]
  exact congrArg (fun f => Clock.mean f w) (funext fun z => (hc.F.symm ..).apply i j)

variable {k : ℕ} {T T' : Banknote ι} {M N : View ι KM} {b : Bool} {f g : Paint y ι}

theorem Can.draw (p : s.Can k T) :
    ∃ M f g, s.Note k M ∧ s.CanPay k false f ∧ s.CanPay k true g ∧
      (s.useIso = false → g = 0) ∧
      Set.EqOn T (s.cost (s.response M f g)) s.stage.D := by
  obtain ⟨M,f,g,n,u,v,e,r⟩ := p.matchable
  exact ⟨M,f,g,n,u,v,e,fun _ hx => r hx⟩

theorem Can.of_draw (mem : s.Entries k (curry T)) (symm : s.Symm (curry T))
    (n : s.Note k M) (u : s.CanPay k false f) (v : s.CanPay k true g)
    (e : s.useIso = false → g = 0)
    (r : Set.EqOn T (s.cost (s.response M f g)) s.stage.D) : s.Can k T :=
  ⟨mem,symm,M,f,g,n,u,v,e,fun _ _ hx => r hx⟩

variable [Stave.Theory] [ArcTheory] [PoseChart.Theory] [Cal.ZoomTheory] [EE.Theory]

namespace Live
variable (h : s.Live)
include h

theorem wideMat {d : ℕ} (hk : k ≤ s.stage.steps) {T : Site ι → Actor.Mat d}
    (p : s.stage.PMat k T) : s.stage.Wide T :=
  fun x hx => hol_matrix_iffZ.mpr fun i j => (h.narrow hk).wide (p i j) x hx

theorem wide_can (hk : k ≤ s.stage.steps) (p : s.Can k T) : s.stage.Wide T :=
  h.wideMat hk p.entries

omit h in
theorem nice (p : s.stage.Wide T) (hx : x ∈ s.stage.D) :
    niceM (T ∘ s.hop x.1) (Actor.axis x.2) :=
  niceM_zoom.mpr ((p x hx).at_box (s.center _))

theorem entries_nice (hk : k ≤ s.stage.steps) (p : s.Entries k M) (hx : x ∈ s.stage.D) :
    niceM (uncurry M ∘ s.hop x.1) (Actor.axis x.2) :=
  nice (h.wideMat hk p) hx

theorem return_symm (hk : k ≤ s.stage.steps) (p : s.Note k M) :
    s.Symm (curry (s.returnBond M)) :=
  fun _ _ ht => cost_symm ((h.venue_metric ..).isSymmAt.linDensity_isSymm _ _
    (h.bank.regular (h.cap hk) p ht))

theorem neutral_lin (hk : k ≤ s.stage.steps) (p : s.Note k M) (hx : x ∈ s.stage.D)
    {H : Banknote ι} (he : ∀ z ∈ s.stage.rect x,
      H (s.hop x.1 z) = uncurry M (s.hop x.1 z)) :
    s.stage.Lin H (s.returnBond M) x := by
  refine (eventually_mem_set.mpr (s.neighborhood (s.center x))).mono fun z hz =>
    h.pull_lin (h.bank.regular (h.cap hk) p) hx hz _ ?_
  exact (eventually_mem_set.mpr (s.neighborhood hz)).mono fun w hw =>
    (he w hw).trans (h.bank.metric (h.cap hk) p (h.stable x hx hw)).symm

theorem return_eq (hk : k ≤ s.stage.steps) (p : s.Note k M) (hx : x ∈ s.stage.D) :
    s.returnBond M x =
      linDensity s.stage.Λ (s.stage.μ ∘ s.hop x.1) (s.stage.g ∘ s.hop x.1)
        (uncurry M ∘ s.hop x.1) (Actor.axis x.2) := by
  have g := h.neutral_lin hk p hx (H:=uncurry M) (fun _ _ => rfl)
  unfold Actor.Stage.Lin Filter.EventuallyEq at g
  have e := of_eventually_nhdsZ g
  change s.returnBond M (s.hop x.1 (Actor.axis x.2)) = _ at e
  rw [s.hop_axis] at e
  exact e

theorem return_zero (hx : x ∈ s.stage.D) : s.returnBond 0 x = 0 := by
  rw [h.return_eq (Nat.zero_le _) (h.set.note_zero (Nat.zero_le _)) hx]
  exact (linDensity_linear ..).zero _

theorem return_add (hk : k ≤ s.stage.steps) (p : s.Note k M) (q : s.Note k N)
    (hx : x ∈ s.stage.D) :
    s.returnBond (M+N) x = s.returnBond M x + s.returnBond N x := by
  rw [h.return_eq hk (h.set.note_add (h.cap hk).le p q) hx,
    h.return_eq hk p hx, h.return_eq hk q hx]
  exact (linDensity_linear ..).add (h.entries_nice hk p.entries hx) (h.entries_nice hk q.entries hx)

theorem purchase_symm (hk : k ≤ s.stage.steps) (ho : s.Open b) (p : s.CanPay k b f) :
    s.Symm (curry (s.purchase b f)) := by
  intro r t _
  obtain ⟨_,_,_,hc,e⟩ := h.bank.show_receipt (h.cap hk) ho p r.i (s.clock r)
  apply cost_symm
  change (s.buy b f r.i (s.clock r) _).IsSymm
  rw [← e]
  exact vac_symm hc _

theorem purchase_zero (ho : s.Open b) : s.purchase b 0 = 0 := by
  rw [purchase,h.bank.buy_zero h.set ho,cost_zero]

theorem purchase_add (hk : k ≤ s.stage.steps) (ho : s.Open b)
    (p : s.CanPay k b f) (q : s.CanPay k b g) :
    s.purchase b (f+g) = s.purchase b f + s.purchase b g := by
  rw [purchase,h.bank.add (h.cap hk) ho p q,cost_add]; rfl

theorem purchase_neg (hk : k ≤ s.stage.steps) (ho : s.Open b)
    (p : s.CanPay k b f) : s.purchase b (-f) = -s.purchase b f := by
  rw [purchase,h.bank.buy_neg h.set (h.cap hk) ho p,cost_neg]; rfl

theorem return_cost (M) : s.cost (s.response M 0 0) = s.returnBond M := by
  rw [cost_response,h.purchase_zero open_tx,add_zero]
  split
  · rename_i hi
    rw [h.purchase_zero (open_iso hi),add_zero]
  · rw [add_zero]

theorem can_zero (hk : k ≤ s.stage.steps) : s.Can k 0 := by
  have c := (h.cap hk).le
  refine .of_draw (fun _ _ => (h.terrain hk).zero) (fun _ _ _ => Matrix.isSymm_zero)
    (h.set.note_zero c) (h.set.can_zero c) (h.set.can_zero c) (fun _ => rfl) ?_
  rw [h.return_cost]
  exact fun _ hx => (h.return_zero hx).symm

theorem can_return (hk : k < s.stage.steps) (p : s.Note k M) :
    s.Can (k+1) (s.returnBond M) := by
  have c := (h.cap hk).le
  refine .of_draw (h.bank.record (h.cap hk.le) p) (h.return_symm hk.le p)
    (h.set.note_mono k.le_succ c p) (h.set.can_zero c) (h.set.can_zero c)
    (fun _ => rfl) ?_
  rw [h.return_cost]
  exact fun _ _ => rfl

theorem can_purchase (hk : k < s.stage.steps) (ho : s.Open b) (p : s.CanPay k b f) :
    s.Can (k+1) (s.purchase b f) := by
  have c := (h.cap hk).le
  have m : s.Entries (k+1) (curry (s.purchase b f)) :=
    h.bank.sales (h.cap hk.le) ho p
  have n := h.purchase_symm hk.le ho p
  have d := h.set.note_zero c
  have p' := h.set.can_mono k.le_succ c p
  cases b with
  | false =>
    refine .of_draw m n d p' (h.set.can_zero c) (fun _ => rfl) ?_
    rw [cost_response]
    intro x hx
    rw [Pi.add_apply,Pi.add_apply,h.return_zero hx,zero_add]
    split
    · rename_i hi
      rw [h.purchase_zero (open_iso hi),Pi.zero_apply,add_zero]
    · rw [Pi.zero_apply,add_zero]
  | true =>
    have hi := ho rfl
    refine .of_draw m n d (h.set.can_zero c) p' (by simp [hi]) ?_
    rw [cost_response,h.purchase_zero open_tx,add_zero,ite_eq_left hi]
    intro x hx
    rw [Pi.add_apply,h.return_zero hx,zero_add]

theorem can_neg_purchase (hk : k < s.stage.steps) (ho : s.Open b) (p : s.CanPay k b f) :
    s.Can (k+1) (-s.purchase b f) :=
  h.purchase_neg hk.le ho p ▸ h.can_purchase hk ho (h.set.can_neg (h.cap hk.le).le p)

theorem can_add (hk : k ≤ s.stage.steps) (p : s.Can k T) (q : s.Can k T') :
    s.Can k (T+T') := by
  obtain ⟨M,f,g,n,u,v,e,r⟩ := p.draw
  obtain ⟨M',f',g',n',u',v',e',r'⟩ := q.draw
  have c := (h.cap hk).le
  refine .of_draw (fun i j => (h.terrain hk).add (p.entries i j) (q.entries i j))
    (p.symm.add q.symm) (h.set.note_add c n n')
    (h.set.can_add c u u') (h.set.can_add c v v') (fun hi => by rw [e hi,e' hi,add_zero]) ?_
  have iso :
      (if s.useIso then s.purchase true (g+g') else 0) =
        (if s.useIso then s.purchase true g else 0) +
        (if s.useIso then s.purchase true g' else 0) := by
    split
    · exact h.purchase_add hk (open_iso ‹_›) v v'
    · rw [add_zero]
  intro x hx
  rw [Pi.add_apply,r hx,r' hx,cost_response,cost_response,cost_response,
    h.purchase_add hk open_tx u u',iso]
  simp only [Pi.add_apply,h.return_add hk n n' hx]
  abel

theorem can_sum (hk : k ≤ s.stage.steps) {α : Type*} {S : Finset α} {a : α → Banknote ι}
    (ha : ∀ i ∈ S, s.Can k (a i)) : s.Can k (∑ i ∈ S, a i) :=
  Finset.sum_induction a (s.Can k) (fun _ _ => h.can_add hk) (h.can_zero hk) ha

theorem can_congr (hk : k ≤ s.stage.steps) (he : Set.EqOn T T' s.stage.D)
    (p : s.Can k T) : s.Can k T' := by
  obtain ⟨M,f,g,n,u,v,e,r⟩ := p.draw
  refine .of_draw (fun i j => (h.terrain hk).congr (p.entries i j)
    (fun _ _ ht => congrArg (fun A : KM => A i j) (he ht))) ?_
    n u v e (he.symm.trans r)
  intro r t ht
  change (T' (r,t)).IsSymm
  rw [← he (show (r,t) ∈ s.stage.D from ht)]
  exact p.symm ht

theorem can_mono (hj : j ≤ k) (hk : k ≤ s.stage.steps) (p : s.Can j T) : s.Can k T := by
  obtain ⟨M,f,g,n,u,v,e,r⟩ := p.draw
  have c := (h.cap hk).le
  exact .of_draw (fun i j => h.mono hj hk (p.entries i j)) p.symm
    (h.set.note_mono hj c n) (h.set.can_mono hj c u) (h.set.can_mono hj c v) e r

theorem vault (hk : k ≤ s.stage.steps) : s.stage.Bank k where
  congr _ _ := h.can_congr hk
  zero := h.can_zero hk
  add _ _ := h.can_add hk
  narrow _ p := Can.entries p
  symm _ p _ hx := Can.symm p hx

end Live

/-! ### Guard cut -/
open SlotAperture

def guard (s : Shop y ι) (x : Site ι) : KC :=
  ramp (K.real 0.25) (K.real 0.35) (s.canvas x.1 x.2)

private theorem guard_bounds :
    0.22 < K.real 0.25 ∧ K.real 0.25 < K.real 0.35 ∧ K.real 0.35 < 0.4 := by
  norm_num [map_ofNat]

theorem guard_price (s : Shop y ι) (x) : Price 0 (s.guard x) :=
  (price_ramp ..).ofK

theorem guard_zero (hx : s.canvas x.1 x.2 < 0.22) : s.guard x = 0 := by
  rw [guard, ramp_eq_zero guard_bounds.2.1 (hx.trans guard_bounds.1).le]
  simp

theorem guard_one' (hx : K.real 0.35 ≤ s.canvas x.1 x.2) : s.guard x = 1 := by
  rw [guard,ramp_eq_one guard_bounds.2.1 hx]
  simp

theorem guard_one (hx : 0.4 ≤ s.canvas x.1 x.2) : s.guard x = 1 :=
  guard_one' (guard_bounds.2.2.le.trans hx)

namespace Live
variable (h : s.Live)
include h

theorem guard_acts (hk : k ≤ s.stage.steps) :
    Acts (s.P k) (curry s.guard) :=
  (h.terrain hk).canvas (lo:=0.25) (hi:=0.35) (by norm_num) (by norm_num) (by norm_num)

theorem guard_hood (hx : x ∈ s.stage.D) (hc : 0.4 ≤ s.canvas x.1 x.2) :
    ∀ᶠ t in nhdsZ x.2, s.V x.1 t ∧ s.guard (x.1,t) = 1 := by
  refine (eventually_mem_set.mpr (disc_mem_nhdsZ (s.key.w 20))).mono fun t ht => ?_
  have hv : s.hop x.1 (Actor.axis t) ∈ s.stage.D :=
    h.stable _ hx (s.rect_axis ht)
  have hb := h.canvas hx (s.rect_axis ht)
  rw [s.hop_axis] at hb hv
  refine ⟨hv, guard_one' ?_⟩
  rw [show (0.4 : K) = K.real 0.4 by norm_num [map_ofNat]] at hc
  exact (((SlotAperture.ShadeLE.of_le hc).of_high_right hb).gt
    (gap_std (by norm_num))).le

theorem neutral (hk : k < s.stage.steps) (M : Banknote ι)
    (m : s.stage.PMat k M) (sym : Actor.SymmOn M s.stage.D)
    (price : ∀ x ∈ s.stage.D, Price s.stage.floor (M x)) :
    ∃ T, s.Can (k+1) T ∧ ∀ x ∈ s.stage.U 0, s.stage.Lin M T x := by
  let n := curry (fun x => s.guard x • M x)
  have e : s.Note k n := {
    entries i j := h.guard_acts hk.le (m i j)
    price r t ht := ((s.guard_price (r,t)).smul (price _ ht)).mono
      (by rw [zero_add]; exact s.floor_bond)
    symm _ _ ht := (sym _ ht).smul _
    guard r t _ hc := by
      change s.guard (r,t) • _ = _
      rw [guard_zero hc,zero_smul]
  }
  refine ⟨_,h.can_return hk e, fun x hx => h.neutral_lin hk.le e hx.1 ?_⟩
  intro z hz
  have g : s.HereAt 0 (s.hop x.1 z) := h.stableU 0 x hx hz
  change _ = s.guard (s.hop x.1 z) • _
  rw [guard_one g.canvas.lower,one_smul]

/-! ## Stage ready -/

theorem demand_symm (d : s.Demand F) : Actor.SymmOn (s.cost F) s.stage.D :=
  fun _ hx => cost_symm (d.nice hx).isSymm

theorem demand_price (d : s.Demand F) (x) (hx : x ∈ s.stage.U 0) :
    Price (s.stage.p₀ + s.stage.N) (s.cost F x) :=
  ((h.fit hx.1).charge (d.price hx.1)).mono s.demand_budget

theorem demand_div (d : s.Demand F) (x) (hx : x ∈ s.stage.U 0) (hw : x ∈ s.stage.W 0) :
    Price s.stage.hard (s.stage.divergence (s.cost F) x) := by
  rw [h.divergence d.nice hx.1]
  exact ((h.fit hx.1).burden (d.compatible (HereAt.apron hx) hw.2.upper)).mono h.div_budget

theorem bond_paid (hk : k < c 180) (p : s.Note k M) :
    s.Paid (s.q - 2*toll y) (s.here (s.bond M)) := by
  intro r t ht
  have hp := p.price ht
  rw [← h.bank.metric hk p ht] at hp
  have g := h.fit (x := (r,t)) ht
  have q := g.unmetric hp
  unfold Sleeve.metric at q
  rw [g.valid.unmetric_metric] at q
  exact q.mono (by penfee [s.toll_gap])

theorem accurate (p : Price (s.stage.level s.stage.n - 4*s.stage.N) (s.cost F x))
    (hx : x ∈ s.stage.D) : Price (s.q + s.gain) (s.here F x.1 x.2) := by
  change Price _ ((s.frame _ _).charge _) at p
  have q := (h.fit hx).refund p
  rw [(h.fit hx).valid.refund_charge] at q
  exact q.mono s.level_le

variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

theorem good : s.stage.Good where
  toRates := s.rates
  stable := h.stable
  shrinkU := h.shrinkU
  shrinkW := h.shrinkW
  base _ := h.base
  defect _ := h.defect
  Q_wide := h.Q_wide
  γ_wide := h.γ_wide
  G_wide := h.G_wide
  ν_wide := h.ν_wide
  g_wide := h.g_wide
  μ_wide := h.ν_wide
  γ_acts := h.γ_acts
  G_acts := h.G_acts
  Ginv_acts := h.Ginv_acts
  ν_acts := h.ν_acts
  νinv_acts := h.νinv_acts
  narrow _ := h.narrow
  bank _ := h.vault
  mono _ _ hi hj _ := h.mono hi hj
  can_mono _ _ hi hj _ := h.can_mono hi hj
  primitive _ hk _ := h.primitive hk

/-- Answering a request given the column laws. -/
theorem serves [ActorTheory] (writes : s.stage.Writes) : s.Serves := by
  intro D d
  obtain ⟨T,p,q⟩ := ActorTheory.solve h.good writes (T₀:=s.cost D) d.entries
    (h.demand_symm d) (h.demand_price d) (h.demand_div d)
  obtain ⟨M,f,g,n,u,v,e,r⟩ := Can.draw p
  refine ⟨_,_,_,_,h.steps_lt,n,u,v,e,h.bond_paid h.steps_lt n,?_⟩
  intro a t ht
  have hx := HereAt.of_apron (x:=(a,t)) s.stage.n ht
  refine h.accurate (x:=(a,t)) (F:=s.response M f g - D) ?_ hx.v
  rw [cost_sub,Pi.sub_apply,← r hx.v,← neg_sub (s.cost D _)]
  exact (q (a,t) hx).neg

end Live
end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
