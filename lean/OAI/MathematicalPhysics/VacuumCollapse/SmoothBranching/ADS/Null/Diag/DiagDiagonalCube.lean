module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagDiagonalAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.DiagDiagonalScales
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagDiagonalClose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice.Eye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroBridgeLp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GaugeMajor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice

/-!
# Diagonal replacement in a cubic

See ADS Xray.

We replace the cubic (trimmed, with one short leg and two high slot
bands) by `ask`, the ray current of the short leg integrated against
the net.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.VPrice Ultra.VPrice.Fall

open Ultra Micro RM Years Action Matrix RayPrice MeasureTheory Gauge
open scoped Matrix.Norms.Elementwise Real ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

section
/-! ## L² on part of a cylinder -/

section Arc
variable [Period]

def visitTime (s R : ℝ) : Set ℝ := {t | arc t s ≤ R}

lemma visitTime_meas (s R : ℝ) : MeasurableSet (visitTime s R) := by
  have hl : LipschitzWith 1 (arc · s) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact (arc_sub_arc_le ..).trans (arc_le ..)
  exact measurableSet_le hl.continuous.measurable measurable_const

set_option backward.isDefEq.respectTransparency.types false in
lemma visitTime_vol [TimeAPI] (s : ℝ) {R : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1) :
    timeVol.real (visitTime s R) = 2 * R := by
  have hp : Function.Periodic ((visitTime s R).indicator fun _ => (1 : ℝ)) Period.len := by
    intro t
    simp only [Set.indicator, visitTime, Set.mem_ofPred_eq, arc_periodic_left s t]
  have span : Set.Ioo (s - Period.len / 2) (s + Period.len / 2) ∩ visitTime s R =
      Metric.closedBall s R := by
    ext t
    simp only [visitTime, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall,
      Set.mem_Ioo, ← sub_lt_comm (a := s), ← sub_lt_iff_lt_add', Real.dist_eq]
    rw [and_comm (a := s - t < _), ← abs_sub_lt_iff]
    constructor
    · rintro ⟨ht, ha⟩
      rwa [arc, fold_self ht] at ha
    · intro h
      exact ⟨h.trans_lt (by linarith only [hr', four_le_len]), (arc_le ..).trans h⟩
  have h := time_integral hp ((integrable_const _).indicator (visitTime_meas ..))
    (s - Period.len / 2)
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right Period.len_pos.le),
    integral_Ioc_eq_integral_Ioo, show s - Period.len / 2 + Period.len = s + Period.len / 2 by ring,
    setIntegral_indicator (visitTime_meas ..), integral_indicator (visitTime_meas ..),
    span, setIntegral_const, setIntegral_const, Real.volume_real_closedBall hr] at h
  simpa using h.symm

end Arc

variable [Request] [Design] [Scene] [Span]
variable {e : Hy Event}

section Strip

variable {I : Type} [Fintype I] [BaseAPI] [TimeAPI]
variable {v : Hy (CField I)} {A : Hy ℝ}

omit [Span] in
lemma slice_gauge (hv : Ev (Lit v)) (t : Hy ℝ)
    (h : wnorm 1 (atTime v t) ≲[faint] A) :
    (fun q => toFn v (t, q)) ≲g[faint, L2 area3] A :=
  (gbound_iff_srep (hv.mono fun h => h.slice t)).mpr
    (RBall.iff.mpr ⟨hv.mono fun h => (h.slice t).fits, h⟩)

lemma Board.slice_major (b : Board e) (hv : Ev (Lit v))
    (h : ∀ t : Hy ℝ, wnorm 1 (atTime v t) ≲[faint] A) :
    Major cylVol (fun y S => Ev (e.weight y ≠ 0) →
      ‖toFn v y‖ ≲[faint] √e.R * A * S) := by
  let t : Hy (Set ℝ) := visitTime e.center.1 e.R
  let box : Hy (Set ESU) := t ×ˢ Set.univ
  have hbox : toFn v ≲g[faint, L2 (cylVol.restrict box)] √e.R * A := by
    simp only [cylVol, box, ← Measure.prod_restrict, Measure.restrict_univ]
    apply (GBound.luniform _ _ _ (fun t => slice_gauge hv t (h t))).trans
    · have vol : Ev (timeVol.real t = 2 * e.R) :=
        (b.radius.and b.radius_le).mono fun h => visitTime_vol _ h.1.le h.2
      simp only [OneTwo.root_two, measureReal_restrict_apply_univ]
      aprice [vol, b.radius]
    · exact .of_forall inferInstance
    · exact .of_forall inferInstance
    · exact hv.mono fun h => h.cont.aestronglyMeasurable
  have mb : Ev (MeasurableSet box) := .of_forall ((visitTime_meas ..).prod .univ)
  majorize [(Major.restrict_iff mb).mp hbox.major] with y S hy hw
  apply hy
  obtain ⟨_, -, s⟩ := b.site
  filter_upwards [hw, s] with _ hw s
  exact ⟨(le_max_left ..).trans ((s.support hw).trans
    (mul_le_of_le_one_left s.pos.le (by norm_num))), trivial⟩

end Strip

/-! ## Ordinary high slots

On the support of the event: the phase field has L² cost `√load`;
if not tall then `load^0.45` suffices. For the connection, `R` suffices.
The overflow contributions don't even need localization.
-/

open Classical in
def height (e : Hy Event) (p : Hy ℝ) : Hy ℝ :=
  if Tall e p then √e.load else e.load ^ (0.45 : ℝ)

variable {p q : Hy ℝ}

section
omit [Span]

lemma Board.height_le (b : Board e) (p : Hy ℝ) :
    Ev (0 < Diag.height e p ∧ Diag.height e p ≤ √e.load) := by
  classical
  by_cases h : Tall e p <;> simp only [Diag.height, h, ite_true, ite_false] <;>
    aprice [b.big, b.basic]

lemma Board.height_pay [CutAPI] (b : Board e) (hd : Ev (p ∈ allBands)) (h : Ev (p ≤ e.G)) :
    √e.R * √p ≲[faint] Diag.height e p := by
  have hp : Ev (1 ≤ p) := hd.mono fun h => (allBands_size h).1
  by_cases t : Tall e p
  · simp only [Diag.height, ite_eq_left t]
    aprice [h, b.radius, hp]
  · simp only [Diag.height, ite_eq_right t]
    aprice [b.small hd h t, hp, b.basic]

lemma Board.height_one (b : Board e) (p : Hy ℝ) :
    1 ≲[faint] Diag.height e p := by
  by_cases t : Tall e p
  · simp only [Diag.height, ite_eq_left t]; aprice [b.big, b.basic]
  · simp only [Diag.height, ite_eq_right t]; aprice [b.big, b.basic]

end

variable [RawKit]

structure Fields [Period] (v : RawField) : Prop where
  phase : Fits 1 (projectPhase v)
  conn : Fits 1 (projectConn v)

def line [Period] (v : RawField) := toFn (projectConn v)

structure High (e : Hy Event) (p : Hy ℝ) (v : Hy RawField) : Prop where
  fits : Ev (Fields v)
  bounds : Major cylVol (fun y S => Ev (e.weight y ≠ 0) →
    (‖realizePhase v y‖ ≲[faint] height e p * S) ∧ (‖line v y‖ ≲[faint] e.R * S))

variable {v : Hy RawField} {A : Hy ℝ}

omit [Span] in
lemma Short.fields (h : Short p A v) : Ev (Fields v) :=
  (h.phase_lit.and h.conn_lit).mono fun hx => ⟨hx.1.fits, hx.2.fits⟩

variable [BaseAPI] [CutAPI]

namespace High

lemma of_short [TimeAPI] (b : Board e) (h : Short p 1 v) (hd : Ev (p ∈ allBands))
    (ho : Ev (e.k ≤ p)) (hi : Ev (p ≤ e.G)) :
    High e p v where
  fits := h.fields
  bounds := by
    unfold line realizePhase
    majorize [b.slice_major h.phase_lit h.phase_slice, b.slice_major h.conn_lit h.conn_slice]
      with y S ph co w
    exact ⟨(ph w).trans (by aprice [b.height_pay hd hi]), (co w).trans (by aprice [b.basic, ho])⟩

variable [ExtractionCost]

lemma of_thin_l2 (b : Board e) (ho : Ev (e.k ≤ p))
    (hv : OBall faint 1 (cutTop p v) 1) :
    High e p (cutTop p v) := by
  have hp : Ev (1 ≤ p) := by aprice [ho, b.one]
  have hm : OBall faint (full (-1)) (cutTop p v) (e.R * 1) := by
    apply hv.dom_mul
    intro i
    simp only [full_apply, Wt.one_apply]
    by_cases hn : Ev (cutTop p v i ≠ 0)
    · have hl : Ev (p / 16 ≤ lam i.1) := by
        filter_upwards [hn, hp] with _ hn hp
        obtain ⟨_, hne, _⟩ := exists_of_ap_ne hn
        exact (top_laws hp).lower ((top_laws hp).symm hne)
      aprice [hl, b.basic, ho]
    · have hz : Ev (‖cutTop p v i‖ = 0) :=
        (ev_not.mpr hn).mono fun h => norm_eq_zero.mpr (not_ne_iff.mp h)
      aprice [hz]
  have ph := (RBd.mono (Exchange.smooth_bound ExtractionCost.phase_smooth 0) faint.base_le)
  have co := (RBd.mono (Exchange.smooth_bound ExtractionCost.conn_smooth 0) faint.base_le)
  simp only [zero_add, SobWt.zero] at ph co
  have hph := ph.ap₁ hv
  have hco := co.ap₁ hm
  refine ⟨(hph.fits.and hco.fits).mono (fun h => ⟨h.1, h.2⟩), ?_⟩
  majorize [hph.ltoFn.major, hco.ltoFn.major] with y S p' c _w
  exact ⟨p'.trans (by aprice [b.height_one p]), c.trans (by aprice [])⟩

end High

omit [BaseAPI] [CutAPI] in
lemma High.congr (h : High e p v) {w : Hy RawField} (he : Ev (v = w)) : High e p w where
  fits := by filter_upwards [h.fits, he] with _ h e; rwa [← e]
  bounds := h.bounds.mono fun _ _ h hw => ⟨rebase_norm (h hw).1
    (he.mono fun he => by rw [he]), rebase_norm (h hw).2 (he.mono fun he => by rw [he])⟩

section

variable [TimeAPI] [ExtractionCost] [Kit] [TieSym] [CloseAPI]
variable [Pace] [GoodSpan] [BandsAPI] [BreachAPI] {i : HPane} {x : Hy RunField}

lemma Board.high (b : Board e) (hg : Ev (P (mark i) / 16 ≤ e.G ∧ e.G ≤ 16 * P (mark i)))
    (hd : Ev (p ∈ allBands)) (ho : Ev (e.k ≤ p)) (hx : Tested i x) :
    High e p (Null.band p x) := by
  have hp : Ev (1 ≤ p) := by aprice [ho, b.one]
  by_cases hi : Ev (p ≤ e.G)
  · have dy := b.dyad_of_le hd hi
    apply High.congr (.of_short b (CloseAPI.short hx.toPlayer.modest hp (poly_of_band dy))
      hd ho hi)
    filter_upwards [dy] with _ dy
    rw [Null.band, cutTop_eq dy]
  · exact High.of_thin_l2 b ho
      ((hx.breach .plain).price (BandsAPI.top hp) (by aprice [hg, b.basic, hi])).l2

end
end

/-! ## Lipschitz cost of the cubic matrix -/

abbrev PhMat := Matrix Ix.Phase Ix.Phase ℂ
abbrev LegMap := Arr Ix.a →L[ℝ] PhMat

private def write (w : Ix.a → Ix.Phase → Ix.Phase → ℂ) : LegMap :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, x i • Matrix.of (w i)
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum] }

private theorem cd_write : ContDiff ℝ ∞ write := by
  let W : (Ix.a → Ix.Phase → Ix.Phase → ℂ) →ₗ[ℝ] LegMap :=
    { toFun := write
      map_add' := fun u v => ContinuousLinearMap.ext fun x => by
        change (∑ i, x i • (Matrix.of (u i) + Matrix.of (v i))) = _
        simp only [smul_add, Finset.sum_add_distrib]
        rfl
      map_smul' := fun c u => ContinuousLinearMap.ext fun x => by
        change (∑ i, x i • c • Matrix.of (u i)) = _
        simp only [smul_comm _ c, ← Finset.smul_sum]
        rfl }
  exact W.toContinuousLinearMap.contDiff

private def baseline : V 4 × Mat 4 4 → CEFE.Tcr × Mat 4 4 := fun x =>
  ((reQ x.1, vecT 0 (-imQ x.1), reQ x.1 / 2), x.2)

private def legChart :=
  write ∘ ((fun x : CEFE.Tcr × Mat 4 4 => AtI.triCell x.1 x.2) ∘ baseline)

private theorem cd_legChart [Pencil.API] : ContDiff ℝ ∞ legChart := by
  have h : ContDiff ℝ ∞ (fun x : CEFE.Tcr × Mat 4 4 => AtI.triCell x.1 x.2) :=
    Pencil.API.triCell_smooth
  suffices hf : ContDiff ℝ ∞ baseline from cd_write.comp (h.comp hf)
  have hv : ContDiff ℝ ∞ (fun x : V 4 × Mat 4 4 => vecT 0 (-imQ x.1)) := by
    apply contDiff_pi.mpr
    intro i
    simp only [vecT, arr4, Pi.neg_apply, imQ]
    split_ifs <;> fun_prop
  unfold baseline reQ
  fun_prop

private def chartLeg [StagePt] (y : ESU) : LegMap :=
  legChart (y.2.val, bothSolder pump y)

section Sign

variable [Request] [Design]

def gate [Moment] [Horizon] (e : Event) (y : ESU) : ℝ :=
  e.weight y * smoothSign e.k y

variable [Scene] [Span] {e : Hy Event}

lemma Board.gate_cont (b : Board e) : Ev (Continuous (gate e)) := by
  obtain ⟨_, -, s⟩ := b.site
  exact s.mono fun s => s.smooth.continuous.mul s.sign.smooth.continuous

lemma Board.gate_per (b : Board e) : Ev (Per (gate e)) := by
  obtain ⟨_, -, s⟩ := b.site
  filter_upwards [s] with _ s y
  rw [gate, gate, s.per, s.sign.per]

lemma Board.gate_size (b : Board e) (y : Hy ESU) : gate e y ≲ 1 := by
  obtain ⟨_, -, s⟩ := b.site
  unfold gate
  aprice [show Ev (0 ≤ e.weight y ∧ e.weight y ≤ 1) from s.mono fun s => s.range _,
    show Ev (|smoothSign e.k y| ≤ 1) from s.mono fun s => s.sign.le _]

lemma Board.gate_lip (b : Board e) (y z : Hy ESU) :
    gate e y - gate e z ≲ e.fuse * dist y z / e.R := by
  obtain ⟨C, _, s⟩ := b.site
  aprice [show Ev (|gate e y - gate e z| ≤ C * e.fuse / e.R * cdist y z)
            from s.mono fun s => s.signed_lip y z,
    show Ev (0 ≤ cdist y z) from .of_forall (dist_nonneg.trans (le_max_right ..)),
    show Ev (cdist y z ≤ dist y z) from .of_forall
      (max_le_max (arc_le ..) le_rfl)]

end Sign

section Basis

private lemma legOp_formula [Request] [Design] [Moment] [Horizon] [RawKit] [StagePt]
    (e : Event) (v : RawField) (y : ESU) :
    legOp e v y = (gate e y / 2) • chartLeg y (line v y) := by
  simp only [legOp, chartLeg, legChart, Function.comp_apply, baseline, line]
  rfl

variable [Request] [Design] [Scene] [Stage] [StageCost] [StageDuo]
  [ReflectionAPI] [Kit] [Pencil.API]

open scoped Topology

private lemma chart_tame (y : Hy ESU) :
    Tame legChart (y.2.val, bothSolder pump y) := by
  obtain ⟨q, h⟩ := exists_near_of_compactSpace y.2
  have hs : Ultra.Near (𝓝 1) (bothSolder pump y) :=
    near_nhds_iff.mpr (by simp only [dist_eq_norm]; exact backdrop_actual.tiny y)
  exact ⟨_, (h.map continuous_subtype_val.continuousAt).prodMk hs, cd_legChart.contDiffAt⟩

private lemma chart_size (y : Hy ESU) : ‖chartLeg y‖ ≲ 1 := (chart_tame y).size

private lemma chart_lip (y z : Hy ESU) : ‖chartLeg y - chartLeg z‖ ≲ dist y z := by
  simp only [← dist_eq_norm]
  apply ((chart_tame y).lip (chart_tame z)).trans
  simp only [Prod.dist_eq, ← Subtype.dist_eq]
  avprice [solder_lip y z,
    show Ev (0 ≤ cdist y z) from .of_forall (dist_nonneg.trans (le_max_right ..)),
    show Ev (cdist y z ≤ max (dist y.1 z.1) (dist y.2 z.2)) from
      .of_forall (max_le_max (arc_le ..) le_rfl)]

private lemma chart_cont : Ev (Continuous chartLeg) := by
  filter_upwards [backdrop_actual.cont] with _ h
  exact cd_legChart.continuous.comp
    (continuous_snd.subtype_val.prodMk (by exact h : Continuous (bothSolder pump)))

omit [Pencil.API] in
private lemma chart_per : Ev (Per chartLeg) := by
  filter_upwards [backdrop_actual.per] with _ h y
  change Per (bothSolder pump) at h
  rw [chartLeg, chartLeg, h]; rfl

end Basis

section
variable [Request] [Design] [Scene] [Span] [Stage] [StageCost] [StageDuo]
  [ReflectionAPI] [Kit] [Pencil.API] [RawKit]
variable {e : Hy Event} {v u w : Hy RawField} {A p q : Hy ℝ}

private lemma Board.leg_size (b : Board e) (v : Hy RawField) (y : Hy ESU) :
    ‖legOp e v y‖ ≲ ‖line v y‖ := by
  simp only [legOp_formula]
  mvbound [b.gate_size y, chart_size y]
  aprice [b.gate_size y]

private lemma Board.patch (b : Board e) (h : Short e.k A v) :
    PatchLip e.R (e.k * A * e.load ^ (0.001 : ℝ)) (legOp e v) where
  bound y := by
    have hv : ‖line v y‖ ≲[faint] e.k * A := h.conn_point y
    aprice [b.leg_size v y, hv, b.big, b.basic]
  per := by
    filter_upwards [b.gate_per, chart_per] with _ g c y
    simp only [legOp_formula, line]
    rw [g, c, toFn_per]
  lip y z := by
    have gl : ‖gate e y / 2 - gate e z / 2‖ ≲ e.fuse * dist y z / e.R := by
      simp only [← sub_div]
      aprice [b.gate_lip y z]
    have gs : ‖gate e y / 2‖ ≲ 1 := by aprice [b.gate_size y]
    have hl : ‖chartLeg y (line v y) - chartLeg z (line v z)‖ ≲[faint]
        e.k ^ 2 * A * dist y z := by
      have eq [UIdx] : chartLeg y (line v y) - chartLeg z (line v z) =
          chartLeg y (line v y - line v z) + (chartLeg y - chartLeg z) (line v z) := by
        rw [map_sub, _root_.sub_apply, sub_add_sub_cancel]
      simp only [eq]
      unfold line
      mvbound [chart_size y, h.conn_lip y z, chart_lip y z, h.conn_point z]
      aprice [b.one, show Ev (0 ≤ cdist y z) from .of_forall (dist_nonneg.trans (le_max_right ..)),
        show Ev (cdist y z ≤ dist y z) from .of_forall (max_le_max (arc_le ..) le_rfl)]
    have hv : ‖line v z‖ ≲[faint] e.k * A := h.conn_point _
    simp only [legOp_formula]
    mvbound! [gl, gs, hl, chart_size z, hv]
    aprice [b.slow_fuse, b.slow, b.big, b.basic]

private lemma Board.leg_cont (b : Board e) (h : Short e.k A v) : Ev (Continuous (legOp e v)) := by
  filter_upwards [b.gate_cont, chart_cont, h.conn_lit] with _ g c l
  rw [funext (legOp_formula e v)]
  exact (g.div_const _).smul (c.clm_apply l.cont)

/-! ## The three orientations

`leg` includes all scalar weights, with the half factor. `lead`
is the single orientation. This is the only term to replace;
we bound the other two as errors.
-/

def leg [UIdx] (e : Event) (v u w : RawField) (y : ESU) : ℂ :=
  (legOp e v y *ᵥ realizePhase u y) ⬝ᵥ realizePhase w y

def lead [UIdx] (e : Event) (v u w : RawField) : ℂ :=
  hintegral cylVol (leg e v u w)

variable [BaseAPI]

private lemma Board.leg_meas (b : Board e) (hv : Ev (Fields v)) (hu : Ev (Fields u))
    (hw : Ev (Fields w)) : Ev (AEStronglyMeasurable (leg e v u w) cylVol) := by
  filter_upwards [b.gate_cont, chart_cont, hv, hu, hw] with _ g c hv hu hw
  let F (z : ESU × Arr Ix.a × Arr Ix.Phase × Arr Ix.Phase) :=
    (((gate e z.1 / 2) • chartLeg z.1 z.2.1) *ᵥ z.2.2.1) ⬝ᵥ z.2.2.2
  have hc : Continuous F := by unfold F; fun_prop
  unfold leg
  simp only [legOp_formula]
  have hm : AEStronglyMeasurable
      (F ∘ (fun y => (y, line v y, realizePhase u y, realizePhase w y))) cylVol :=
    hc.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
      ((CRep.to_fn hv.conn).memLp.aestronglyMeasurable.prodMk
        ((CRep.to_fn hu.phase).memLp.aestronglyMeasurable.prodMk (CRep.to_fn hw.phase).memLp.aestronglyMeasurable)))
  simpa only [F, Function.comp_def] using hm

omit [BaseAPI] in
private lemma Board.leg_est (b : Board e) (v u w : Hy RawField) (y : Hy ESU) {D : Hy ℝ}
    (h : Ev (e.weight y ≠ 0) →
      ‖line v y‖ * ‖realizePhase u y‖ * ‖realizePhase w y‖ ≲[faint] D) :
    ‖leg e v u w y‖ ≲[faint] D := by
  unfold leg
  by_cases he : Ev (e.weight y ≠ 0)
  · mvbound [b.leg_size v y]
    aprice [h he]
  · exact rebase .zero ((ev_not.mpr he).mono fun he => by simp [legOp, not_ne_iff.mp he])

private lemma Board.lead_bound (b : Board e)
    (hv : Short e.k A v) (hu : High e p u) (hw : High e q w) :
    ‖lead e v u w‖ ≲[faint] e.k * A * height e p * height e q := by
  refine GBound.lhintegral (gbound_major_one.mpr ?_) (b.leg_meas hv.fields hu.fits hw.fits)
  majorize [hu.bounds, hw.bounds] with y S hu hw
  apply b.leg_est
  intro he
  unfold line
  aprice [hv.conn_point y, (hu he).1, (hw he).1]

private lemma Board.permuted (b : Board e)
    (hv : Short e.k A v) (hu : High e p u) (hw : High e q w) :
    let cost : Hy ℝ := e.R * (e.k ^ 2 * A) * √e.load
    (‖lead e u w v‖ ≲[faint] cost) ∧ (‖lead e w v u‖ ≲[faint] cost) := by
  constructor
  · refine GBound.lhintegral (gbound_major_one.mpr ?_) (b.leg_meas hu.fits hw.fits hv.fields)
    majorize [hu.bounds, hw.bounds] with y S hu hw
    apply b.leg_est
    intro he
    aprice [hv.phase_point y, (hu he).2, (hw he).1, b.height_le q]
  · refine GBound.lhintegral (gbound_major_one.mpr ?_) (b.leg_meas hw.fits hv.fields hu.fits)
    majorize [hu.bounds, hw.bounds] with y S hu hw
    apply b.leg_est
    intro he
    aprice [hv.phase_point y, (hu he).1, (hw he).2, b.height_le p]

variable [RawBasic]

omit [Pencil.API] [Kit] [ReflectionAPI] [StageCost] [StageDuo] [BaseAPI] in
private lemma cube_eq [UIdx] (e : Event) (v u w : RawField) :
    e.cube true v u w = lead e v u w + lead e u w v + lead e w v u := by
  have eq (v u w) : lead e v u w = e.tri true v u w / 2 := by
    unfold lead leg Event.tri
    simp only [legOp_eq, div_eq_mul_inv, ← smul_mul_assoc, hintegral_mul_const]
  rw [eq, eq, eq, Event.cube, triShuffle]
  ring

variable [TimeAPI]

omit [RawBasic] in
private lemma Board.lead_strip (b : Board e)
    (hv : Short e.k A v)
    (hu : Ev (Lit (projectPhase u))) (hw : Ev (Lit (projectPhase w))) :
    let z : Hy (CField Ix.Phase) := matrixOp (legOp e v) (projectPhase u)
    Ev (lead e v u w = dPair e.R e.center.1 (barOp z) (projectPhase w)) := by
  intro z
  have ha : Ev (Lit z ∧ toFn z = fun y => legOp e v y *ᵥ realizePhase u y) := by
    filter_upwards [hu, (b.patch hv).per, b.leg_cont hv] with _ hu hp hc
    have hr := hu.rep.mat hp (memLp_cylVol hc)
    have cont := hc.matrix_mulVec hu.cont
    exact ⟨⟨hr.fits, (hr.toFn_eq cont).symm ▸ cont⟩, hr.toFn_eq cont⟩
  have hs : Ev (∀ y, e.weight y = 0 → toFn z y = 0) := by
    filter_upwards [ha] with _ ha y h
    simp [ha.2, legOp, h]
  filter_upwards [ha, hw, b.on_strip ha.left hw hs] with _ ha hw hd
  rw [← hd, lead]
  unfold leg
  rw [← hintegral_eq, ha.2]; rfl
  exact (memLp_cylVol (ha.1.cont.dotProduct hw.cont)).integrable le_rfl

end

/-! ## Replacement -/

open Front WGeo

variable [Request] [Design] [Scene] [Span]
variable {e : Hy Event} {v : Hy RawField} {A p q : Hy ℝ} {x y : Hy RunField}
variable [Stage] [Kit] [KitSym] [TieSym] [StageCost] [StageDuo] [ReflectionAPI]
  [BeamAPI] [PhysicalBeamAPI] [TieSymOK]

omit [Span] in
lemma Board.lens (b : Board e) : Ev (Lens e .actual) :=
  backdrop_actual.lens (aperture_scales b.one b.radius b.radius_le)

variable [RawKit]

def query [UIdx] (e : Event) (v : RawField) (y : ESU) (n : S2) : ℂ :=
  e.current .actual y n v

private lemma Board.test (b : Board e) (hv : Short e.k A v) :
    ScanTest (e.k * A * e.load ^ (0.001 : ℝ)) (query e v) ∧ Supported e (query e v) := by
  refine ⟨⟨?_, ?_⟩, .of_forall fun y he n => by simp [query, Event.current, he]⟩
  · filter_upwards [b.gate_cont, b.lens, hv.conn_lit] with _ g l c
    unfold Function.uncurry query Event.current
    exact (g.comp continuous_fst).smul (l.j_cont.dotProduct (c.cont.comp continuous_fst))
  · intro y n
    unfold query Event.current
    change ‖gate e y • (jVec .actual y n ⬝ᵥ toFn (projectConn v) y)‖ ≲[faint] _
    have hg : ‖gate e y‖ ≲ 1 := by aprice [b.gate_size y]
    mvbound [hg, beam_actual.j_bound y n, hv.conn_point y]
    aprice [b.big, b.basic]

variable [CutAPI] [RakeData] [LabelAPI] [AlphaAPI] {n : Hy Net}

omit [KitSym] [StageCost] [StageDuo] [ReflectionAPI] [BeamAPI] [PhysicalBeamAPI]
    [TieSymOK] [CutAPI] [LabelAPI] [AlphaAPI] in
lemma Reports.no_ask (r : Reports e p q x y n) (h : ¬Loose e p q) (v : Hy RawField) :
    Ev (ask e n v = 0) := by
  filter_upwards [r.off h] with _ he
  rw [he, ask, Net.integral]; rfl

lemma Reports.ask_bound (r : Reports e p q x y n) (b : Board e)
    (hx : Modest x) (hy : Modest y) (hv : Short e.k A v) :
    ‖ask e n v‖ ≲[faint] e.G * A * e.load ^ (0.002 : ℝ) := by
  by_cases t : Loose e p q
  · obtain ⟨P, tp, -, -, he⟩ := r.scan t
    obtain ⟨ht, hs⟩ := b.test hv
    refine rebase_norm ((ht.look_bound hx hy (tp.rake b) _ _ _).trans
      (by aprice [tp.one, tp.hi, b.basic, b.slow, b.big])) (he ht hs)
  · exact rebase .zero ((r.no_ask t v).mono fun he => by rw [he, norm_zero])

variable [BandsAPI] [ExtractionBandsAPI] [ExposeAPI] [DemodAPI]

omit [Span] [TieSym] [StageCost] [StageDuo] [ReflectionAPI] [BeamAPI] [PhysicalBeamAPI]
    [TieSymOK] [LabelAPI] [AlphaAPI] in
private lemma side (h : Tall e p) (hx : Modest x) :
    Broadcast e p 1 x (projectPhase (band p x)) (legSide p) := by
  refine (start_broadcast e hx (BandsAPI.cut h.one).phase).congr ?_ (.of_forall rfl) (.refl _)
  filter_upwards [h.one, h.dyad] with _ hp hd
  rw [band, cutTop_eq hd, (cut_laws hp).finite.mul_ap]

variable [BaseAPI] [TimeAPI] [Pencil.API] [Primitive] [KitPencil] [KitSymOK]

private lemma Reports.two_tall (r : Reports e p q x y n) (b : Board e)
    (t : Tall e p) (t' : Tall e q)
    (hx : Modest x) (hy : Modest y) (hv : Short e.k A v) :
    ‖lead e v (band p x) (band q y) - ask e n v‖ ≲[faint] e.G * A * e.load ^ (-0.03 : ℝ) := by
  obtain ⟨ht, hs⟩ := b.test hv
  have hr : Ev (Reads p q (legHead e v p) (legSide q) (query e v)) := by
    filter_upwards [ev_fiber beam_actual.tiny] with _ h
    exact leg_reads h e v p q
  have u := side t hx
  have w := side t' hy
  have err := r.strip b t t' hx hy (u.mul (b.patch hv)) w ht hs (by aprice []) hr
  refine rebase_norm (err.trans (by aprice [b.basic, b.big, b.slow])) ?_
  filter_upwards [b.lead_strip hv (u.lit b t) (w.lit b t')] with _ he
  rw [he]
  rfl

private lemma Reports.lead_gap (r : Reports e p q x y n) (b : Board e)
    (hx : Modest x) (hy : Modest y) (hv : Short e.k A v)
    (hu : High e p (band p x)) (hw : High e q (band q y)) :
    ‖lead e v (band p x) (band q y) - ask e n v‖ ≲[faint] e.G * A * e.load ^ (-0.03 : ℝ) := by
  by_cases t : Tall e p ∧ Tall e q
  · exact r.two_tall b t.1 t.2 hx hy hv
  have c : height e p * height e q ≲[faint] e.load ^ (0.95 : ℝ) := by
    rcases not_and_or.mp t with h | h
    · have : Ev (height e p = e.load ^ (0.45 : ℝ)) := .of_forall (ite_eq_right h)
      aprice [this, b.height_le q, b.basic]
    · have : Ev (height e q = e.load ^ (0.45 : ℝ)) := .of_forall (ite_eq_right h)
      aprice [this, b.height_le p, b.basic]
  refine rebase_norm ((b.lead_bound hv hu hw).trans (by aprice [c, b.basic, b.big, b.slow])) ?_
  filter_upwards [r.no_ask (fun l => t ⟨l.left, l.right⟩) v] with _ he
  rw [he, sub_zero]

variable [Mosaic] [Pace] [GoodSpan] [ExtractionCost] [BreachAPI] [CloseAPI] [SiteAPI] [RawBasic]
variable [Yard] [EntryAPI] {i : HPane}

lemma PairRun.cube_gap (r : PairRun i e p q x y)
    (ho : Ev (e.k ≤ min p q)) (hv : Short e.k A v) :
    ‖e.cube true v (band p x) (band q y) - ask e (sent e p q x y) v‖ ≲[faint]
      e.G * A * e.load ^ (-0.03 : ℝ) := by
  have b := r.board
  have hu := b.high r.gear r.bands.left (ho.mono fun h => (le_min_iff.mp h).1) r.left
  have hw := b.high r.gear r.bands.right (ho.mono fun h => (le_min_iff.mp h).2) r.right
  have hx := r.left.toPlayer.modest
  have hy := r.right.toPlayer.modest
  apply join_gap _ ((b.reports p q hx hy).lead_gap b hx hy hv hu hw)
  obtain ⟨h₁, h₂⟩ := b.permuted hv hu hw
  simp only [cube_eq, add_assoc, add_sub_cancel_left]
  avprice [h₁, h₂, b.basic, b.big, b.slow]

lemma PairRun.vote_gap (r : PairRun i e p q x y)
    (ho : Ev (e.k ≤ min p q)) (hv : Short e.k A v) :
    ‖vote e.k p q • e.cube true v (band p x) (band q y) - ask e (sent e p q x y) v‖ ≲[faint]
      e.G * A * e.load ^ (-0.03 : ℝ) := by
  have hz : Ev (vote e.k p q • ask e (sent e p q x y) v = ask e (sent e p q x y) v) := by
    by_cases t : Loose e p q
    · filter_upwards [t.vote r.board] with _ he
      rw [he, one_smul]
    · have r' := r.board.reports p q r.left.toPlayer.modest r.right.toPlayer.modest
      filter_upwards [r'.no_ask t v] with _ he
      rw [he, smul_zero]
  have h : Ev (|vote e.k p q| ≤ 1) := by
    apply Ev.of_forall
    intro
    unfold vote
    split_ifs <;> norm_num
  refine rebase_norm (x := vote e.k p q • (e.cube true v (band p x) (band q y) -
    ask e (sent e p q x y) v)) ?_ (hz.mono fun he => by rw [smul_sub, he])
  simp only [norm_smul]
  aprice [h, r.cube_gap ho hv]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
