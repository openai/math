module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieCurrent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsBands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Pointwise kernel estimates with ray operators

We have the axial estimates, including estimates on primitives.
Here we introduce the actual operators. This calculation underlies
both the single-ray and paired-ray averaging; it concerns
one band and a fixed source (and, for differences, a fixed pair
of backgrounds). See ADS Xray.

The steps:

* Basic identities for the current, including exact reflection.
* Applying a band operator and freezing its symbol.
* Putting the algebra into the estimates.

The main bounds here are `Test.combo_front`, `Test.pair_front`:
these are the two combinations, written as bounded errors
plus phase-derivative terms. See also
`Test.single_along`, `Test.pair_first` and `Test.pair_second`,
which actually differentiate the primitives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra RM Years Action Matrix
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix
open Micro
open scoped ComplexConjugate

/-!
## The current in one exchange band

Cf. ADS Xray: one of the two kernels evaluated against densities
on rays comes from the action slot testing the connection. Its
omitted sign changes under reflection. Here we record exact
(spectral and testing) identities; see the companion pointwise
kernel analysis for estimates.

We start with matrix algebra through a finite band. This keeps
unrestricted tests honest even with a linear extension used in
the definitions of infinite sums.
-/

section

/-! ### Passing through a finite band -/

variable {I J : Type}

lemma represent {T : MatOp I J} (h : RectFin T) (L : Arr J →ₗ⋆[ℂ] ℂ) (x) :
    L (T x) = pair x (T† (fun i => L (unit i))) := by
  rw [← h.pair_dag]
  have f := h.ap x
  rw [f.pair_eq_sum_left]
  conv_lhs => rw [← f.sum_unit]
  simp only [map_sum, map_smulₛₗ, smul_eq_mul]

lemma cbar_apply_mat [BaseAPI] [Swap I] [Swap J] {T : COp I J}
    (hb : cbarMat T = T) {x} (h : T.AppOK x) :
    cbar (T x) = T (cbar x) := by
  have e : cbarMat T (cbar x) = cbar (T x) := by
    rw [cbar, cbar, cbarMat]
    exact Signed.bars_ap_bar _ _ h
  rwa [hb, eq_comm] at e

lemma pair_cbar_left [BaseAPI] [Swap I] (x) {y : CField I} (hy : FinSupp y) :
    pair x (cbar y) = conj (pair (cbar x) y) := by
  conv_lhs => arg 1; rw [← cbar_cbar x]
  simp only [cbar]
  exact Signed.pair_bar _ (hy.hasSum_pair_right _).summable

/-! ### Testing on a ray -/

variable [RawKit] [TieSym] [Period]

def listen (y : ESU) (e : Mat 4 4) (n : V 4) : StateField →ₗ[ℂ] ℂ where
  toFun x := jLow e n ⬝ᵥ toFn (projectConn x) y
  map_add' _ _ := by rw [MatOp.ap_add, map_add, Pi.add_apply, dotProduct_add]
  map_smul' _ _ := by rw [MatOp.ap_smul, map_smul, Pi.smul_apply, dotProduct_smul]; rfl

variable {k : ℝ}

section
variable [CutAPI]

lemma test_current (hk : 1 ≤ k) (y e n) :
    (∃ x, cut k x = rayCurrent k y e n) ∧
    ∀ v, cbra v (rayCurrent k y e n) = listen y e n (cut k v) := by
  have h := cut_laws hk
  let L := (listen y e n).comp cbar
  let w i := L (unit i)
  have hp (v) : listen y e n (cut k (cbar v)) = pair v (cut k w) := by
    rw [h.bar_ap]
    have t := represent h.finite L v
    rwa [h.dag] at t
  have eq : cut k w = rayCurrent k y e n := by
    funext i
    exact (pair_unit_left ..).symm.trans (hp (unit i)).symm
  refine ⟨⟨w, eq⟩, fun v => ?_⟩
  rw [← eq, cbra, ← hp, cbar_cbar]

lemma finite_current (hk : 1 ≤ k) (y e n) : FinSupp (rayCurrent k y e n) := by
  obtain ⟨x,eq⟩ := (test_current hk y e n).1
  rw [← eq]
  exact (cut_laws hk).finite.ap x

end

/-! ### Symmetries -/

omit [TieSym] in
lemma fitsConn [StationAPI] [RawStation] {x : StateField} (hx : FinSupp x) (s : ℝ) :
    Fits (full s) (projectConn x) :=
  (RawStation.conn.maps s).ap (hx.fits _)

variable [StationAPI] [RawStation] [BaseAPI] [RawBasic]

omit [TieSym] [RawBasic] in
lemma repConn {x : StateField} (hx : FinSupp x) :
    CRep (projectConn x) (toFn (projectConn x)) := by
  have h := fitsConn hx 0
  rw [full.zero] at h
  exact CRep.to_fn h

variable [KitSym] [TieSymOK]

lemma bar_listen {x} (hx : FinSupp x) (y e n) :
    listen y e n (cbar x) = conj (listen y e n x) := by
  change _ ⬝ᵥ toFn (projectConn (cbar x)) y = conj (_ ⬝ᵥ _)
  rw [← cbar_apply_mat RawBasic.conn_bar (.of_finSupp hx)]
  have hc : cbar (projectConn x) = barOp (projectConn x) :=
    funext fun _ => cbar_apply ..
  rw [hc, toFn_barOp (repConn hx).fits, dotProduct_star,
    TieSymOK.jLow_real, dotProduct_comm, starRingEnd_apply]

section
variable [CutAPI]

lemma pair_current (hk : 1 ≤ k) (y e n v) :
    pair v (rayCurrent k y e n) = conj (listen y e n (cut k v)) := by
  have h := cut_laws hk
  have t := (test_current hk y e n).2 (cbar v)
  rwa [cbra, cbar_cbar, h.bar_ap, bar_listen (h.finite.ap _)] at t

lemma bar_current (hk : 1 ≤ k) (y e n) :
    cbar (rayCurrent k y e n) = rayCurrent k y e n := by
  funext i
  rw [← pair_unit_left (cbar _) i, ← pair_unit_left (rayCurrent k y e n) i,
    pair_cbar_left _ (finite_current hk _ _ _), ← cbra, (test_current hk _ _ _).2,
    pair_current hk]

end

variable [ReflectionAPI] [MirrorOK]

omit [TieSym] [KitSym] [TieSymOK] in
lemma reflectedConn {x : StateField} (hx : FinSupp x) (r : Reflection) (p : ESU) :
    toFn (projectConn (reflectState r x)) p =
      viaConnMat r p.2 *ᵥ toFn (projectConn x) (r.map p) := by
  rw [← MatOp.mul_ap_finSupp hx, RawBasic.conn_reflect, MatOp.mul_ap_finSupp hx]
  apply congrFun
  apply (MirrorOK.conn.rep r (repConn hx)).toFn_eq
  have hc : Continuous (viaConnMat r) :=
    (ReflectionAPI.swing (ReflectionAPI.viaConn_unit r)).smooth.continuous
  exact (hc.comp continuous_snd).matrix_mulVec
    ((continuous_toFn (fitsConn hx 3)).comp (ReflectionAPI.map_smooth r).continuous)

lemma wall_listen {x} (hx : FinSupp x) (y : ESU) (e : Mat 4 4) (n : V 4) :
    listen y (turnSolder y.2 e) (turnLeg y.2 n) x =
      -listen (Reflection.wall.map y) e n (reflectState .wall x) := by
  change _ ⬝ᵥ toFn (projectConn x) y = -(_ ⬝ᵥ toFn (projectConn _) _)
  rw [reflectedConn hx, ReflectionAPI.map_inv, TieSymOK.jLow_turn e n .wall,
    connSign, neg_one_smul, neg_dotProduct]
  have hadj : (viaConnMat .wall y.2)ᵀ = viaConnMat .wall (Reflection.wall.map y).2 := by
    have ha := MirrorOK.conn.fiber_adj .wall y.2
    refine Eq.trans ?_ ha
    ext i j
    exact (MirrorOK.conn.fiber_bar .wall y.2 j i).symm
  rw [← hadj, dotProduct_mulVec, vecMul_transpose]

variable [CutAPI]

lemma wall_current (hk : 1 ≤ k) (y e n) :
    rayCurrent k y (turnSolder y.2 e) (turnLeg y.2 n) =
      -reflectState .wall (rayCurrent k (Reflection.wall.map y) e n) := by
  funext i
  have r := MatOp.pair_finSupp (.unit i) (reflectState .wall)
  rw [MirrorOK.state.dag] at r
  have h := cut_laws hk
  rw [← pair_unit_left (rayCurrent k y _ _) i, ← pair_unit_left (-_) i, pair_neg_right, ← r,
    pair_current hk, pair_current hk, wall_listen (h.finite.ap _),
    map_neg, ← (MirrorOK.state.rowFin _).mul_ap, ← h.mirror, h.rowFin.mul_ap]

omit [Period] in
theorem provideCurrent : RayCurrentAPI where
  finite hk := finite_current hk
  range hk y e n := (test_current hk y e n).1
  test hk y e n := (test_current hk y e n).2
  bar hk := bar_current hk
  wall_test y e n _ hx := wall_listen hx y e n
  wall hk := wall_current hk

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Glazier.provideCurrent

end

/-!
## Freezing an annular operator

We compare applying an operator to a chart kernel with multiplying
its symbol by the principal symbol **at the source**, the choice
needed in the Xflat algebraic cancellations.
For such a comparison, in addition to the annular kernel criterion
(`Snap`), all we need is bounded frequency support and axial estimates.
See ADS Xray: act straight on the kernel slices to account for
operator composition before taking ray integrals.

* `applyTo` and `imprint` compare the actual and frozen applications.
  Both are represented as integrals on the chart cube `cube`. For
  the former this is a pullback, for the latter an exact finite
  Fourier convolution.
* In `Stamp` we assume the annular criterion (at all depths). The
  two integrals differ in just one kernel (`pan` vs. `pan₀`); both
  have isotropic rapid decay, but their difference also gains a
  distance factor by the criterion's torus estimate.
  We also record the direct estimate at a point (`Stamp.source`).
* `Duet` handles differences between two backgrounds. We integrate
  the axial estimate for the other factor, coming from `Bench.spray`,
  against such an isotropic kernel at scale 1/k. We can absorb the
  resulting displacement into the majorant (`Moor.peak`). Thus
  `Duet.freeze` contains both the error in freezing and its variation,
  with the crucial gain, at any target point.
-/

section

open MeasureTheory

variable {I J : Type} [Fintype I] [Fintype J]

abbrev cube : Set (V 4) := Metric.closedBall 0 (1/2)

/-! ### Ordinary Fourier convolution on the chart torus -/

lemma cube_int {E : Type} [NormedAddCommGroup E] {f : V 4 → E} (h : Continuous f) :
    Integrable f (volume.restrict cube) :=
  h.continuousOn.integrableOn_compact (isCompact_closedBall ..)

private lemma integral_osc_osc (p q : Λ 4) (X Y : V 4) :
    ∫ Z in cube, osc p (X-Z) * osc q (Z-Y) =
      osc p X * osc q (-Y) * unit q p := by
  have h : TPer (fun Z => osc (-p) Z * osc q Z) := by
    intro Z l
    dsimp only
    rw [tper_osc (-p) Z l, tper_osc q Z l]
  have split Z : osc p (X-Z) * osc q (Z-Y) =
      osc p X * osc q (-Y) * (osc (-p) Z * osc q Z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, osc_at_add, osc_at_add, osc_at_neg]
    ring
  simp_rw [split]
  rw [integral_const_mul, h.integral_closedBall,
    ← analyze_eq (integrable_tvol (continuous_osc q)), analyze_osc]

lemma vibrate_convolve {W : V 4 → Matrix J I ℂ} {A : V 4 → I → ℂ}
    (hw : BFreq W) (ha : BFreq A) (X Y : V 4) :
    ∫ Z in cube, vibrate (X-Z) W *ᵥ vibrate (Z-Y) A =
      vibrate (X-Y) (fun η => W η *ᵥ A η) := by
  classical
  obtain ⟨r,hw,ha⟩ : ∃ r, Edge W r ∧ Edge A r :=
    hw.elim fun s hs => ha.elim fun t ht =>
      ⟨max s t, fun η h => hs _ ((le_max_left ..).trans_lt h),
        fun η h => ht _ ((le_max_right ..).trans_lt h)⟩
  have edge : Edge (fun η => W η *ᵥ A η) r :=
    fun η h => by dsimp only; rw [ha _ h, mulVec_zero]
  simp_rw [hw.vibrate, ha.vibrate, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, smul_smul]
  have int p q := cube_int
    ((((continuous_osc p).comp ((continuous_const (y := X)).sub continuous_id)).mul
      ((continuous_osc q).comp (continuous_id.sub (continuous_const (y := Y))))).smul
      (continuous_const (y := W (freq p) *ᵥ A (freq q))))
  rw [integral_finsetSum, edge.vibrate]
  swap; · exact fun p _ => integrable_finsetSum _ fun q _ => int p q
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum]
  swap; · exact fun q _ => int p q
  simp_rw [integral_smul_const, integral_osc_osc]
  rw [Finset.sum_eq_single_of_mem p hp]
  · rw [unit_self, mul_one, ← osc_at_add]
    rfl
  · intro q _ hqp
    rw [unit_apply, ite_eq_right hqp.symm, mul_zero, zero_smul]

section
variable [Period] [BaseAPI] [LocalGeoAPI]

lemma through_curtain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Tile) {f : ESU → V 4 → E} (h : Per f) :
    ∫ z, s.curtain z • f z (s.chart.focus z) ∂cylVol =
      ∫ Z in cube, (meshCap Z * s.chart.half Z) • f (s.chart.pt Z) Z := by
  let Q : Set (V 4) := {Z | ‖Z‖ ≤ 0.25}
  have qm : MeasurableSet Q := measurableSet_le continuous_norm.measurable measurable_const
  have qi (Z) (h : Z ∈ Q) : ‖Z‖ ≤ 25/64 := le_trans h (by norm_num)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {z | s.chart.valid z ∧ s.chart.focus z ∈ Q}), s.chart.integral_pt qm qi]
  swap
  · exact fun _ hz => by rw [s.curtain_zero hz, zero_smul]
  have sub : Q ⊆ cube :=
    fun Z hZ => by rw [Metric.mem_closedBall, dist_zero_right]; exact le_trans hZ (by norm_num)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_closedBall sub]
  · refine setIntegral_congr_fun qm fun Z hZ => ?_
    rw [s.per_curtain.wrap, s.chart.per_focus.wrap, h.wrap,
      s.curtain_eq (s.chart.valid_pt _), s.chart.focus_pt (qi Z hZ), smul_smul]
    congr 1
    unfold Tile.trim
    field_simp [ne_of_gt (s.chart.half_pos Z)]
  · intro Z hZ
    have hz : 1/4 ≤ ‖Z‖ := le_trans (by norm_num) (show 0.25 ≤ ‖Z‖ from (not_le.mp hZ.2).le)
    rw [meshCap_eq_zero hz, zero_mul, zero_smul]

lemma per_round {E : Type} {f : ESU → E} (h : Per f) {x : ESU} {c : Patch}
    (hx : OnDeck c x) :
    f (c.pt (c.focus x)) = f x := by
  rw [← h.wrap, cdist_zero_iff.mp hx.round, h.wrap]

end

section
variable [Period] [LocalGeoAPI] {A : V 4 → I → ℂ}

lemma varnish_continuous (ha : BFreq A) (s : Tile) (y : ESU) :
    Continuous (fun x => varnish s x y A) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : OnDeck s.chart x
  · exact (s.cm_curtain.continuous.continuousAt.mul continuousAt_const).smul
      (ha.cd.continuous.continuousAt.comp (hx.cont.sub continuousAt_const))
  exact continuousAt_const.congr <| (OnDeck.off hx).mono fun _ hz =>
    (varnish_off hz y A).symm

lemma varnish_per (s : Tile) (y : ESU) (A : V 4 → I → ℂ) :
    Per (fun x => varnish s x y A) := by
  intro x
  simp only [varnish, weight, drift, s.per_curtain x, s.chart.per_focus x]

end

/-! ### Anchoring arbitrary evaluations to the chart

For the envelope estimate on the chart even with target x outside the
chart, we use a nearest point to x among the working cube. Inside,
we use x itself, also a nearest point in periodic distance.
-/

section
variable [Request] [Design] [Scene]

structure Moor (t : Site) (x : Hy ESU) where
  X : Hy (V 4)
  small : Ev (‖X‖ ≤ 0.25)
  anchor : Ev (∀ Z, ‖Z‖ ≤ 0.25 → cdist x (t.chart.pt X) ≤ cdist x (t.chart.pt Z))
  inside : Ev (OnDeck t.chart x → X = t.chart.focus x)

section
variable [LocalGeoAPI]

lemma moor (t : Site) (x : Hy ESU) : Nonempty (Moor t x) := by
  have h : Ev (∃ X, ‖X‖ ≤ 0.25 ∧
      (∀ Z, ‖Z‖ ≤ 0.25 → cdist x (t.chart.pt X) ≤ cdist x (t.chart.pt Z)) ∧
      (OnDeck t.chart x → X = t.chart.focus x)) := by
    apply Ev.of_forall
    by_cases hx : OnDeck t.chart x
    · refine ⟨_, hx.norm_le, fun Z _ => ?_, fun _ => rfl⟩
      rw [cdist_comm, hx.round]
      exact cdist_nonneg ..
    have k : IsCompact {X : V 4 | ‖X‖ ≤ 0.25} := by
      simpa [Metric.closedBall] using isCompact_closedBall (0 : V 4) 0.25
    have hc : Continuous (fun Z => cdist x (t.chart.pt Z)) :=
      continuous_cdist.comp (continuous_const.prodMk t.chart.cd_pt.continuous)
    obtain ⟨X,hX,hmin⟩ := k.exists_isMinOn ⟨0, by norm_num⟩ hc.continuousOn
    exact ⟨X,hX,fun _ h => hmin h, fun h => (hx h).elim⟩
  obtain ⟨X, hX⟩ := ev_exists.mp h
  simp only [ev_and] at hX
  exact ⟨⟨X,hX.1,hX.2.1,hX.2.2⟩⟩

lemma Site.chart_dist (t : Site) {X Z : Hy (V 4)}
    (hx : Ev (‖X‖ ≤ 0.25)) (hz : Ev (‖Z‖ ≤ 0.25)) :
    cdist (t.chart.pt X) (t.chart.pt Z) ≐ ‖X-Z‖ := by
  have hd := deck_dist (hx.mono fun h => OnDeck.pt (c := t.chart) h)
    (hz.mono fun h => OnDeck.pt h)
  have e : Ev (‖t.chart.focus (t.chart.pt X) - t.chart.focus (t.chart.pt Z)‖ = ‖X-Z‖) := by
    filter_upwards [hx,hz] with i h h'
    rw [t.chart.focus_pt (h.trans (by norm_num)), t.chart.focus_pt (h'.trans (by norm_num))]
  ugrow [hd,e]

namespace Moor

variable {t : Site} {x : Hy ESU} (m : Moor t x)

def gap : Hy ℝ := cdist x (t.chart.pt m.X)

lemma gap_nonneg : Ev (0 ≤ m.gap) := .of_forall (cdist_nonneg ..)

lemma inside_eq (hx : Ev (OnDeck t.chart x)) :
    Ev (m.X = t.chart.focus x ∧ m.gap = 0) := by
  unfold gap
  filter_upwards [hx, m.inside] with i h h'
  rw [h' h, cdist_comm, h.round]; exact ⟨rfl,rfl⟩

/-- Dimensionless displacement for rapid decay, including distance off the cube. -/
def layer (Z : Hy (V 4)) : Hy ℝ := 1 + t.k*(m.gap + ‖m.X-Z‖)

lemma layer_parts (Z : Hy (V 4)) :
    (t.k*m.gap ≲ m.layer Z) ∧ (t.k*‖m.X-Z‖ ≲ m.layer Z) ∧ Ev (1 ≤ m.layer Z) := by
  unfold layer
  refine ⟨?_, ?_, ?_⟩ <;> ugrow [t.pos, m.gap_nonneg]

lemma layer_one (Z : Hy (V 4)) : Ev (1 ≤ m.layer Z) := (m.layer_parts Z).2.2

lemma cube_dist {Z : Hy (V 4)} (hz : Ev (‖Z‖ ≤ 0.25)) :
    m.gap + ‖m.X-Z‖ ≐ cdist x (t.chart.pt Z) := by
  have hmin : Ev (m.gap ≤ cdist x (t.chart.pt Z)) :=
    (m.anchor.and hz).mono fun h => h.1 _ h.2
  have h := t.chart_dist m.small hz
  have a : Ev (cdist (t.chart.pt m.X) (t.chart.pt Z) ≤ m.gap + cdist x (t.chart.pt Z)) :=
    .of_forall <| by intro; unfold gap; rw [cdist_comm x]; exact cdist_triangle ..
  have b : Ev (cdist x (t.chart.pt Z) ≤ m.gap + cdist (t.chart.pt m.X) (t.chart.pt Z)) :=
    .of_forall (cdist_triangle ..)
  have n : Ev (0 ≤ cdist (t.chart.pt m.X) (t.chart.pt Z)) := .of_forall (cdist_nonneg ..)
  ugrow [a,b,n,hmin,h,m.gap_nonneg]

lemma layer_Y : m.layer t.Y ≐ t.k * t.D x := by
  have h := m.cube_dist (t.cube.mono fun h => h.trans (by norm_num))
  have e : Ev (cdist x (t.chart.pt t.Y) = cdist x t.y) :=
    t.deck.mono fun h => cdist_right h.round _
  have n : Ev (0 ≤ cdist x t.y) := .of_forall (cdist_nonneg ..)
  unfold layer Site.D
  ugrow [h,e,n,m.gap_nonneg,t.pos]

lemma layer_eq (hx : Ev (OnDeck t.chart x)) (Z : Hy (V 4)) :
    Ev (m.layer Z = 1 + t.k * ‖t.chart.focus x - Z‖) := by
  unfold layer
  filter_upwards [m.inside_eq hx] with i e
  rw [e.1,e.2,zero_add]

lemma layer_sub (Z Z' : Hy (V 4)) :
    m.layer Z' ≲ m.layer Z * (1 + t.k*‖Z-Z'‖) := by
  have h : Ev (‖m.X-Z'‖ ≤ ‖m.X-Z‖ + ‖Z-Z'‖) :=
    .of_forall (by intro; simpa only [dist_eq_norm] using dist_triangle m.X Z Z')
  unfold layer
  ugrow [h,m.gap_nonneg,t.pos]

omit [LocalGeoAPI] in
lemma slit :
    t.slit x ≲ t.axis ⬝ᵥ (m.X-t.Y) := by
  have h : Ev (t.slit x ≤ |t.axis ⬝ᵥ (m.X-t.Y)|) := by
    filter_upwards [t.slit_spec x, m.inside] with i h h'
    by_cases hx : OnDeck t.chart x
    · rw [h' hx]
      exact h.2.1
    rw [h.2.2 hx]
    exact abs_nonneg _
  ugrow [h,t.slit_nonneg x]

/-- Absorbing displacements into the majorant. -/
lemma peak (j : ℕ) (Z : Hy (V 4)) :
    t.scope.peak j (Z-t.Y) ≲ t.k * t.H j x * m.layer Z ^ (j+3) := by
  have hd := m.layer_Y.2.trans (m.layer_sub Z t.Y)
  have hr : 1 ≲ m.layer Z := by ugrow [m.layer_one Z]
  apply t.peak_of j hd
  apply t.wall_of hr hd
  have h : Ev (t.axis ⬝ᵥ (m.X-t.Y) = t.axis ⬝ᵥ (m.X-Z) + t.axis ⬝ᵥ (Z-t.Y)) :=
    .of_forall (by intro; rw [← dotProduct_add, sub_add_sub_cancel])
  have g : t.k * (t.axis ⬝ᵥ (m.X-Z)) ≲ m.layer Z := by
    have ha : ‖t.axis‖ ≲ 1 := t.scope.unit.1
    ugrow [Deck.dot t.axis (m.X-Z), ha, (m.layer_parts Z).2.1]
  ugrow [m.slit,g,h,hr,t.pos]

end Moor
end
end

/-! ### Comparing operators -/

section
variable [Period]

/-- Symbol carried to the chart, frozen at the source. -/
def cameo (s : Tile) (y : ESU) (W : FSym I J) (η : V 4) : Matrix J I ℂ :=
  let Y := s.chart.focus y
  W (s.chart.pt Y) (pitch s Y η)

omit [Period] in
lemma BFreq.by_pitch [LocalGeoAPI] (s : Tile) (Y : V 4)
    {F : Type} [Zero F] {A : V 4 → F} (h : BFreq A) :
    BFreq (fun η => A (pitch s Y η)) := by
  obtain ⟨r,hr⟩ := h
  let L := s.chart.cot Y
  let F := L.mulVecLin.toContinuousLinearMap
  refine ⟨‖F‖ * r, fun η hη => hr (pitch s Y η) ?_⟩
  by_contra! hn
  have e : F (pitch s Y η) = η :=
    show s.chart.cot Y *ᵥ _ = _ from by
      rw [pitch, mulVec_mulVec, s.chart.cot_freq, one_mulVec]
  exact hη.not_ge (calc ‖η‖ = ‖F (pitch s Y η)‖ := congrArg norm e.symm
    _ ≤ ‖F‖ * ‖pitch s Y η‖ := F.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (norm_nonneg _))

omit [Fintype I] [Fintype J] in
lemma cameo_freq [LocalGeoAPI] (s : Tile) (y : ESU)
    {W : FSym I J} (h : ∀ v, BFreq (W v)) :
    BFreq (cameo s y W) :=
  (h _).by_pitch _ _

variable (s : Tile) (y x : ESU)

/-- Apply the spectral matrix to the localized chart kernel. -/
def applyTo (O : COp I J) (A : V 4 → I → ℂ) :=
  toFn (O (coeff fun z => varnish s z y A)) x

/-- Frozen application. -/
def imprint (W : FSym I J) (A : V 4 → I → ℂ) :=
  varnish s x y (fun η => cameo s y W η *ᵥ A η)

/-- The matrix kernels that will be integrated on the chart, actual... -/
def pan (O : COp I J) (Z : V 4) :=
  (meshCap Z * s.chart.half Z) • kernel .cyl O x (s.chart.pt Z)

/-- ...and frozen. -/
def pan₀ (W : FSym I J) (Z : V 4) :=
  s.curtain x • vibrate (s.chart.focus x - Z) (cameo s y W)

/-- The factor carrying the source. -/
def delta (A : V 4 → I → ℂ) (Z : V 4) :=
  s.curtain y • vibrate (Z - s.chart.focus y) A

lemma pan_sub (O P : COp I J) (Z : V 4) :
    pan s x O Z - pan s x P Z = pan s x (O - P) Z := by
  rw [pan, pan, pan, kernel_sub, ← smul_sub]
  rfl

variable [LocalGeoAPI]

lemma pan₀_sub {W W' : FSym I J} (h : ∀ v, BFreq (W v)) (g : ∀ v, BFreq (W' v)) (Z : V 4) :
    pan₀ s y x W Z - pan₀ s y x W' Z = pan₀ s y x (W - W') Z := by
  rw [pan₀, pan₀, pan₀, ← smul_sub, ← vibrate_sub (cameo_freq s y h) (cameo_freq s y g)]
  rfl

variable {A : V 4 → I → ℂ}

lemma imprint_int {W : FSym I J} (hw : ∀ v, BFreq (W v)) (ha : BFreq A) :
    imprint s y x W A = ∫ Z in cube, pan₀ s y x W Z *ᵥ delta s y A Z := by
  simp only [pan₀, delta, imprint, varnish, drift, weight, smul_mulVec, mulVec_smul,
    smul_smul, integral_smul, vibrate_convolve (cameo_freq s y hw) ha]
  rw [mul_comm]

lemma pan₀_cont {W : FSym I J} (hw : ∀ v, BFreq (W v)) :
    Continuous (pan₀ s y x W) :=
  (continuous_const (y := s.curtain x)).smul
    ((cameo_freq s y hw).cd.continuous.comp (continuous_const.sub continuous_id))

omit [LocalGeoAPI] in
lemma delta_cont (ha : BFreq A) : Continuous (delta s y A) :=
  (continuous_const (y := s.curtain y)).smul
    (ha.cd.continuous.comp (continuous_id.sub continuous_const))

variable {O : COp I J}

lemma pan_cont (ho : RegularKernel .cyl O) : Continuous (pan s x O) :=
  (contDiff_meshCap.continuous.mul s.chart.contDiff_half.continuous).smul
    (ho.cont.comp (continuous_const.prodMk s.chart.cd_pt.continuous))

variable [BaseAPI] [KernelAPI]

lemma applyTo_int (ho : RegularKernel .cyl O) (ha : BFreq A) :
    applyTo s y x O A = ∫ Z in cube, pan s x O Z *ᵥ delta s y A Z := by
  have hr : CRep _ (fun z => varnish s z y A) :=
    ⟨varnish_per s y A, memLp_cylVol (varnish_continuous ha s y), rfl⟩
  have e : toFn (O (coeff fun z => varnish s z y A)) x =
      ∫ z, kernel .cyl O x z *ᵥ varnish s z y A ∂cylVol :=
    ho.eval_rep hr x
  have h : Per (fun z Z => kernel .cyl O x z *ᵥ delta s y A Z) := by
    intro z
    funext Z
    dsimp only
    rw [(kernel_per .cyl O).2 x z]
  rw [applyTo, e]
  simp only [pan, smul_mulVec]
  simpa only [delta, varnish, weight, drift, mulVec_smul, smul_smul]
    using through_curtain s h

lemma applyTo_sub_int (ho : RegularKernel .cyl O)
    {W : FSym I J} (hw : ∀ v, BFreq (W v)) (ha : BFreq A) :
    applyTo s y x O A - imprint s y x W A =
      ∫ Z in cube, (pan s x O Z - pan₀ s y x W Z) *ᵥ delta s y A Z := by
  rw [applyTo_int s y x ho ha, imprint_int s y x hw ha]
  simp_rw [sub_mulVec]
  rw [integral_sub]
  · exact cube_int ((pan_cont s x ho).matrix_mulVec (delta_cont s y ha))
  · exact cube_int ((pan₀_cont s y x hw).matrix_mulVec (delta_cont s y ha))

end

/-! ### Tails at arbitrary chart displacements

Even if the point of integration is outside the working cube,
we can realize its displacement (modulo the lattice) using
points within the cube. The tail estimate on frozen chart kernels
then follows from the approximation in the annular calculus.
-/

lemma vibrate_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : V 4 → E) (v : V 4) (l : Λ 4) :
    vibrate (v + grid l) A = vibrate v A := by simp [vibrate, osc_at_add]

private lemma intoCube_layer [LocalGeoAPI] (v : V 4) (h : ‖v‖ ≤ 0.75) :
    ‖v‖ ≤ 3 * ‖intoCube v‖ := by
  by_cases hc : ‖intoCube v‖ < 0.25
  swap; · linarith only [h,not_lt.mp hc]
  obtain ⟨l,he⟩ := intoCube_shift v
  have hlt : ‖grid l‖ < 1 := by
    rw [show grid l = intoCube v - v by rw [he]; abel]
    exact lt_of_le_of_lt (norm_sub_le ..) (by linarith only [hc,h])
  have hz : grid l = 0 := by
    funext i
    have hu : |(l i : ℝ)| < 1 := lt_of_le_of_lt (norm_le_pi_norm (grid l) i) hlt
    have hu' : |l i| < 1 := by exact_mod_cast hu
    show (l i : ℝ) = 0
    exact_mod_cast (show l i = 0 by rw [abs_lt] at hu'; omega)
  rw [he,hz,add_zero]
  exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)

variable [Request] [Design] [Scene]

/-- Annular kernel criterion with symbol in actual frame frequencies.
Also asks bounded frequency support. -/
structure Stamp (k B : Hy ℝ) (O : Hy (COp I J)) (W : Hy (FSym I J)) : Prop where
  snap (j : ℕ) : Snap .cyl loss B k 1 j 1 O (fun v ξ => W v (k • ξ))
  edge : Ev (∀ v, BFreq (W v))

namespace Stamp

variable {t : Site} {x : Hy ESU} {k B : Hy ℝ}
    {O : Hy (COp I J)} {W : Hy (FSym I J)}

lemma regular (h : Stamp k B O W) : Ev (RegularKernel .cyl O) :=
  (h.snap 0).swift.reg

lemma swift (h : Stamp k B O W) (j : ℕ) (x z : Hy ESU) :
    ‖kernel .cyl O x z‖ ≲[loss] B * k^4 / (1 + k * cdist x z)^j :=
  (h.snap j).swift.bound x z

lemma cameo_cube [SnapAPI] (h : Stamp t.k B O W)
    (j : ℕ) {X Z : Hy (V 4)} (hx : Ev (‖X‖ ≤ 0.25)) (hz : Ev (‖Z‖ ≤ 0.25)) :
    ‖(t.chart.half X * t.chart.half Z) • kernel .cyl O (t.chart.pt X) (t.chart.pt Z) -
      vibrate (X-Z) (cameo t.s t.y W)‖ ≲[loss]
      B * (t.k⁻¹ + ‖X-t.Y‖) * t.k^4 / (1 + t.k * ‖X-Z‖)^j := by
  have g := (h.snap (j+64)).torus (.one t.one_le) t.chart X t.Y Z
    (hx.mono fun h => h.trans (by norm_num)) (t.cube.mono fun h => h.trans (by norm_num))
    (hz.mono fun h => h.trans (by norm_num))
  simp only [one_div, one_mul] at g
  refine (Budget.Bound.norm_ev_eq ?_).trans g
  filter_upwards [t.pos] with i hi
  simp only [chartKernel, Page.chartSym, mulVec_smul, smul_smul, mul_inv_cancel₀ hi.ne', one_smul]
  rfl

omit [Request] [Design] [Scene] in
private lemma pass_tail {A B C R R' : Hy ℝ} {j : ℕ} {b : Budget}
    (h : A ≲[b] B / R^j) (hc : B ≲[b] C)
    (hR : R' ≲ R) (hpos : Ev (1 ≤ R')) : A ≲[b] C / R'^j := by
  have h1 : 1 ≲ R' := by ugrow [hpos]
  have hj : 1 ≲ R'^j := by simpa only [one_pow] using h1.pow j
  refine h.trans ?_
  ugrow [hj, hR.pow j, hc]

variable [LocalGeoAPI]

section
variable [SnapAPI]

lemma cameo_tail_cube (h : Stamp t.k B O W)
    (j : ℕ) {X Z : Hy (V 4)} (hx : Ev (‖X‖ ≤ 0.25)) (hz : Ev (‖Z‖ ≤ 0.25)) :
    ‖vibrate (X-Z) (cameo t.s t.y W)‖ ≲[loss]
      B * t.k^4 / (1 + t.k * ‖X-Z‖)^j := by
  have f := h.cameo_cube j hx hz
  have hR : 1 + t.k * ‖X-Z‖ ≲ 1 + t.k * cdist (t.chart.pt X) (t.chart.pt Z) := by
    have hn : Ev (0 ≤ cdist (t.chart.pt X) (t.chart.pt Z)) := .of_forall (cdist_nonneg ..)
    ugrow [hn,t.pos,t.chart_dist hx hz]
  have g := pass_tail (h.swift j _ _) .rfl hR (by ugrow [t.pos])
  have hx' : ‖X‖ ≲ 1 := by ugrow [hx]
  have hz' : ‖Z‖ ≲ 1 := by ugrow [hz]
  have hcost : t.k⁻¹ + ‖X-t.Y‖ ≲ 1 := by vgrow [t.one_le,hx',t.bounded]
  vgrow! [f,hcost,g,Deck.half t.chart hx', Deck.half t.chart hz']

lemma cameo_tail (h : Stamp t.k B O W)
    (j : ℕ) {v : Hy (V 4)} (hv : Ev (‖v‖ ≤ 0.75)) :
    ‖vibrate v (cameo t.s t.y W)‖ ≲[loss] B * t.k^4 / (1 + t.k * ‖v‖)^j := by
  let X : Hy (V 4) := (2 : ℝ)⁻¹ • intoCube v
  have hx : Ev (‖X‖ ≤ 0.25) := .of_forall <| by
    intro
    unfold X
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    linarith only [norm_intoCube v]
  have hz : Ev (‖-X‖ ≤ 0.25) := by simpa only [norm_neg]
  have e : Ev (X - -X = intoCube v) :=
    .of_forall (by intro; unfold X; rw [sub_neg_eq_add, ← add_smul]; norm_num)
  have et : Ev (‖v‖ ≤ 3 * ‖X - -X‖) := by
    filter_upwards [hv,e] with i hv e
    rw [e]; exact intoCube_layer v hv
  refine pass_tail ((Budget.Bound.norm_ev_eq ?_).trans (h.cameo_tail_cube j hx hz)) .rfl
    (by ugrow [et,t.pos]) (by ugrow [t.pos])
  filter_upwards [e] with i e
  obtain ⟨l,hl⟩ := intoCube_shift v
  rw [e,hl,vibrate_shift]

end

/-! ### Decay and error in the chart integral -/

lemma pan_tail (h : Stamp t.k B O W) (j : ℕ) (m : Moor t x) (Z : Hy (V 4)) :
    ‖pan t.s x O Z‖ ≲[loss] B * t.k^4 / m.layer Z ^ j := by
  by_cases hz : Ev (‖Z‖ ≤ 0.25)
  swap
  · have z : Ev (pan t.s x O Z = 0) := by
      filter_upwards [ev_not.mpr hz] with i hz
      have hl := le_trans (by norm_num : (1 : ℝ)/4 ≤ 0.25) (not_le.mp hz).le
      rw [pan, meshCap_eq_zero hl, zero_mul, zero_smul]
    vgrow [z]
  have hr : m.layer Z ≲ 1 + t.k * cdist x (t.chart.pt Z) := by
    have hn : Ev (0 ≤ cdist x (t.chart.pt Z)) := .of_forall (cdist_nonneg ..)
    unfold Moor.layer
    ugrow [hn,t.pos,m.cube_dist hz]
  have g := pass_tail (h.swift j _ _) .rfl hr (m.layer_one Z)
  have hz' : ‖Z‖ ≲ 1 := by ugrow [hz]
  have hm := (smooth_jet_of_bound loss contDiff_meshCap hz').val
  unfold pan
  vgrow [g,hm,Deck.half t.chart hz']

variable [SnapAPI]

lemma pan₀_tail (h : Stamp t.k B O W) (j : ℕ) (m : Moor t x)
    {Z : Hy (V 4)} (hz : Ev (‖Z‖ ≤ 1/2)) :
    ‖pan₀ t.s t.y x W Z‖ ≲[loss] B * t.k^4 / m.layer Z ^ j := by
  by_cases hx : Ev (OnDeck t.chart x)
  swap
  · have z : Ev (pan₀ t.s t.y x W Z = 0) := by
      filter_upwards [ev_not.mpr hx] with i hx
      rw [pan₀,t.s.curtain_zero hx,zero_smul]
    vgrow [z]
  have hv : Ev (‖t.chart.focus x - Z‖ ≤ 0.75) := by
    filter_upwards [hx,hz] with i hx hz
    exact (norm_sub_le ..).trans ((add_le_add hx.norm_le hz).trans (by norm_num))
  have g := pass_tail (h.cameo_tail j hv) .rfl (.of_ev_eq (m.layer_eq hx Z)) (m.layer_one Z)
  unfold pan₀
  vgrow [g,t.curtain x]

omit [SnapAPI] in
private lemma core_region (m : Moor t x) {Z : Hy (V 4)}
    (h : t.D x * m.layer Z ≺ 1) :
    Ev (OnDeck t.chart x ∧ ‖t.chart.focus x‖ ≤ 0.12) ∧ Ev (‖Z‖ ≤ 1/6) ∧
    (t.k⁻¹ + ‖t.chart.focus x - t.Y‖ ≲ t.D x) := by
  have hd : t.D x ≺ 1 := by ugrow [h,m.layer_one Z]
  have hxy : cdist t.y x ≺ 1 := by
    have hc : Ev (0 ≤ cdist x t.y ∧ cdist x t.y = cdist t.y x) :=
      .of_forall ⟨cdist_nonneg .., cdist_comm ..⟩
    unfold Site.D at hd
    ugrow [hd,t.pos,hc]
  have hc := deck_near (by norm_num : (0.1:ℝ) < 0.12) (by norm_num) t.in_cube hxy
  have hx : Ev (OnDeck t.chart x) := hc.mono fun g => ⟨g.1,g.2.trans (by norm_num)⟩
  refine ⟨hx.and (hc.mono fun g => g.2), ?_, ?_⟩
  · have hp : ‖t.chart.focus x - Z‖ ≺ 1 := by
      ugrow [h,m.layer_eq hx Z,t.floorD x,t.pos]
    have hp' : Ev (‖t.chart.focus x - Z‖ ≤ 0.03) := by ugrow [hp]
    filter_upwards [hc,hp'] with i hx hv
    exact (norm_le_norm_add_norm_sub (t.chart.focus x) Z).trans
      ((add_le_add hx.2 hv).trans (by norm_num))
  · ugrow [m.layer_eq hx t.Y,m.layer_Y,t.pos]

variable [BaseAPI] [KernelAPI]

lemma pan_err (h : Stamp t.k B O W) (j : ℕ) (m : Moor t x)
    {Z : Hy (V 4)} (hz : Ev (‖Z‖ ≤ 1/2)) :
    ‖pan t.s x O Z - pan₀ t.s t.y x W Z‖ ≲[loss]
      B * t.D x * t.k^4 / m.layer Z ^ j := by
  by_cases hfar : 1 ≲ t.D x * m.layer Z
  · have g := (h.pan_tail (j+1) m Z).norm_sub (h.pan₀_tail (j+1) m hz)
    simp only [pow_succ] at g
    refine g.trans ?_
    ugrow [hfar]
  obtain ⟨hc,hz',hd⟩ := core_region m hfar
  let X : Hy (V 4) := t.chart.focus x
  have hx := hc.mono fun h => h.1
  have hx' : Ev (‖X‖ ≤ 0.25) := hx.mono fun h => h.norm_le
  have g := h.cameo_cube j hx' (hz'.mono fun h => h.trans (by norm_num))
  have e : Ev ((t.chart.half X * t.chart.half Z) • kernel .cyl O (t.chart.pt X) (t.chart.pt Z) -
      vibrate (X-Z) (cameo t.s t.y W) =
        t.chart.half X • (pan t.s x O Z - pan₀ t.s t.y x W Z)) := by
    unfold X
    filter_upwards [hc,hz'] with i h hz
    have per : Per (kernel .cyl O) := (kernel_per .cyl O).1
    rw [per_round per h.1, pan, meshCap_eq_one hz, one_mul,
      pan₀, t.s.curtain_eq h.1.valid, Tile.trim, meshCap_eq_one (h.2.trans (by norm_num)),
      one_mul, smul_sub, smul_smul, smul_smul,
      mul_inv_cancel₀ (t.chart.half_pos _).ne', one_smul]
  have hg := pass_tail g .rfl (.of_ev_eq (m.layer_eq hx Z)) (m.layer_one Z)
  have hh := Deck.half t.chart (show ‖X‖ ≲ 1 by ugrow [hx'])
  vgrow [hh,e,hg,hd]

omit [SnapAPI] [BaseAPI] [KernelAPI] in
private lemma peak_zero (m : Moor t x) (j : ℕ) :
    t.k^4 / m.layer t.Y ^ (j+3) ≲ t.k * t.H j x := by
  have h := m.peak j t.Y
  simp only [Scope.peak, sub_self, norm_zero, dotProduct_zero, abs_zero, mul_zero, add_zero,
    one_pow, mul_one, div_one] at h
  ugrow [h]

/-- Freeze directly at the source point. -/
lemma source (h : Stamp t.k B O W) (j : ℕ) (x : Hy ESU) :
    (‖kernel .cyl O x t.y‖ ≲[loss] B * t.k * t.H j x) ∧
    (‖kernel .cyl O x t.y - varnish t.s x t.y (cameo t.s t.y W)‖ ≲[loss]
      B * t.D x * t.k * t.H j x) := by
  have e : Ev (kernel .cyl O x t.y = t.s.curtain t.y • pan t.s x O t.Y) := by
    unfold Site.Y
    filter_upwards [t.deck,t.in_cube] with i hy hc
    have per : Per (kernel .cyl O x) := (kernel_per .cyl O).2 x
    rw [pan, per_round per hy, t.s.curtain_eq hy.valid, Tile.trim,
      meshCap_eq_one (hc.2.trans (by norm_num)), one_mul, one_mul, smul_smul,
      inv_mul_cancel₀ (t.chart.half_pos _).ne', one_smul]
  obtain ⟨m⟩ := moor t x
  have peak := peak_zero m j
  have cy := t.curtain t.y
  constructor
  · vgrow [peak,cy,e,h.pan_tail (j+3) m t.Y]
  · have d : Ev (kernel .cyl O x t.y - varnish t.s x t.y (cameo t.s t.y W) =
          t.s.curtain t.y • (pan t.s x O t.Y - pan₀ t.s t.y x W t.Y)) := by
      filter_upwards [e] with i hi
      rw [hi, smul_sub, pan₀, varnish, weight, smul_smul, mul_comm]; rfl
    have hz : Ev (‖t.Y‖ ≤ 1/2) := t.cube.mono fun h => h.trans (by norm_num)
    vgrow [peak,cy,d,h.pan_err (j+3) m hz]

end Stamp

/-! ### Integrating the envelopes -/

section
omit [Request] [Design] [Scene]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def tail (v : V 4) := ((1 + ‖v‖)^5)⁻¹

private lemma tail_int : Integrable tail := by
  have h : (Module.finrank ℝ (V 4) : ℝ) < 5 := by
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num
  refine (integrable_one_add_norm h).congr (.of_forall fun v => ?_)
  exact (Real.rpow_neg (by positivity) _).trans (by norm_num [tail])

private lemma pay_tail (F : V 4 → E) (X : V 4) (R : ℝ) {k C : ℝ} (hk : 0 < k) (hc : 0 < C)
    (h : ∀ Z ∈ cube, |‖F Z‖| ≤ C * |R * k^4 / (1+k*‖X-Z‖)^5|) :
    ‖∫ Z in cube, F Z‖ ≤ C * |R| * ∫ v, tail v := by
  have hi := ((tail_int.comp_smul hk.ne').comp_add_right (-X)).const_mul (C * |R| * k^4)
  calc
    _ ≤ ∫ Z in cube, C * |R| * k^4 * tail (k • (Z + -X)) :=
      norm_integral_le_of_norm_le hi.restrict <|
        (ae_restrict_mem measurableSet_closedBall).mono fun Z hz => by
          refine ((le_abs_self _).trans (h Z hz)).trans (le_of_eq ?_)
          rw [tail, norm_smul, Real.norm_of_nonneg hk.le, ← sub_eq_add_neg, norm_sub_rev Z,
              abs_div, abs_mul, abs_of_pos (pow_pos hk _),
              abs_of_pos (show 0 < (1+k*‖X-Z‖)^5 from by positivity)]
          simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ ∫ Z, C * |R| * k^4 * tail (k • (Z + -X)) :=
      setIntegral_le_integral hi (.of_forall fun Z => by dsimp [tail]; positivity)
    _ = _ := by
      rw [integral_const_mul, integral_add_right_eq_self (fun v => tail (k • v)) (-X),
        Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hk.le),
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
      field_simp

private lemma tail_est {F : Hy (V 4 → E)} {X : Hy (V 4)}
    {b : Budget} {R k : Hy ℝ} (hk : Ev (0 < k))
    (h : ∀ Z : Hy (V 4), Ev (Z ∈ cube) →
      ‖F Z‖ ≲[b] R * k^4 / (1+k*‖X-Z‖)^5) :
    ‖∫ Z in cube, F Z‖ ≲[b] R := by
  obtain ⟨C,cost,pos,g⟩ := b.uniform (fun Z => Z ∈ cube) (fun Z => ‖F Z‖)
    (fun Z => R * k^4 / (1+k*‖X-Z‖)^5) h
  have e : Ev (‖∫ Z in cube, F Z‖ ≤ C * |R| * ∫ v, tail v) := by
    filter_upwards [hk,pos,g] with i
    exact pay_tail _ _ _
  ugrow [e,cost]

end

lemma Moor.pay [LocalGeoAPI] {t : Site} {x : Hy ESU} (m : Moor t x)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hy (Bool → V 4 → E)} {δ R : Hy ℝ}
    (hc : ∀ i : Bool, Ev (Continuous (F i)))
    (h : ∀ Z : Hy (V 4), Ev (‖Z‖ ≤ 1/2) →
      Ctrl loss δ (R * t.k^4 / m.layer Z ^ 5) (fun i => F i Z)) :
    Ctrl loss δ R (fun i => ∫ Z in cube, F i Z) := by
  have g (Z : Hy (V 4)) (hz : Ev (Z ∈ cube)) :
      Ctrl loss δ (R * t.k^4 / (1+t.k*‖m.X-Z‖)^5) (fun i => F i Z) := by
    apply (h Z (by simpa [cube] using hz)).mono
    unfold Moor.layer
    ugrow [m.gap_nonneg,t.pos]
  refine ⟨fun i => tail_est t.pos (fun Z hz => (g Z hz).side i), ?_⟩
  have e : Ev ((∫ Z in cube, F true Z) - (∫ Z in cube, F false Z) =
      ∫ Z in cube, F true Z - F false Z) := by
    filter_upwards [hc true,hc false] with i a b
    rw [integral_sub (cube_int a) (cube_int b)]
  refine (Budget.Bound.norm_ev_eq e).trans (tail_est (X := m.X) t.pos fun Z hz =>
    (g Z hz).diff.trans ?_)
  ugrow []

/-! ### The two-background calculation -/

/-- Operators and principal symbols paired across backgrounds. -/
structure Duet (k δ B : Hy ℝ) (O : Hy (Bool → COp I J)) (W : Hy (Bool → FSym I J)) : Prop where
  side (i : Bool) : Stamp k B (O i) (W i)
  diff : Stamp k (δ * B) (O true - O false) (W true - W false)

namespace Duet

variable [LocalGeoAPI]
    {t : Site} {δ B : Hy ℝ} {x : Hy ESU}
    {O : Hy (Bool → COp I J)} {W : Hy (Bool → FSym I J)}

lemma pan_ctrl (h : Duet t.k δ B O W) (m : Moor t x) (j : ℕ) (Z : Hy (V 4)) :
    Ctrl loss δ (B * t.k^4 / m.layer Z ^ j) (fun i => pan t.s x (O i) Z) := by
  refine ⟨fun i => (h.side i).pan_tail j m Z, ?_⟩
  simp only [pan_sub]
  exact (h.diff.pan_tail j m Z).trans (by ugrow [])

lemma pan_err_ctrl [SnapAPI] [KernelAPI] [BaseAPI] (h : Duet t.k δ B O W)
    (m : Moor t x) (j : ℕ) {Z : Hy (V 4)} (hz : Ev (‖Z‖ ≤ 1/2)) :
    Ctrl loss δ (B * t.D x * t.k^4 / m.layer Z ^ j)
      (fun i => pan t.s x (O i) Z - pan₀ t.s t.y x (W i) Z) := by
  refine ⟨fun i => (h.side i).pan_err j m hz, ?_⟩
  refine ((Budget.Bound.norm_ev_eq ?_).trans (h.diff.pan_err j m hz)).trans (by ugrow [])
  filter_upwards [(h.side true).edge,(h.side false).edge] with i a b
  rw [sub_sub_sub_comm, pan_sub, pan₀_sub _ _ _ a b]

end Duet

variable [LocalGeoAPI]

/-- The needed axial kernel estimate for the bare response. -/
structure Spray (t : Site) (δ : Hy ℝ) (A : Hy (Bool → V 4 → I → ℂ)) : Prop where
  freq (i : Bool) : Ev (BFreq (A i))
  bound (j : ℕ) {v : Hy (V 4)} (hv : Ev (‖v‖ ≤ 0.9)) :
    Ctrl loss δ (t.k⁻¹ * t.scope.peak j v) (fun i => vibrate v (A i))

lemma Bench.spray [KitSym] [TieSym] [TieSymOK] [StirAPI] (t : Bench) :
    Spray t.toSite t.δ (fun i => bare t.s t.k (t.z i)) where
  freq i := by
    simpa only [center_zero] using (t.bare_coat.side i).plays.mono fun h => h.lit
  bound j _ hv := by simpa only [center_zero] using t.bare_coat.size hv j

def mv : Matrix J I ℂ →L[ℝ] (I → ℂ) →L[ℝ] J → ℂ :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp (mulVecBilin ℝ ℝ)

namespace Spray

variable {t : Site} {δ B : Hy ℝ} {x : Hy ESU}
    {A : Hy (Bool → V 4 → I → ℂ)}

lemma delta_ctrl (ha : Spray t δ A) (m : Moor t x) (j : ℕ)
    {Z : Hy (V 4)} (hz : Ev (‖Z‖ ≤ 1/2)) :
    Ctrl loss δ (t.H j x * m.layer Z ^ (j+3))
      (fun i => delta t.s t.y (A i) Z) := by
  have hv : Ev (‖Z - t.Y‖ ≤ 0.9) := by
    filter_upwards [hz,t.cube] with i h g
    exact (norm_sub_le ..).trans ((add_le_add h g).trans (by norm_num))
  have cost : ‖t.s.curtain t.y‖ ≲[loss] 1 := by vgrow [t.curtain t.y]
  refine ((Ctrl.const cost).smul (ha.bound j hv)).mono ?_
  ugrow [m.peak j Z]

lemma weave (ha : Spray t δ A)
    (m : Moor t x) (j : ℕ) {M : Hy (Bool → V 4 → Matrix J I ℂ)}
    (hc : ∀ i : Bool, Ev (Continuous (M i)))
    (hm : ∀ Z : Hy (V 4), Ev (‖Z‖ ≤ 1/2) →
      Ctrl loss δ (B * t.k^4 / m.layer Z ^ (j+3+5)) (fun i => M i Z)) :
    Ctrl loss δ (B * t.H j x) (fun i => ∫ Z in cube, M i Z *ᵥ delta t.s t.y (A i) Z) := by
  refine m.pay (fun i => ?_) (fun Z hz => ?_)
  · filter_upwards [hc i,ha.freq i] with l hc ha
    exact hc.matrix_mulVec (delta_cont _ _ ha)
  · refine ((hm Z hz).bilinear mv (ha.delta_ctrl m j hz)).mono ?_
    simp only [pow_add]
    ugrow []

end Spray

namespace Duet

variable [KernelAPI] [BaseAPI]
    {t : Site} {δ B : Hy ℝ}
    {A : Hy (Bool → V 4 → I → ℂ)}
    {O : Hy (Bool → COp I J)} {W : Hy (Bool → FSym I J)}

/-- Actual application bound. -/
lemma apply (h : Duet t.k δ B O W) (ha : Spray t δ A)
    (j : ℕ) (x : Hy ESU) :
    Ctrl loss δ (B * t.H j x)
      (fun i => applyTo t.s t.y x (O i) (A i)) := by
  obtain ⟨m⟩ := moor t x
  refine (ha.weave m j (M := fun i => pan t.s x (O i)) ?_
    (fun Z _ => h.pan_ctrl m _ Z)).congr ?_
  · exact fun i => (h.side i).regular.mono fun ho => pan_cont _ _ ho
  · intro i
    filter_upwards [(h.side i).regular, ha.freq i] with l ho ha
    exact applyTo_int _ _ _ ho ha

/-- Error in freezing the application at the source. -/
lemma freeze [SnapAPI] (h : Duet t.k δ B O W) (ha : Spray t δ A)
    (j : ℕ) (x : Hy ESU) :
    Ctrl loss δ (B * t.D x * t.H j x)
      (fun i => applyTo t.s t.y x (O i) (A i) - imprint t.s t.y x (W i) (A i)) := by
  obtain ⟨m⟩ := moor t x
  refine (ha.weave m j (M := fun i Z => pan t.s x (O i) Z - pan₀ t.s t.y x (W i) Z) ?_
    (fun _ hz => h.pan_err_ctrl m _ hz)).congr ?_
  · intro i
    filter_upwards [(h.side i).regular, (h.side i).edge] with l ho hw
    exact (pan_cont _ _ ho).sub (pan₀_cont _ _ _ hw)
  · intro i
    filter_upwards [(h.side i).regular, (h.side i).edge, ha.freq i] with l ho hw ha
    exact applyTo_sub_int _ _ _ ho hw ha

end Duet

end

/-!
## Ray operators and their symbols

We now look at the particular operators appearing in the Glaze
kernel claims. Besides a simple filter (for the tie estimate),
there are three to consider:

* `lampOp` is for the current. Its operator kernel gives precisely
  the ray current upon inserting the low charge.
* `fanOp` has the same spectral filter on its input, followed by
  the Hessian and a companion filter. Applied to the bare kernel
  this gives the second part of the "combo".
* `socketOp` is used in pairing two rays, with possibly an extra
  filter; again this is applied to the bare kernel.

These come with principal symbols, `lampSym` etc. We show the
annular estimates hold in `Stamp` and `Duet` for these operators,
and calculate two principal combinations (using the Xflat
algebraic decompositions) in `Reading`.

Then with `Test` we return to estimates, now of the actual ray
kernel combinations. Freezing operators lets us use the principal
calculations. Importantly, the errors there have the additional
aperture cubed, and we get a displacement factor by the tilt
estimate of the axial analysis.
-/

section

open Glaze

/-! ### The operators -/

section

variable [Period] [RawKit] [KitSym] [StagePt] [KitPt]

def solder (b : Bool) : ESU → Mat 4 4 := cond b (bothSolder pump) (fun _ => 1)

def op (b : Bool) : COp Ix.State Ix.State := cond b opK opEmpty

def socketOp (k : ℝ) (o : Option ℝ) :=
  o.elim (projectConn ⊚ cut k) fun l => (projectConn ⊚ cut l) ⊚ cut k

def socketSym (k : ℝ) (o : Option ℝ) : FSym Ix.State Ix.a :=
  fun y ξ => pairedBand k o ξ • symConn y.2 1 ξ

def lampOp (k : ℝ) := (socketOp k none)†

def lampSym (k : ℝ) : FSym Ix.a Ix.State :=
  fun y ξ => (socketSym k none y ξ)ᴴ

def fanOp (k : ℝ) (b : Bool) := vent k ⊚ op b ⊚ cut k

def fanSym (k : ℝ) (b : Bool) : FSym Ix.State Ix.State :=
  fun y ξ => band k ξ • symK y.2 (solder b y) ξ

end

/-! ### Exact formulas -/

section
variable [Request] [Design] [Moment] [TieSym]
    {s : Tile} {k : ℝ} {x : ESU} {w : Tip}

section
variable [LocalGeoAPI]

lemma rayTie_eq (hy : OnDeck s.chart w.y) (k : ℝ) :
    rayTie s k w.e w.y w.π =
      cut k (coeff (fun z => art s (bare s k) z w)) := by
  simp only [bare_bridge hy, rayTie]

lemma tie_eq (hy : OnDeck s.chart w.y) (k : ℝ) (x : ESU) :
    tieK s k x w = applyTo s w.y x (cut k) (bare s k (mark s w)) := by
  rw [tieK, rayTie_eq hy]
  rfl

variable [RawKit] [CutAPI]

lemma paired_eq (hy : OnDeck s.chart w.y) (hk : 1 ≤ k) (o : Option ℝ) (v : Tip) :
    pairedK o s k v w =
      jLow v.e v.n ⬝ᵥ applyTo s w.y v.y (socketOp k o) (bare s k (mark s w)) := by
  unfold pairedK applyTo socketOp
  rw [rayTie_eq hy]
  have h := (cut_laws hk).finite
  cases o
  · rw [Option.elim_none, h.mul_ap]
    rfl
  rw [Option.elim_some, h.mul_ap, MatOp.mul_ap_finSupp (h.ap _)]
  rfl

lemma combo_eq [KitPt] (hy : OnDeck s.chart w.y) (hk : 1 ≤ k) (b : Bool) (x : ESU) :
    comboK (op b) s k x w =
      currentK k x w + applyTo s w.y x (fanOp k b) (bare s k (mark s w)) := by
  rw [comboK, rayCombo, rayTie_eq hy, map_add, Pi.add_apply,
    applyTo, fanOp, (vent_laws hk).rowFin.mul_ap, (cut_laws hk).finite.mul_ap]
  rfl

end

variable [RawKit] [KitSym] [StationAPI] [RawStation] [BaseAPI] [RawBasic]
    [TieSymOK] [CutAPI]

lemma current_col (hk : 1 ≤ k) (w : Tip) (i) :
    rayCurrent k w.y w.e w.n i =
      jLow w.e w.n ⬝ᵥ star (toFn ((socketOp k none).col i) w.y) := by
  rw [← pair_unit_left (rayCurrent k w.y w.e w.n) i, pair_current hk, dotProduct_star,
    TieSymOK.jLow_real, dotProduct_comm, ← MatOp.ap_unit, socketOp,
    Option.elim_none, (cut_laws hk).finite.mul_ap]
  rfl

lemma current_eq [KernelAPI] (hk : 1 ≤ k)
    (h : RegularKernel .cyl (socketOp k none)) (x : ESU) (w : Tip) :
    currentK k x w = kernel .cyl (lampOp k) x w.y *ᵥ jLow w.e w.n := by
  rw [lampOp, h.kernel_dag, kernel]
  funext i
  let f (j : Ix.a) (m : RM.CIdx) := conj (toFn ((socketOp k none).col (m,i)) w.y j)
  have r : (fun m => rayCurrent k w.y w.e w.n (m,i)) = ∑ j, jLow w.e w.n j • f j := by
    funext m
    rw [current_col hk w, Finset.sum_apply]
    rfl
  conv_lhs => rw [currentK, toFn, Modes.fn]
  change cylWaves.fn₀ (fun m => rayCurrent k w.y w.e w.n (m,i)) x =
    ∑ j, conj (conj (cylWaves.fn₀ (f j) x)) * jLow w.e w.n j
  rw [r, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, starRingEnd_self_apply, mul_comm]

end

/-! ### Annular estimates -/

section

variable [Request] [Design] [Scene] [SnapAPI]

namespace Stamp
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {B B' k l : Hy ℝ}
    {O : Hy (COp I J)} {W : Hy (FSym I J)}

lemma mono (h : Stamp k B O W) (hB : B ≲[loss] B') :
    Stamp k B' O W := ⟨fun j => (h.snap j).mono hB, h.edge⟩

lemma congr (h : Stamp k B O W) {O' : Hy (COp I J)} {W' : Hy (FSym I J)}
    (ho : Ev (O = O')) (hw : Ev (W = W')) :
    Stamp k B O' W' :=
  ⟨fun j => (h.snap j).congr ho (hw.mono fun e => by rw [e]),
    (hw.and h.edge).mono fun h => h.1 ▸ h.2⟩

lemma rescale (h : Stamp k B O W) (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (hkl : k ≐ l) :
    Stamp l B O W where
  edge := h.edge
  snap j := by
    have H := (h.snap (j+5)).rescale hk hl (by ugrow [hkl]) (by omega)
    apply (H.lower hl (show j ≤ j+5 by omega)).congr (.of_forall rfl)
    filter_upwards [hk] with i hk
    have hne := (zero_lt_one.trans_le hk).ne'
    funext y ξ
    rw [smul_smul, mul_div_cancel₀ _ hne]

lemma zero : Stamp (I := I) (J := J) k B 0 0 :=
  ⟨fun _ => Snap.zero, .of_forall (fun _ => ⟨0, fun _ _ => rfl⟩)⟩

lemma duet (h : Stamp k B O W) (δ : Hy ℝ) :
    Duet k δ B (fun _ => O) (fun _ => W) :=
  ⟨fun _ => h, zero.congr (.of_forall (sub_self _).symm) (.of_forall (sub_self _).symm)⟩

omit [SnapAPI] in
private lemma range (hk : Ev (1 ≤ k)) : SnapRange loss k 1 :=
  ⟨hk, .of_forall le_rfl, by ugrow [hk]⟩

lemma dag (h : Stamp k B O W) (hk : Ev (1 ≤ k)) :
    Stamp k B O† (fun y ξ => (W y ξ)ᴴ) :=
  ⟨fun j => (h.snap (j+32)).dag (range hk),
    h.edge.mono fun h y => (h y).mono fun _ e => by rw [e, conjTranspose_zero]⟩

lemma smul (h : Stamp k B O W) {a : Hy ℂ} (ha : ‖a‖ ≲[loss] B') :
    Stamp k (B' * B) (a • O) (fun y ξ => a • W y ξ) :=
  ⟨fun j => (h.snap j).smul ha,
    h.edge.mono fun h y => (h y).mono fun _ e => by rw [e, smul_zero]⟩

lemma mul (h : Stamp k B O W)
    {O' : Hy (COp K I)} {W' : Hy (FSym K I)} (g : Stamp k B' O' W') (hk : Ev (1 ≤ k)) :
    Stamp k (B * B') (O ⊚ O') (fun y ξ => W y ξ * W' y ξ) :=
  ⟨fun j => (h.snap (j+64)).mul (g.snap (j+64)) (range hk),
    h.edge.mono fun h y => (h y).mono fun _ e => by rw [e, Matrix.zero_mul]⟩

end Stamp

variable {k : Hy ℝ}

lemma selector_stamp {J : Type} [Fintype J]
    {O : Hy (COp Ix.State J)} {W : Hy (FSym Ix.State J)}
    (h : Selector k O W) : Stamp k 1 O W where
  snap j := (h.snap j 1).mono_budget (Budget.base_le _)
  edge := h.support.mono fun h y => ⟨2 * k, fun ξ hξ => by
    by_contra hn
    exact not_le_of_gt hξ ((norm_le_rad ξ).trans (h _ _ hn).2)⟩

variable [BandsAPI]

lemma cut_stamp (hk : Ev (1 ≤ k)) : Stamp k 1 (cut k) (cutSym k) :=
  selector_stamp (BandsAPI.cut hk)

variable [RawKit] [KitSym]

section
variable [ExtractionBandsAPI]

lemma socket_stamp_none (hk : Ev (1 ≤ k)) :
    Stamp k k⁻¹ (socketOp k none) (socketSym k none) := by
  have h : ‖Complex.ofReal (k⁻¹)‖ ≲[loss] k⁻¹ := by
    simp only [Complex.norm_real, Real.norm_eq_abs]; ugrow []
  have S := (selector_stamp (BandsAPI.cut hk).conn).smul h
  have hn := hk.mono fun hk => (zero_lt_one.trans_le hk).ne'
  apply (S.mono (by ugrow [])).congr
  · exact hn.mono fun hn => by rw [Complex.coe_smul, inv_smul_smul₀ hn]; rfl
  filter_upwards [hn] with i hn
  funext y ξ
  rw [Complex.coe_smul, inv_smul_smul₀ hn, cutSym, Matrix.mul_smul, Matrix.mul_one,
    socketSym, pairedBand, Option.elim_none, mul_one]
  rfl

lemma lamp_stamp (hk : Ev (1 ≤ k)) :
    Stamp k k⁻¹ (lampOp k) (lampSym k) :=
  (socket_stamp_none hk).dag hk

/-- The optional second frequency filter, if present, has comparable band radius:
use rescaling and composition (without commuting the filters). -/
lemma socket_stamp (hk : Ev (1 ≤ k)) {o : Hy (Option ℝ)} (ho : Ev (testable k o)) :
    Stamp k k⁻¹ (socketOp k o) (socketSym k o) := by
  rcases extra_or (hk.mono fun hk => zero_lt_one.trans_le hk) ho with he|⟨l, he, hl, hkl⟩
  · exact (socket_stamp_none hk).congr (he.mono fun e => by rw [e]) (he.mono fun e => by rw [e])
  have h := ((socket_stamp_none hl).rescale hl hk hkl).mul (cut_stamp hk) hk
  apply (h.mono (by ugrow [hkl])).congr (he.mono fun e => by rw [e]; rfl)
  filter_upwards [he] with i he
  funext y ξ
  rw [he, cutSym, Matrix.mul_smul, Matrix.mul_one]
  simp only [socketSym, pairedBand, Option.elim_none, Option.elim_some, mul_one, smul_smul]
  rfl

end

omit [RawKit] [KitSym] in
lemma through_stamp (pr : Profiles) (hk : Ev (1 ≤ k)) {B : Hy ℝ}
    {O : Hy (COp Ix.State Ix.State)} {W : Hy (FSym Ix.State Ix.State)}
    (h : HessianBands B O W) :
    Stamp k B (vent k ⊚ O ⊚ cut k) (fun y ξ => band k ξ • W y ξ) := by
  have hp := hk.mono fun hk => zero_lt_one.trans_le hk
  constructor
  · intro j
    have S := h.snap hk (BandsAPI.vent hk) (BandsAPI.cut hk).focus j
    apply (S.mono_budget (Budget.base_le _)).congr (.of_forall rfl)
    filter_upwards [hp] with i hp
    funext y ξ
    rw [expand]
    generalize k • ξ = η
    rw [cutSym, Matrix.mul_smul, Matrix.mul_one]
    change band k η • _ = _
    by_cases he : band k η = 0
    · rw [he, zero_smul, zero_smul]
    rw [ventSym, ventMask, pr.vent_one hp he, one_smul, Matrix.one_mul]
  · filter_upwards [hp] with i hp
    intro y
    refine ⟨2*k, fun ξ hξ => ?_⟩
    have e : band k ξ = 0 := by
      by_contra hn
      exact not_le_of_gt hξ ((norm_le_rad ξ).trans (pr.band_support hp hn).2)
    simp only [e, zero_smul]

variable [Stage] [Kit] [ThroughAPI]

lemma fan_stamp (pr : Profiles) (hk : Ev (1 ≤ k)) (b : Bool) :
    Stamp k 1 (fanOp k b) (fanSym k b) := by
  cases b
  · exact through_stamp pr hk ThroughAPI.empty
  · exact through_stamp pr hk ThroughAPI.actual

lemma fan_sub_stamp (pr : Profiles) (hk : Ev (1 ≤ k)) :
    Stamp k kitSize (fanOp k true - fanOp k false) (fanSym k true - fanSym k false) := by
  apply (through_stamp pr hk ThroughAPI.sub).congr
  · exact .of_forall (by intro; rw [MatOp.sub_mul, MatOp.mul_sub]; rfl)
  · refine .of_forall ?_
    intro
    funext y ξ
    rw [Pi.sub_apply, Pi.sub_apply, smul_sub]
    rfl

lemma fan_duet (pr : Profiles) (hk : Ev (1 ≤ k)) {cfg : Bool → Bool}
    (hc : cfg = id ∨ ∃ b, cfg = fun _ => b) {δ : Hy ℝ} (fee : kitSize ≲[loss] δ) :
    Duet k δ 1 (fun i => fanOp k (cfg i)) (fun i => fanSym k (cfg i)) := by
  rcases hc with rfl|⟨b,rfl⟩
  · exact ⟨fan_stamp pr hk, (fan_sub_stamp pr hk).mono (by ugrow [fee])⟩
  · exact (fan_stamp pr hk b).duet δ

end

/-! ### Principal symbols and primitives -/

section
variable [Period]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

lemma varnish_map
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    {A : V 4 → F} (h : BFreq A) (L : F →ₗ[ℂ] G) (s : Tile) (x y : ESU) :
    L (varnish s x y A) = varnish s x y (fun η => L (A η)) := by
  unfold varnish
  rw [vibrate_map h]
  exact (L.restrictScalars ℝ).map_smul _ _

lemma tone_i (s : Tile) (w : Tip) (η : V 4) (r : ℝ) (z : F) :
    (Complex.I * (η ⬝ᵥ -velocity s w : ℝ)) • r • Complex.I • z =
      r • (pitch s (s.chart.focus w.y) η ⬝ᵥ w.n) • z := by
  rw [dotProduct_neg, velocity, dotProduct_mulVec, vecMul_transpose, ← pitch,
    smul_comm _ r, smul_smul (Complex.I * _), mul_right_comm,
    Complex.I_mul_I, neg_one_mul, Complex.ofReal_neg, neg_neg]
  exact congrArg (r • ·) (IsScalarTower.algebraMap_smul ℂ (pitch s (s.chart.focus w.y) η ⬝ᵥ w.n) z)

variable [KitSym] [TieSym] [ResidualSym]

/-- Beat-plane decompositions for one source. -/
def Decodes (w : Tip) (a : ℝ) : Prop :=
  ∀ (q : S3) (ξ : V 4), ξ ≠ 0 →
    let t := response q w.e a ξ w.π
    let j := jHigh q w.e ξ w.n
    let d := ξ ⬝ᵥ w.n
    symK q w.e ξ *ᵥ t + j =
      d • rColumn q w.e a ξ w.π + eColumn q w.e a ξ w.π ∧
    star j ⬝ᵥ t =
      d • rScalar q w.e a ξ w.π + eScalar q w.e a ξ w.π

omit [Period] in
lemma decodes [ResidualSymOK] {w : Hy Tip} {a : Hy ℝ} {σ : Hy (ESU → Mat 4 4)}
    (hw : Ev (On σ w)) (he : ‖w.e - 1‖ ≺ 1) (ha : Ev (a ∈ Set.Ioc (0 : ℝ) 1)) :
    Ev (Decodes w a) := by
  filter_upwards [hw, ResidualSymOK.decomp he, ha] with i hw h ha
  obtain ⟨s,u,hu,hπ,hn⟩ := hw.2
  have hu' : u ≠ 0 := by rintro rfl; rw [rad_zero] at hu; exact zero_ne_one hu
  intro q ξ hξ
  rw [hπ, hn]
  exact h q a ha ξ hξ s u hu'

/-- The data for calculating the principal answer, at one source. -/
structure Reading (s : Tile) (k : ℝ) (w : Tip) : Prop where
  pr : Profiles
  pos : 0 < k
  dec : Decodes w (s.aperture k)

namespace Reading
variable {s : Tile} {k : ℝ} {w : Tip} (H : Reading s k w)
include H

omit [Period] in
lemma ne {ξ : V 4} (h : band k ξ ≠ 0) : ξ ≠ 0 := by
  have p := (H.pr.band_support H.pos h).1
  rintro rfl
  rw [rad_zero] at p
  exact (half_pos H.pos).not_ge p

lemma freq [LocalGeoAPI] {G : Type} [Zero G] {A : V 4 → G}
    (h : ∀ η, band k (pitch s (s.chart.focus w.y) η) = 0 → A η = 0) : BFreq A := by
  have b : BFreq (band k) := ⟨2*k, fun ξ hξ => by
    by_contra hn
    exact not_le_of_gt hξ ((norm_le_rad ξ).trans (H.pr.band_support H.pos hn).2)⟩
  exact (b.by_pitch _ _).mono h

variable [KitSymOK]

omit H [Period] [TieSym] [ResidualSym] in
lemma conn (q : S3) (e : Mat 4 4) (ξ : V 4) :
    symConn q 1 ξ = symConn q e ξ := by
  unfold symConn
  rw [KitSymOK.symPhase_const q e]

lemma single_symbol [StagePt] (b : Bool)
    (he : solder b (s.chart.pt (s.chart.focus w.y)) = w.e) (η : V 4) :
    cameo s w.y (lampSym k) η *ᵥ jLow w.e w.n +
        cameo s w.y (fanSym k b) η *ᵥ bare s k (mark s w) η =
      tone (singlePrim s k (mark s w)) (-velocity s w) η +
        singleError s k (mark s w) η := by
  simp only [cameo, lampSym, socketSym, pairedBand, Option.elim_none, mul_one, fanSym, he,
    bare, tone, singlePrim, singleError, ink, mark]
  rw [tone_i, conjTranspose_smul, star_trivial, smul_mulVec, smul_mulVec,
    add_comm, ← smul_add, ← smul_add, conn _ w.e]
  generalize pitch s _ η = ξ
  by_cases hn : band k ξ = 0
  · rw [hn, zero_smul, zero_smul]
  rw [H.pr.broad_one H.pos hn, one_smul]
  exact congrArg (band k ξ • ·) (H.dec _ _ (H.ne hn)).1

lemma pair_symbol [TieSymOK] (o : Option ℝ) (η : V 4) :
    jLow w.e w.n ⬝ᵥ (cameo s w.y (socketSym k o) η *ᵥ bare s k (mark s w) η) =
      tone (pairPrim s k o (mark s w)) (-velocity s w) η +
        pairError s k o (mark s w) η := by
  simp only [cameo, socketSym, bare, tone, pairPrim, pairError, ink, mark]
  rw [tone_i, smul_mulVec, dotProduct_smul, dotProduct_mulVec, ← smul_add, conn _ w.e]
  generalize pitch s _ η = ξ
  by_cases hn : pairedBand k o ξ = 0
  · rw [hn, zero_smul, zero_smul]
  have hb := pairedBand_ne hn
  rw [H.pr.broad_one H.pos hb, one_smul, ← (H.dec _ _ (H.ne hb)).2, jHigh,
    star_mulVec, TieSymOK.jLow_real, conjTranspose_conjTranspose]

variable [LocalGeoAPI]

lemma pair [TieSymOK] (o : Option ℝ) (x : ESU) :
    jLow w.e w.n ⬝ᵥ imprint s w.y x (socketSym k o) (bare s k (mark s w)) =
      front s (pairPrim s k o) x w + art s (pairError s k o) x w := by
  unfold imprint front art
  rw [← varnish_add]
  · change dotProductBilin ℂ ℂ (jLow w.e w.n) _ = _
    rw [varnish_map]
    · exact congrArg _ (funext (H.pair_symbol o))
    · exact H.freq fun _ e => by simp [cameo, socketSym, pairedBand, e]
  · exact H.freq fun _ e => by simp [tone, pairPrim, ink, pairedBand, mark, e]
  · exact H.freq fun _ e => by simp [pairError, ink, pairedBand, mark, e]

lemma single [StagePt] (b : Bool)
    (he : solder b (s.chart.pt (s.chart.focus w.y)) = w.e) (x : ESU) :
    varnish s x w.y (cameo s w.y (lampSym k)) *ᵥ jLow w.e w.n +
        imprint s w.y x (fanSym k b) (bare s k (mark s w)) =
      front s (singlePrim s k) x w + art s (singleError s k) x w := by
  have f : BFreq (cameo s w.y (lampSym k)) :=
    H.freq fun _ e => by simp [cameo, lampSym, socketSym, pairedBand, e]
  let L : Matrix Ix.State Ix.a ℂ →ₗ[ℂ] Col := (mulVecBilin ℂ ℂ).flip (jLow w.e w.n)
  unfold imprint front art
  change L _ + _ = _
  rw [varnish_map f, ← varnish_add]
  · rw [← varnish_add]
    · exact congrArg _ (funext (H.single_symbol b he))
    · exact H.freq fun _ e => by simp [tone, singlePrim, ink, mark, e]
    · exact H.freq fun _ e => by simp [singleError, ink, mark, e]
  · exact f.mono fun _ e => by rw [e, map_zero]
  · exact H.freq fun _ e => by simp [cameo, fanSym, e]

end Reading
end

/-! ### Coupled tests -/

private lemma dot {I : Type} [Fintype I] {x y : Hy (I → ℂ)}
    {b : Budget} {R S : Hy ℝ} (hx : ‖x‖ ≲[b] R) (hy : ‖y‖ ≲[b] S) :
    ‖x ⬝ᵥ y‖ ≲[b] R * S :=
  let L : (I → ℂ) →L[ℝ] (I → ℂ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap <|
      LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ)
  (b.of_bound (Deck.bilinear L x y)).trans (hx.mul hy)

private lemma reweigh {I : Type} [Fintype I] {act front error : ℂ}
    {cv cw A P : I → ℂ} (e : act = cv ⬝ᵥ A) (f : cw ⬝ᵥ P = front + error) :
    act - front = (cv - cw) ⬝ᵥ A + cw ⬝ᵥ (A - P) + error := by
  rw [e, sub_dotProduct, dotProduct_sub, sub_add_sub_cancel, f, ← sub_sub, sub_add_cancel]

variable [Request] [Design] [Scene] [Stage] [TieSym]

abbrev charge (w : Tip) := jLow w.e w.n

/-- Background estimates on the ray data. -/
structure GroundLaw : Prop where
  size : Ev (0 < kitSize)
  per (b : Bool) : Ev (Per (solder b))
  ray {b : Bool} {w : Hy Tip} (h : Ev (On (solder b) w)) :
    (‖w.e - 1‖ ≺ 1) ∧ (‖w.e - 1‖ ≲[loss] kitSize) ∧ (‖w.π‖ ≐ 1)
  time {b : Bool} {w : Hy Tip} (h : Ev (On (solder b) w)) : Ev (w.n 0 = 1)
  tangent {b : Bool} {w : Hy Tip} (h : Ev (On (solder b) w)) : ‖w.n‖ ≲[loss] 1
  charge_bound {b : Bool} {w : Hy Tip} (h : Ev (On (solder b) w)) : ‖charge w‖ ≲[loss] 1
  move {b : Bool} {v w : Hy Tip} (hv : Ev (On (solder b) v)) (hw : Ev (On (solder b) w)) :
    ‖charge v - charge w‖ ≲[loss] ‖v.n - w.n‖ + cdist v.y w.y
  common {a b : Bool} {v w : Hy Tip} (hv : Ev (On (solder a) v)) (hw : Ev (On (solder b) w))
      (he : Ev (v.π = w.π)) :
    (‖v.n - w.n‖ ≲[loss] kitSize) ∧ (‖charge v - charge w‖ ≲[loss] kitSize)

/-- Test at a source in two backgrounds. -/
structure Test extends Stroke where
  law : GroundLaw
  cfg : Bool → Bool
  order : cfg = id ∨ ∃ b, cfg = fun _ => b
  onCone (i : Bool) : Ev (On (solder (cfg i)) (toStroke.w i))
  fee : kitSize ≲[loss] δ

namespace Test

variable (t : Test)

lemma chargeCtrl : Ctrl loss t.δ 1 (fun i => charge (t.w i)) where
  side i := t.law.charge_bound (t.onCone i)
  diff := ((t.law.common (t.onCone true) (t.onCone false) (.of_forall rfl)).2.trans t.fee).trans
    (by ugrow [])

lemma here [LocalGeoAPI] [BaseAPI] (i : Bool) :
    Ev (solder (t.cfg i) (t.chart.pt t.Y) = t.e i) := by
  filter_upwards [t.deck, t.law.per (t.cfg i), t.onCone i] with m hm hp h
  exact (per_round hp hm).trans h.1.symm

variable [KitSym]

lemma reading [ResidualSym] [ResidualSymOK] (i : Bool) :
    Ev (Reading t.s t.k (t.w i)) :=
  (t.pos.and (decodes (t.onCone i) (t.nearOne i) t.a_mem)).mono
    fun h => ⟨t.pr, h.1, h.2⟩

variable [LocalGeoAPI] [BaseAPI] [KernelAPI] [SnapAPI]
    [TieSymOK] [BandsAPI]

lemma tie [StirAPI] (j : ℕ) (x : Hy ESU) :
    Ctrl loss t.δ (t.H j x) (fun i => tieK t.s t.k x (t.w i)) := by
  have h := ((cut_stamp t.one_le).duet t.δ).apply t.spray j x
  exact (h.mono (by ugrow [])).congr fun i => t.deck.mono fun d => tie_eq (w := t.w i) d _ _

variable [RawKit] [CutAPI] [ExtractionBandsAPI]

/-! #### The single-ray calculation -/

section
variable [StationAPI] [RawStation] [RawBasic]

omit [LocalGeoAPI] in
lemma current_kernel (i : Bool) (x : Hy ESU) :
    Ev (currentK t.k x (t.w i) = kernel .cyl (lampOp t.k) x t.y *ᵥ charge (t.w i)) :=
  (t.one_le.and (socket_stamp_none t.one_le).regular).mono
    fun h => current_eq h.1 h.2 _ _

lemma current (j : ℕ) (x : Hy ESU) :
    Ctrl loss t.δ (t.H j x) (fun i => currentK t.k x (t.w i)) := by
  have h := ((lamp_stamp t.one_le).source (t := t.toSite) j x).1
  have c := (Ctrl.const h).bilinear mv t.chargeCtrl
  exact (c.mono (by ugrow [])).congr fun i => t.current_kernel i x

/-- Freezing the current directly as an operator kernel. In differences,
it is just the charge that changes. -/
lemma freeze_current (j : ℕ) (x : Hy ESU) :
    Ctrl loss t.δ (t.H j x * t.D x)
      (fun i => currentK t.k x (t.w i) -
        varnish t.s x t.y (cameo t.s t.y (lampSym t.k)) *ᵥ charge (t.w i)) := by
  have h := ((lamp_stamp t.one_le).source (t := t.toSite) j x).2
  have c := (Ctrl.const h).bilinear mv t.chargeCtrl
  apply (c.mono (by ugrow [])).congr
  intro i
  filter_upwards [t.current_kernel i x] with m e
  rw [e, ← sub_mulVec]
  rfl

variable [Kit] [ThroughAPI] [StirAPI]

lemma combo (j : ℕ) (x : Hy ESU) :
    Ctrl loss t.δ (t.H j x) (fun i => comboK (op (t.cfg i)) t.s t.k x (t.w i)) := by
  have h := (fan_duet t.pr t.one_le t.order t.fee).apply t.spray j x
  apply ((t.current j x).add (h.mono (by ugrow []))).congr
  exact fun i => (t.deck.and t.one_le).mono fun hd => combo_eq (w := t.w i) hd.1 hd.2 _ _

variable [KitSymOK] [ResidualSym] [ResidualSymOK]

lemma combo_front (j : ℕ) (x : Hy ESU) :
    Ctrl loss t.δ (t.H j x * (t.D x / t.s.R))
      (fun i => comboK (op (t.cfg i)) t.s t.k x (t.w i) -
        front t.s (singlePrim t.s t.k) x (t.w i)) := by
  have h := (fan_duet t.pr t.one_le t.order t.fee).freeze t.spray j x
  have c := (t.freeze_current j x).add (h.mono (by ugrow []))
  have r := t.art_tilt t.singleError_coat j x
  apply ((c.mono ?_).add (r.mono ?_)).congr
  · intro i
    filter_upwards [t.deck, t.one_le, t.reading i, t.here i] with m hd hk hr he
    rw [combo_eq (w := t.w i) hd hk, sub_add_sub_comm,
      eq_sub_iff_add_eq.mpr (hr.single _ he x).symm, sub_sub_eq_add_sub, add_sub_right_comm]
    rfl
  · ugrow [t.Rle, t.Rpos]
  · ugrow [t.aperture_cube, t.Rpos]

lemma single_along (j : ℕ) (x : Hy ESU)
    {u : Hy (Bool → ℝ → Tip)} {r L : Hy ℝ} (hp : Pass t.toStroke u r L) :
    let g : Hy (Tip → Col) := art t.s (singlePrim t.s t.k) x
    (∀ i, Ev (DifferentiableAt ℝ (fun τ => g (u i τ)) r)) ∧
    Ctrl loss t.δ (t.H j x * (t.D x / t.s.R) * L)
      (fun i => comboK (op (t.cfg i)) t.s t.k x (t.w i) -
        deriv (fun τ => g (u i τ)) r) := by
  obtain ⟨d,h⟩ := t.along t.singlePrim_coat j x hp
  refine ⟨d, (((t.combo_front j x).mono ?_).add (h.mono ?_)).congr
    (fun _ => .of_forall (sub_add_sub_cancel _ _ _).symm)⟩
  · ugrow [hp.big]
  · ugrow [t.Rle, t.Rpos]

end

/-! #### Pairing two rays -/

variable [StirAPI] (j : ℕ) (i : Bool) {o : Hy (Option ℝ)} (ho : Ev (testable t.k o))
include ho

lemma pair {v : Hy Tip} (hv : Ev (On (solder (t.cfg i)) v)) :
    ‖pairedK o t.s t.k v (t.w i)‖ ≲[loss] t.H j v.y / t.k := by
  have h := ((socket_stamp t.one_le ho).duet t.δ).apply t.spray j v.y
  have c := dot (t.law.charge_bound hv) (h.side i)
  refine Budget.Bound.trans (.norm_ev_eq ?_) (c.trans (by ugrow []))
  exact (t.deck.and t.one_le).mono fun h => paired_eq (w := t.w i) h.1 h.2 _ _

variable [KitSymOK] [ResidualSym] [ResidualSymOK]

def shade (v : Hy Tip) : Hy ℝ :=
  t.H j v.y * (‖v.n - t.n i‖ + t.D v.y / t.s.R)

/-- Paired principal calculation: freeze both the charge and the operator;
the latter costs a distance factor, the former also a ray tangent difference. -/
lemma pair_front {v : Hy Tip} (hv : Ev (On (solder (t.cfg i)) v)) :
    ‖pairedK o t.s t.k v (t.w i) - front t.s (pairPrim t.s t.k o) v.y (t.w i)‖ ≲[loss]
      t.shade j i v / t.k := by
  have d := (socket_stamp t.one_le ho).duet t.δ
  have m : ‖charge v - charge (t.w i)‖ ≲[loss] ‖v.n - t.n i‖ + cdist v.y t.y :=
    t.law.move hv (t.onCone i)
  have h := dot m ((d.apply t.spray j v.y).side i)
  have f := dot (t.chargeCtrl.side i) ((d.freeze t.spray j v.y).side i)
  have r := (t.art_tilt (t.pairError_coat ho) j v.y).side i
  unfold shade
  refine Budget.Bound.trans (.norm_ev_eq ?_)
    (((h.trans ?_).norm_add (f.trans ?_)).norm_add (r.trans ?_))
  · filter_upwards [t.deck, t.one_le, t.reading i] with m hd hk hr
    exact reweigh (paired_eq (w := t.w i) hd hk _ _) (hr.pair _ _)
  · have : cdist v.y t.y ≲ t.D v.y := by
      have hn : Ev (0 ≤ cdist v.y t.y) := .of_forall (cdist_nonneg ..)
      unfold Site.D; ugrow [t.pos, hn]
    ugrow [this, t.Rle, t.Rpos, t.Dpos v.y]
  · ugrow [t.Rle, t.Rpos, t.Dpos v.y]
  · ugrow [t.aperture_cube, t.Rpos, t.Dpos v.y]

lemma pair_first {u : Hy (ℝ → Tip)} {r : Hy ℝ} (ha : Ev (Advances u r))
    (hv : Ev (On (solder (t.cfg i)) (u r))) :
    let g : Hy (ℝ → ℂ) := fun τ => art t.s (pairPrim t.s t.k o) (u τ).y (t.w i)
    Ev (DifferentiableAt ℝ g r) ∧
    ‖pairedK o t.s t.k (u r) (t.w i) + deriv g r‖ ≲[loss] t.shade j i (u r) / t.k := by
  obtain ⟨d,h⟩ := t.first (t.pairPrim_coat ho) j i ha (t.law.time hv) (t.law.tangent hv)
  refine ⟨d, Budget.Bound.trans (.norm_ev_eq ?_)
    ((t.pair_front j i ho hv).norm_add (h.trans ?_))⟩
  · exact .of_forall (by intro; rw [← add_assoc, sub_add_cancel])
  · unfold shade; ugrow [t.Rle, t.Rpos, t.Dpos (u r).y]

lemma pair_second {v : Hy Tip} (hv : Ev (On (solder (t.cfg i)) v))
    {u : Hy (Bool → ℝ → Tip)} {r L : Hy ℝ} (hp : Pass t.toStroke u r L) :
    let g : Hy (ℝ → ℂ) := fun τ => art t.s (pairPrim t.s t.k o) v.y (u i τ)
    Ev (DifferentiableAt ℝ g r) ∧
    ‖pairedK o t.s t.k v (t.w i) - deriv g r‖ ≲[loss] t.shade j i v / t.k * L := by
  obtain ⟨d,h⟩ := t.along (t.pairPrim_coat ho) j v.y hp
  refine ⟨d i, ((t.pair_front j i ho hv).trans ?_).norm_gap_trans ((h.side i).trans ?_)⟩
  · ugrow [hp.big]
  · unfold shade; ugrow [t.Rle, t.Rpos, t.Dpos v.y]

end Test

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier
