module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ReflectPastDegreeAPIContinuous
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsConormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagPhaseBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.SlotsSessions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPINorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules

/-!
# Ray entries

Compare ADS Xray. We analyze one dyadic pair of the density as
a net of weighted rays. Its credit (sum of costs in the time-path norm)
is paid for using that norm's algebra and square-sum properties. On
the portion crossing a test tube we profit from dispersion of either wave.

Also, the packet of a wave is tiny if:

* the wave vanishes (up to negligible errors) on the local galaxy;
* its spectrum is confined to a sufficiently low band.

Indeed, by cropping or projecting we can replace the wave by one
with negligible X norm.

This proves `EntryAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed

/-! ## Paying the band multiplier -/

section
open LocalScale

def rideFee (M : ℝ) := cutoffFee * (1 + M)

theorem rideFee_pos {M} (h : 0 < M) : 0 < rideFee M :=
  mul_pos (zero_lt_one.trans_le one_le_cutoffFee) (by positivity)

theorem RideLaw.clipped [StagePt] {g p q M} (h : RideLaw g p q M)
    {s x} (hr : Ride g s x) (hp : 0 < p) (hM : 0 < M)
    {R tc : ℝ} {a : ℝ → ℝ} (ha : ShortPath tc R cutoffFee a) :
    ShortPath tc R (rideFee M * p) (fun t => a t * rideWeight p q s x t) where
  radius := ha.radius
  smooth := ha.smooth.mul (h.c1 hr)
  supp t ht := ha.supp _ (left_ne_zero_of_mul ht)
  bound t := by
    rw [norm_mul]
    have hc := zero_le_one.trans one_le_cutoffFee
    exact (mul_le_mul (ha.bound t) (h.bound hr t) (abs_nonneg _) hc).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hc (le_add_of_nonneg_right hM.le)) hp.le)
  deriv_bound t := by
    rw [deriv_fun_mul (ha.path.differentiable t) ((h.c1 hr).differentiable one_ne_zero t)]
    have hc := zero_le_one.trans one_le_cutoffFee
    have ha' := (ha.bound t).trans (le_div_self hc ha.radius.1 ha.radius.2)
    have hb := div_nonneg hc ha.radius.1.le
    apply (norm_add_le ..).trans
    rw [norm_mul, norm_mul]
    apply (add_le_add
      (mul_le_mul (ha.deriv_bound t) (h.bound hr t) (abs_nonneg _) hb)
      (mul_le_mul ha' (h.deriv hr t) (abs_nonneg _) hb)).trans
    unfold rideFee; apply le_of_eq; ring

end

/-! ## Page geometry and leaf cost -/

def turn (r : Rake) : Equiv.Perm r.Label where
  toFun l := (l.1, -l.2.1, l.2.2)
  invFun l := (l.1, -l.2.1, l.2.2)
  left_inv l := by dsimp; rw [Sense.neg_neg]
  right_inv l := by dsimp; rw [Sense.neg_neg]

def pathOf (r : Rake) (l : r.Label) (t : ℝ) := (r.center t l, r.mom t l)

abbrev roll [RakePt] (e : Event) (p : ℝ) := (patch e).frame p

abbrev rows [RakePt] [Period] (e : Event) (p : ℝ) (x : Wave) :=
  (patch e).packet (roll e p) x

section
variable [Period] [RakePt] [StagePt]
section
variable (e : Event) (p q : ℝ) (x y : Wave)

local notation "r" => roll e p
local notation "R" => e.tile.R

def pageLine (l : (r).Label) : Strand := ⟨labelPath r l, labelWeight (patch e) r l p q x y⟩

structure Page (g : Ray.Metric) (M : ℝ) : Prop where
  good : Ray.Good g
  radius : R ∈ Ioc 0 1
  pos : 0 < p
  frame : (r).Structured p R e.center.1
  ride (l : (r).Label) : Ride g ((r).side l) (pathOf r l)
  fee : 0 < M
  law : RideLaw g p q M

theorem entry_eq : entry e p q x y =
    (Finset.univ : Finset (r).Label).toList.map (pageLine e p q x y) := by
  rw [entry]; rfl

theorem entry_integral (K : ESU → S2 → ℂ) :
    (entry e p q x y).integral K = hintegral volume fun t =>
      (patch e).cutoff t ^ 2 • densityPair r p q x y t (fun ya => K (t, ya.1) ya.2) := by
  rw [Net.integral, entry_eq, List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_apply, Strand.integral, ← map_sum]
  congr 1
  funext t
  simp only [Finset.sum_apply, pageLine, labelWeight, labelPath, smul_mul_assoc, densityPair,
    Finset.smul_sum, smul_smul]

omit [StagePt] in
theorem rows_apply {U : Set (r).Label} {l} (hl : l ∈ U) (t : ℝ) :
    rows e p x U t l = (patch e).cutoff t • (r).coeff x t l := by
  unfold rows LocalScale.packet
  change (patch e).cutoff t • U.indicator ((r).coeff x t).ofLp l = _
  rw [indicator_of_mem hl]

end

namespace Page

variable {e : Event} {p q : ℝ} {x y : Wave} {g : Ray.Metric} {M : ℝ} (h : Page e p q g M)

local notation "r" => roll e p
local notation "R" => e.tile.R
include h

def tax (M : ℝ) := √2 * (2 * rideFee M) * √2

omit [Period] in
theorem tax_nonneg : 0 ≤ tax M := by
  have := rideFee_pos h.fee
  unfold tax; positivity

theorem line_supp (x y) (l) : Function.support (pageLine e p q x y l).weight ⊆ (patch e).time := by
  intro t ht
  refine (patch e).cutoff_supp h.radius.1 _ fun hz => ht ?_
  simp only [pageLine, labelWeight, hz, sq, zero_mul, zero_smul]

variable {U U' : Set (roll e p).Label} (hx : Tpath (rows e p x U)) (hy : Tpath (rows e p y U'))
include hx hy

theorem toll {l} (hl : l ∈ U) (hl' : turn (r) l ∈ U') :
    Tpath (pageLine e p q x y l).weight ∧
    (pageLine e p q x y l).cost e ≤ tax M * p *
      (T R (fun t => rows e p x U t l) * T R (fun t => rows e p y U' t (turn (r) l))) := by
  let s : LocalScale := ⟨e.center, 2 * R⟩
  have hR := h.radius.1
  have ha := s.cutoff_shorter h.radius (show R ≤ 2 * R by rarith [hR])
    (show 2 * R ≤ _ by rarith [hR])
  let f := rideWeight p q ((r).side l) (pathOf (r) l)
  have hb := h.law.clipped (h.ride l) h.pos h.fee ha
  have he : (pageLine e p q x y l).weight =
      (fun t => s.cutoff t * f t) •
      ((fun t => rows e p x U t l) * fun t => rows e p y U' t (turn (r) l)) := by
    funext t
    rw [Pi.smul_apply', Pi.mul_apply, rows_apply _ _ _ hl, rows_apply _ _ _ hl',
      smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    have he : s.cutoff t * f t * ((patch e).cutoff t * (patch e).cutoff t) =
        (patch e).cutoff t ^ 2 * f t := by
      by_cases ht : (patch e).cutoff t = 0
      · rw [ht, sq, zero_mul, mul_zero, zero_mul]
      have hs : s.cutoff t = 1 := s.cutoff_one (mul_pos zero_lt_two hR)
        (((patch e).cutoff_supp hR t ht).trans
          (show 0.001 * R ≤ 0.0005 * (2 * R) by rw [← mul_assoc]; norm_num))
      rw [hs, one_mul, sq, mul_comm]
    rw [mul_assoc, he]; rfl
  rw [Strand.cost, he]
  have hxy := (hx.component l).mul (hy.component (turn (r) l))
  refine ⟨hb.path.smul hxy, (T_smul_fun _ hb.path hxy R).trans ?_⟩
  have hm := mul_le_mul_of_nonneg_left
    ((T_le_atom _ hb.path).trans hb.atom) (Real.sqrt_nonneg 2)
  apply (mul_le_mul hm (T_mul R (hx.component l) (hy.component (turn (r) l)) R)
    (T_nonneg ..) ((mul_nonneg (Real.sqrt_nonneg _) (T_nonneg ..)).trans hm)).trans
  unfold tax; exact le_of_eq (by ring)

omit [Period] [StagePt] [RakePt] h hx hy in
private theorem filter_eq (n : Net) (f : Strand → Bool) :
    Net.credit (n.filter f) e = (n.map fun w => if f w then w.cost e else 0).sum := by
  unfold Net.credit
  induction n with
  | nil => rfl
  | cons w n ih =>
    cases h : f w <;> simp [h, ih]

theorem credit_filter (f : Strand → Bool)
    (hf : ∀ l, f (pageLine e p q x y l) → l ∈ U ∧ turn r l ∈ U') :
    Net.credit ((entry e p q x y).filter f) e ≤
      tax M * p * (T R (rows e p x U) * T R (rows e p y U')) := by
  rw [filter_eq, entry_eq, List.map_map, Finset.sum_map_toList]
  let a l := T R (fun t => rows e p x U t l)
  let b l := T R (fun t => rows e p y U' t l)
  have ht := mul_nonneg h.tax_nonneg h.pos.le
  apply le_trans (b := tax M * p * ∑ l, a l * b (turn r l))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [Function.comp_apply]
    split
    · rename_i hf'
      exact (h.toll hx hy (hf l hf').1 (hf l hf').2).2
    · exact mul_nonneg ht (mul_nonneg (T_nonneg ..) (T_nonneg ..))
  refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt ..).trans ?_) ht
  rw [Equiv.sum_comp (turn r) (fun l => (b l)^2)]
  exact mul_le_mul (T_components _ hx) (T_components _ hy) (Real.sqrt_nonneg _) (T_nonneg ..)

omit hx hy

theorem full [Ray.FlowTheory] (hx : Tpath (rows e p x univ)) (hy : Tpath (rows e p y univ)) :
    (entry e p q x y).Good e (Ray.flow g) ∧
    (entry e p q x y).credit e ≤ tax M * p *
      (T R (rows e p x univ) * T R (rows e p y univ)) := by
  constructor
  · rw [entry_eq]
    intro w hw
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hw
    exact ⟨(h.toll hx hy (mem_univ l) trivial).1.diff, h.line_supp ..,
      fun t _ => (h.ride l).follow h.good e.center.1 t⟩
  · simpa using h.credit_filter hx hy (fun _ => true) (fun _ _ => ⟨trivial,trivial⟩)

end Page
end

theorem page_credit_nn (n : Net) (e) : 0 ≤ n.credit e := by
  unfold Net.credit
  induction n with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (T_nonneg ..) ih

section
variable [Request] [Design]

section
variable [Moment] [RakePt] [StagePt]

abbrev tubeRows (e : Event) (p : ℝ) (z : ℝ → S3) :=
  (patch e).crossings (roll e p) z cross₂

theorem Page.hits {e p q g M} (h : Page e p q g M) {x y} (z)
    (hx : Tpath (rows e p x (tubeRows e p z))) (hy : Tpath (rows e p y (tubeRows e p z))) :
    ((entry e p q x y).hits e z).credit e ≤ tax M * p *
      (T e.tile.R (rows e p x (tubeRows e p z)) * T e.tile.R (rows e p y (tubeRows e p z))) := by
  classical
  rw [Net.hits]
  apply h.credit_filter hx hy
  intro l hl
  obtain ⟨t,ht,ha,hb⟩ := of_decide_eq_true hl
  refine ⟨⟨⟨t,ht,ha⟩,t,ht,hb⟩,⟨t,ht,?_⟩,t,ht,?_⟩
  · change dist ((roll e p).pos t (-l.2.1) l.1) _ ≤ _
    rw [h.frame.pos_neg]; exact ha
  · change dist ((roll e p).pos t (-l.2.1) l.1) _ ≤ _
    rw [h.frame.pos_neg]; exact hb

end

variable [Scene] [Stage] [Yard] [RakeData]

class Pages : Prop where
  law {e : Hy Event} {p q : Hy ℝ} (h : EntryShape e p q) :
    ∃ M : ℝ, Ev (Page e p q Yard.dome M)

theorem pages [Kit] [Pace] [YardOptics] [Soft.Geo.Match] [CovSizeAPI] [CutAPI]
    [Ray.FlowTheory] [Ray.ShortTheory] [RakeBasic] [RakeDynamics] : Pages where
  law {e p q} h := by
    obtain ⟨M,hM,hr⟩ := rideLaw_ev
    refine ⟨M, ?_⟩
    filter_upwards [hr, YardOptics.circ.close.good, h.scale.p_pos, h.pos, h.scale.R_pos,
      h.scale.R_le, RakeBasic.structured h.scale e.center.1, RakeDynamics.rays h.scale e.center.1]
      with _ hr hg hp hq hR hr' hf hmove
    refine ⟨hg, ⟨hR,hr'⟩, hp, hf, ?_, hM, hr _ _ hp hq⟩
    intro l
    refine ⟨fun t => ?_, fun t u => hmove ..⟩
    have hne : (roll e p).freq e.center.1 l.2.1 l.1 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
        (hf.freq_band _ (by rw [sub_self,abs_zero]; positivity) _ _).1)
    have ht := hg.flow_ne l.2.1 e.center.1 t (p := ((roll e p).pos e.center.1 l.2.1 l.1, _)) hne
    erw [hmove] at ht
    exact ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.pages

namespace EntryShape

variable [Pages]
variable {e : Hy Event} {p q : Hy ℝ} (h : EntryShape e p q)
variable {x y : Hy Wave}
include h

theorem bill [Ray.FlowTheory] (hx : Ev (Tpath (rows e p x univ)))
    (hy : Ev (Tpath (rows e p y univ))) :
    Ev ((entry e p q x y).Good e (Ray.flow Yard.dome)) ∧
    (entry e p q x y).credit e ≲[faint] p *
      (T e.tile.R (rows e p x univ) * T e.tile.R (rows e p y univ)) := by
  obtain ⟨M,hM⟩ := Pages.law h
  refine ⟨?_, .trans (.of_le (.of_forall (page_credit_nn ..)) ?_)
    (.mul (.mul_left (.const (Page.tax M)) .rfl) .rfl)⟩
  · filter_upwards [hM,hx,hy] with _ g a b using (g.full a b).1
  · filter_upwards [hM,hx,hy] with _ g a b using (g.full a b).2

theorem hits (z : Hy (ℝ → S3)) (hx : Ev (Tpath (rows e p x (tubeRows e p z))))
    (hy : Ev (Tpath (rows e p y (tubeRows e p z)))) :
    ((entry e p q x y).hits e z).credit e ≲[faint] p *
      (T e.tile.R (rows e p x (tubeRows e p z)) * T e.tile.R (rows e p y (tubeRows e p z))) := by
  obtain ⟨M,hM⟩ := Pages.law h
  refine .trans (.of_le (.of_forall (page_credit_nn ..)) ?_)
    (.mul (.mul_left (.const (Page.tax M)) .rfl) .rfl)
  filter_upwards [hM,hx,hy] with _ g a b using g.hits z a b

end EntryShape
end

/-! ## Locality: crop to a fixed neighborhood -/

section
variable [Period]

def lord (e : Event) : Pane :=
  Classical.epsilon (fun i => arc (mark i) e.center.1 ≤ 1)

def neighbors (e : Event) : Finset Pane :=
  Finset.univ.filter (fun i => arc e.center.1 (mark i) ≤ 4)

theorem lord_close [PaneAPI] (e) : arc (mark (lord e)) e.center.1 ≤ 1 := by
  obtain ⟨i,hi⟩ := mark_near e.center.1
  refine @Classical.epsilon_spec Pane (fun i => arc (mark i) e.center.1 ≤ 1) ⟨i, ?_⟩
  rw [arc_comm]
  exact hi.trans (by linarith [paneStep_le])

theorem neighbors_one [GalaxyAPI] {e : Event} {t : ℝ} (ht : arc t e.center.1 ≤ 3) :
    quiltFn (neighbors e) t = 1 := by
  apply quiltFn_one
  intro j hj
  rw [arc_comm] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (arc_triangle _ t _).trans (by rarith [ht, hj])⟩

end

section
variable [Request] [Design] [Scene]

theorem close_galaxy {i j : HPane} (h : arc (mark i) (mark j) ≲ 1) : Galaxy i j :=
  h.trans (by
    simpa only [Real.rpow_zero] using
      (win_pow (by norm_num : (-0.5 : ℝ) < 0)).bound)

theorem neighbors_moot [PaneAPI] [GalaxyAPI] {e : Hy Event}
    {I : Type} [Fintype I] {x : Hy (CField I)}
    (hx : Ev (Fits 1 x)) (ha : Agree x 0 (lord e)) :
    Moot (quilt (neighbors e) x) := by
  simp only [quilt_sum, MatOp.sum_ap]
  refine (RBall.hsum_const (r := 1) ?_).trans ?_
  · intro j hj
    have hg : Galaxy (lord e) j :=
      close_galaxy ((arc_tri_bound _ e.center.1 _).trans (.add
        (.of_le (.of_forall (arc_nonneg ..)) (.of_forall (lord_close _)))
        (.trans (.of_le (.of_forall (arc_nonneg ..))
          (hj.mono fun h => (Finset.mem_filter.mp h).2)) (.const 4))))
    simpa only [sub_zero] using (ha.center hg).moot_tile (by simpa only [sub_zero])
  · simp only [mul_one]
    exact .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (mark_count _ (by norm_num)))) (.const _)

/-! ## Admissible inputs and negligible packets -/

def paper (x : Hy Wave) : Prop :=
  OBall coarse (full 2) x 1

namespace paper

theorem of_acceptable [ConAPI] [JointAPI] {x : Hy RunField}
    (hx : Acceptable x) : paper (wavePart x) := by
  have hw := (hx.motif.lower (j := 2) (by decide)).temp
  norm_num at hw
  exact oball_full_of_cone (by norm_num) hx.cone (rball_wave (tempFreq 2) hw)

variable {x : Hy Wave} (hx : paper x)
include hx

theorem fits : Ev (Fits (full 2) x) := RBall.fits hx

theorem one : OBall coarse (full 1) x 1 :=
  RBall.wmono hx fun i => .of_le (.of_forall ((full 1).pos i).le)
    (.of_forall (full.mono one_le_two i))

theorem ball : OBall coarse 1 x 1 :=
  RBall.wmono hx.one fun i => .of_le (.of_forall zero_le_one)
    (.of_forall (full.one_le zero_le_one i))

theorem quilted [GalaxyAPI] [RoughAPI] (s : [UIdx] → Finset Pane) : paper (quilt s x) := by
  have h := (smooth_quilt (I := WaveIx) coarse s).shift.bound 2
  simp only [add_zero, Lane.wt_F] at h
  simpa only [paper, one_mul] using h.ap hx

end paper

theorem agree_wave [SplitDeepAPI] [GalaxyAPI] [BrightSky] {x : Hy RunField} {i : HPane}
    (hx : OBall coarse 1 x 1) (ha : Agree x 0 i) : Agree (wavePart x) 0 i := by
  simpa only [map_zero] using ha.op deep_sumLeft
    (.of_mbd (.of_forall (mbd_sumLeft 1))) (by simpa only [sub_zero])

def remainder [Period] {I : Type} (q : ℝ) (x : CField I) : CField I :=
  fun j => if q < lam j.1 then x j else 0

theorem confined_wave {x : Hy RunField} {q : Hy ℝ} (hx : Confined lam q x) :
    Confined lam q (wavePart x) := by
  have hx : Moot (remainder q x) := hx
  change Moot (remainder q (wavePart x))
  refine (rball_wave 1 hx).congr (.of_forall ?_)
  intro i
  funext j
  rw [wavePart, sumLeft, MatOp.reindex_ap, remainder, remainder, MatOp.reindex_ap]

theorem paper.remainder_ok {x : Hy Wave} (hx : paper x) (q : Hy ℝ) :
    paper (remainder q x) := by
  obtain ⟨r,h,hr⟩ := hx
  refine ⟨r, h.mono fun hx => hx.of_le fun j => ?_, hr⟩
  dsimp only [remainder]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

end

section
variable [Period] [RakePt] {e : Event} {p : ℝ}

private theorem rows_quilt [GalaxyAPI] [TimeAPI] (he : e.tile.R ∈ Ioc 0 1)
    {x} (hx : Fits 1 x) (U) :
    rows e p (quilt (neighbors e) x) U = rows e p x U := by
  funext t
  simp only [rows, LocalScale.packet]
  by_cases h : (patch e).cutoff t = 0
  · simp only [h, zero_smul]
  have ht : |t - e.center.1| ≤ 0.001 * e.tile.R := (patch e).cutoff_supp he.1 _ h
  have hn : quiltFn (neighbors e) t = 1 :=
    neighbors_one ((arc_le ..).trans (by linarith only [he.2, ht]))
  have hs := quilt_shutter (neighbors e)
  have hq : atTime (quilt (neighbors e) x) t = atTime x t := by
    rw [quilt, atTime_scalarOp_time (a := fun t => quiltFn (neighbors e) t) _ _
      (sliceable_of_one hx), hn, Complex.ofReal_one, one_smul]
    · exact fun _ => congrArg _ (hs.periodic _)
    · exact ((Complex.ofRealCLM.contDiff.comp hs.smooth).differentiable (by simp))
  rw [Rake.coeff_apply, hq, Rake.coeff_apply]

private theorem rows_remainder (hr : (roll e p).Tight p) (x) {a} (ha : a < p / 2^22) (U) :
    rows e p (remainder a x) U = rows e p x U := by
  funext t
  have he : (roll e p).matrix t (atTime (remainder a x) t) = (roll e p).matrix t (atTime x t) := by
    funext l
    rw [MatOp.ap_eq, MatOp.ap_eq, pair, pair]
    congr 1
    funext k
    rw [MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply]
    by_cases hk : ((roll e p).matrix t).get l k = 0
    · rw [hk, zero_mul, zero_mul]
    have hb := ha.trans_le (hr.matrix_support _ _ _ hk).1
    rw [atTime_apply, atTime_apply]
    have hf : (fun n => fiber n (remainder a x) k) = fun n => fiber n x k := by
      funext n
      rw [fiber_apply, remainder, ite_eq_left (hb.trans_le (slam_le_lam (n,k.1))), fiber_apply]
    rw [hf]
  simp only [rows, LocalScale.packet, Rake.coeff_apply, he]

end

section
variable [Request] [Design] [Scene]

def Quiet (e : Hy Event) (p : Hy ℝ) (x : Hy Wave) :=
  Agree x 0 (lord e) ∨ ∃ a : Hy ℝ, Ev (a < p / 2^22) ∧ Confined lam a x

variable [Kit] [RakeData]

structure Due (e : Hy Event) (p : Hy ℝ) (x : Hy Wave)
    (U : [UIdx] → Set (roll e p).Label) : Prop where
  path : Ev (Tpath (rows e p x U))
  price : T e.tile.R (rows e p x U) ≲[faint] X opPath x
  tiny (h : Quiet e p x) : T e.tile.R (rows e p x U) ≺[coarse] 1

class Dues : Prop where
  paper_in {x : Hy RunField} (hx : Acceptable x) : paper (wavePart x)
  crude {x : Hy Wave} (hx : paper x) : X opPath x ≲[coarse] 1
  rows_due {e : Hy Event} {p : Hy ℝ} {x : Hy Wave}
    (h : RakeScale p e.tile.R) (hx : paper x)
    (U : [UIdx] → Set (roll e p).Label) : Due e p x U

theorem dues [ConAPI] [JointAPI] [PaneAPI] [GalaxyAPI] [RoughAPI] [TimeAPI]
    [RakeTransfer] [GraphAPI] [RakeBasic] : Dues where
  paper_in := paper.of_acceptable
  crude hx := X_le_full hx.one
  rows_due {e p x} h hx U := by
    obtain ⟨ht,hcost,_⟩ := packet_est (patch e) h hx.fits U
    refine ⟨ht,hcost,?_⟩
    have red (y : Hy Wave) (hy : paper y) (hm : Moot y) (he : Ev (rows e p y U = rows e p x U)) :
        T e.tile.R (rows e p x U) ≺[coarse] 1 := by
      have hs := X_small hy.one (strict_of_little_one hm.norm)
      have hz : T e.tile.R (rows e p y U) ≲[faint] X opPath y :=
        (packet_est (patch e) h hy.fits U).2.1
      have he : Ev (T e.tile.R (rows e p y U) = T e.tile.R (rows e p x U)) :=
        he.mono fun he => congrArg (T _) he
      price [he,hs,hz.mono (Budget.subpow_le_poly ..)]
    rintro (ha | ⟨a,hlo,ha⟩)
    · refine red _ (hx.quilted (neighbors e)) (neighbors_moot hx.ball.fits ha) ?_
      filter_upwards [hx.ball.fits,h.R_pos,h.R_le] with i hx h₁ h₂
      exact rows_quilt ⟨h₁,h₂⟩ hx U
    · refine red _ (hx.remainder_ok a) ha ?_
      filter_upwards [RakeBasic.structured h e.center.1,hlo] with i hr ha
      exact rows_remainder hr.toTight x ha U

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.dues

/-! ## Entry interface -/

omit [RakeData] in
theorem playing_cost {i : HPane} {x : Hy RunField} (hx : Player i x) :
    X opPath (wavePart x) ≲[faint] 1 :=
  .trans (.of_le (.of_forall (Xr_nonneg ..)) (.of_forall (X_le_DNorm _))) hx.bound

variable [Stage] [Yard] [Pages] [Dues]

namespace EntryShape

variable {e : Hy Event} {p q : Hy ℝ} (h : EntryShape e p q)
include h
variable {x y : Hy Wave}

theorem pay [Ray.FlowTheory] (hx : paper x) (hy : paper y) :
    Ev ((entry e p q x y).Good e (Ray.flow Yard.dome)) ∧
    (entry e p q x y).credit e ≲[faint] p * (X opPath x * X opPath y) := by
  have dx := Dues.rows_due h.scale hx univ
  have dy := Dues.rows_due h.scale hy univ
  obtain ⟨hg,hb⟩ := h.bill dx.path dy.path
  exact ⟨hg,hb.trans (.mul .rfl (dx.price.mul dy.price))⟩

omit [Stage] [Yard] [Pages] in
private theorem crude (hx : paper x) :
    T e.tile.R (rows e p x univ) ≲[coarse] 1 :=
  ((Dues.rows_due h.scale hx univ).price.mono (Budget.subpow_le_poly ..)).trans (Dues.crude hx)

theorem tiny [Ray.FlowTheory] (hx : paper x) (hy : paper y)
    (hz : Quiet e p x ∨ Quiet e p y) :
    (entry e p q x y).credit e ≺[coarse] 1 := by
  have dx := Dues.rows_due h.scale hx univ
  have dy := Dues.rows_due h.scale hy univ
  have hb := (h.bill dx.path dy.path).2.mono (Budget.subpow_le_poly ..)
  rcases hz with hz|hz
  · price [hb,dx.tiny hz,h.crude hy,h.scale.p_poly]
  · price [hb,dy.tiny hz,h.crude hx,h.scale.p_poly]

variable [Pace] [Span] {i : HPane}
open scoped Years.TimePrice RM.BudgetPrice

omit [Stage] [Yard] [Pages] in
private theorem discount (hs : Session i (patch e) p)
    (hx : paper x) (hd : Dispersed i x ∨ Quiet e p x)
    {z : Hy (ℝ → S3)} (hz : Ev ((patch e).Speed z cross₂)) :
    T e.tile.R (rows e p x (tubeRows e p z)) ≲[faint] N ^ (-cross₂ / 10^8) := by
  rcases hd with hd | hd
  · exact hd.cross _ _ hs _ _ (.inr rfl) hz
  · have hc := (Dues.rows_due h.scale hx (tubeRows e p z)).tiny hd
    have hk : 1 ≲[coarse] N ^ (-cross₂ / 10^8) := by
      unfold cross₂
      price []
    have hs : Ev (|T e.tile.R (rows e p x (tubeRows e p z))| ≤ |N ^ (-cross₂ / 10^8)|) := by
      price [hc,hk]
    price [hs]

theorem spread (hs : Session i (patch e) p)
    (hx : paper x) (hy : paper y)
    (hx' : X opPath x ≲[faint] 1) (hy' : X opPath y ≲[faint] 1)
    (hd : (Dispersed i x ∨ Quiet e p x) ∨ (Dispersed i y ∨ Quiet e p y)) :
    Spread e (entry e p q x y) p := by
  intro z hz
  have dx := Dues.rows_due h.scale hx (tubeRows e p z)
  have dy := Dues.rows_due h.scale hy (tubeRows e p z)
  refine (h.hits z dx.path dy.path).trans (.mul .rfl ?_)
  rcases hd with hd | hd
  · exact .mul_right (h.discount hs hx hd hz) (dy.price.trans hy')
  · exact .mul_left (dx.price.trans hx') (h.discount hs hy hd hz)

omit [Stage] [Yard] [Pages] [Dues] in
private theorem lively (hard : N ^ (4 * zed) ≲[faint] p)
    {a : Hy RunField} (ha : Lively i a) :
    Dispersed i (wavePart a) ∨ Quiet e p (wavePart a) := by
  rcases ha.either with hc | hd
  · refine .inr (.inr ⟨_, ?_, confined_wave hc⟩)
    price [hard, h.scale.p_pos]
  · exact .inl hd.1

end EntryShape

theorem entryAPI [Ray.FlowTheory] [Pace] : EntryAPI where
  integral := .of_forall (entry_integral · · · · · ·)
  credit h _ _ hx hy := by
    obtain ⟨hg,hb⟩ := h.pay (Dues.paper_in hx.toAcceptable) (Dues.paper_in hy.toAcceptable)
    exact ⟨hg,hb.trans (.mul_right .rfl (.mul_left (playing_cost hx) (playing_cost hy)))⟩
  spread h hs _ _ hx hy hg :=
    h.spread hs (Dues.paper_in hx.toAcceptable) (Dues.paper_in hy.toAcceptable)
      (playing_cost hx) (playing_cost hy) (hg.imp Or.inl Or.inl)
  lively h hs hard _ _ hx hy hg :=
    h.spread hs (Dues.paper_in hx.toAcceptable) (Dues.paper_in hy.toAcceptable)
      (playing_cost hx) (playing_cost hy) (hg.imp (h.lively hard) (h.lively hard))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.entryAPI

end

/-! ## More facts about entry integrals

For use in constructing the potentials.
-/

abbrev Surface := ESU → S2 → ℂ

variable [Period] [StagePt] [RakePt]

section
variable (e : Event) (p q : ℝ)

/-- Integrand in the net test. -/
def pulse (x y : Wave) (K : Surface) (t : ℝ) :=
  (patch e).cutoff t ^ 2 • densityPair (roll e p) p q x y t (fun ya => K (t, ya.1) ya.2)

theorem pulse_support (he : 0 < e.tile.R) (x y K) :
    Function.support (pulse e p q x y K) ⊆ (patch e).time := by
  intro t ht
  exact (patch e).cutoff_supp he _ fun hz => ht (by rw [pulse,hz,sq,zero_mul,zero_smul])

theorem entry_pulse (x y K) :
    (entry e p q x y).integral K = hintegral volume (pulse e p q x y K) :=
  entry_integral ..

theorem entry_add (x x' y K) :
    (entry e p q (x + x') y).integral K =
      (entry e p q x y).integral K + (entry e p q x' y).integral K := by
  rw [entry_pulse, entry_pulse, entry_pulse, ← map_add]
  congr 1
  funext t
  simp only [Pi.add_apply, pulse, densityPair, map_add, PiLp.add_apply, add_mul, smul_add,
    Finset.sum_add_distrib]

theorem entry_smul (c : ℂ) (x y K) :
    (entry e p q (c • x) y).integral K = c • (entry e p q x y).integral K := by
  rw [entry_pulse, entry_pulse, ← map_smul]
  congr 1
  funext t
  rw [Pi.smul_apply, pulse, pulse, smul_comm c, densityPair, densityPair]
  simp only [map_smul, Pi.smul_apply, PiLp.smul_apply, smul_mul_assoc,
    smul_comm c (_ : ℝ), Finset.smul_sum]

theorem pulse_eq (x y K t) :
    pulse e p q x y K t =
      let r := roll e p
      (patch e).cutoff t ^ 2 • ∑ l : r.Label,
        rideWeight p q (r.side l) (pathOf r l) t •
          (r.coeff x t l * r.coeff y t (turn r l) *
            K (t,(labelPath r l t).1) (labelPath r l t).2) := rfl

end

omit [Period] [RakePt] [StagePt] in
theorem turn_turn (r : Rake) (l) : turn r (turn r l) = l := (turn r).left_inv l

namespace Page

variable {e : Event} {p q : ℝ} {g : Ray.Metric} {M : ℝ}
variable (h : Page e p q g M)

local notation "r" => roll e p

include h

omit [Period] in
theorem label_turn (l t) : labelPath r (turn r l) t = labelPath r l t := by
  simp only [labelPath, turn, Equiv.coe_fn_mk, h.frame.pos_neg, h.frame.freq_neg, direction,
    Sense.val_neg, neg_smul, smul_neg, neg_neg]

omit [Period] in
theorem weight_turn (l t) :
    rideWeight p q ((r).side (turn r l)) (pathOf r (turn r l)) t =
      rideWeight p q ((r).side l) (pathOf r l) t := by
  simp only [rideWeight, pathOf, turn, Equiv.coe_fn_mk, Rake.center, Rake.mom, Rake.side,
    h.frame.pos_neg, h.frame.freq_neg, band_neg]

theorem pulse_symm (x y K t) :
    pulse e p q x y K t = pulse e p q y x K t := by
  simp only [pulse_eq]
  rw [← Equiv.sum_comp (turn r)]
  simp only [turn_turn, h.weight_turn, h.label_turn]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [mul_comm ((r).coeff x t (turn r l))]

theorem entry_symm (x y K) :
    (entry e p q x y).integral K = (entry e p q y x).integral K := by
  rw [entry_pulse, entry_pulse, funext (h.pulse_symm x y K)]

variable [TimeAPI] [BaseAPI]

theorem coeff_cbar {x} (hx : Fits 1 x) (t l) :
    (r).coeff (cbar x) t l = conj ((r).coeff x t (turn r l)) := by
  rw [Rake.coeff_apply, Rake.coeff_apply]
  apply h.frame.conj_readFiber
  · exact (Sense.neg_neg _).symm
  intro k
  rw [← atTime_barOp (sliceable_of_one hx), atTime_apply, atTime_apply]
  simp only [fiber_apply, cbar_apply]; rfl

theorem entry_real {x} (hx : Fits 1 x) (hb : cbar x = x)
    {K : Surface} (hk : ∀ y a, conj (K y a) = K y a) :
    conj ((entry e p q x x).integral K) = (entry e p q x x).integral K := by
  have hc t l : conj ((r).coeff x t l) = (r).coeff x t (turn r l) := by
    have he := h.coeff_cbar hx t (turn r l)
    rw [hb, turn_turn] at he
    exact he.symm
  rw [entry_pulse, starRingEnd_apply, ← hintegral_star]
  congr 1
  funext t
  change conj (pulse _ _ _ _ _ _ _) = _
  simp only [pulse_eq, Complex.real_smul, map_mul, Complex.conj_ofReal, map_sum, hc, hk, turn_turn]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [mul_comm ((r).coeff x t (turn r l))]

/-! Continuity, also for families needed when varying the horizon. -/

variable {E : Type} [TopologicalSpace E]

omit h [RakePt] [BaseAPI] [StagePt] in
theorem slice_wet {x : E → Wave} (hx : WContinuousOn (temp 1) x univ)
    {t : E → ℝ} (ht : Continuous t) :
    WContinuousOn 1 (fun z => atTime (x z) (t z)) univ := by
  intro z hz
  have hf := hx.fits hz
  have hw : WLimit 1 (atTime (x z)) (𝓝 (t z)) (atTime (x z) (t z)) :=
    ⟨fits_atTime_one hf _, wtendsto_atTime_one hf _⟩
  let L (a : E) : Wave →ₗ[ℂ] SField WaveIx :=
    (LinearMap.proj (φ := fun _ => SField WaveIx) (t a)) ∘ₗ atTime
  exact (hx z hz).map_var (T := L) (z := 1) (c := 4)
    (Eventually.of_forall fun a => ⟨by norm_num, fun ha => ball_atTime_one ha (t a)⟩)
    (hw.comp (ht.continuousOn z hz))

theorem coeff_wet {x : E → Wave} (hx : WContinuousOn (temp 1) x univ)
    {t : E → ℝ} (ht : Continuous t) (l) :
    Continuous (fun z => (r).coeff (x z) (t z) l) := by
  have hs := h.frame.toTight.matrix_smooth
  simp only [Rake.coeff_apply, WithLp.ofLp_toLp, hs.ap]
  exact continuous_finsetSum _ fun i _ =>
    ((hs.contDiff _ _).continuous.comp ht).mul
      (continuousOn_univ.mp ((slice_wet hx ht).coord i))

variable [Ray.FlowTheory]
omit [BaseAPI] [TimeAPI] [Period] in
theorem label_continuous (l) : Continuous (labelPath r l) := by
  have hr := h.ride l
  have hc := hr.continuous h.good
  refine hc.fst.prodMk ?_
  have hn : l.2.1.val ≠ 0 := abs_pos.mp (l.2.1.abs_val.trans_gt zero_lt_one)
  refine continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (g := sph.toSph) ?_ (hc.snd.const_smul l.2.1.val).continuousAt
  exact sph.continuousAt_toSph (smul_ne_zero hn (hr.ne t))

theorem pulse_wet {x y : E → Wave} (hx : WContinuousOn (temp 1) x univ)
    (hy : WContinuousOn (temp 1) y univ)
    {K : E → Surface} (hk : Continuous (fun z : E × ESU × S2 => K z.1 z.2.1 z.2.2))
    {t : E → ℝ} (ht : Continuous t) :
    Continuous (fun z => pulse e p q (x z) (y z) (K z) (t z)) := by
  simp only [pulse_eq]
  refine (((patch e).cutoff_smooth.continuous.comp ht).pow 2).smul (continuous_finsetSum _ ?_)
  intro l _
  have hc := (h.label_continuous l).comp ht
  exact ((h.law.c1 (h.ride l)).continuous.comp ht).smul
    (((h.coeff_wet hx ht l).mul (h.coeff_wet hy ht _)).mul
      (hk.comp (continuous_id.prodMk ((ht.prodMk hc.fst).prodMk hc.snd))))

omit h [Period] [RakePt] [StagePt] [BaseAPI] [TimeAPI] [Ray.FlowTheory] in
theorem patch_compact (e : Event) : IsCompact (patch e).time := by
  unfold LocalScale.time
  simp only [← Real.dist_eq]
  exact isCompact_closedBall ..

theorem pulse_regular {x y} (hx : Fits (temp 1) x) (hy : Fits (temp 1) y)
    {K : Surface} (hk : Continuous (Function.uncurry K)) :
    Continuous (pulse e p q x y K) ∧ Integrable (pulse e p q x y K) volume := by
  have hc := h.pulse_wet (.const hx) (.const hy) (K := fun _ => K)
    (hk.comp continuous_snd) continuous_id
  exact ⟨hc, hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact
    (patch_compact e) (pulse_support e p q h.radius.1 ..))⟩

theorem entry_wet {x y : E → Wave} (hx : WContinuousOn (temp 1) x univ)
    (hy : WContinuousOn (temp 1) y univ)
    {K : E → Surface} (hk : Continuous (fun z : E × ESU × S2 => K z.1 z.2.1 z.2.2)) :
    Continuous (fun z => (entry e p q (x z) (y z)).integral (K z)) := by
  have he z : (entry e p q (x z) (y z)).integral (K z) =
      ∫ t, pulse e p q (x z) (y z) (K z) t := by
    rw [entry_pulse]
    exact hintegral_eq _ (h.pulse_regular (hx.fits (mem_univ z)) (hy.fits (mem_univ z))
      (K := K z) (hk.comp (continuous_const.prodMk continuous_id))).2
  simp only [he]
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (patch_compact e) ?_ ?_)
  · exact (h.pulse_wet
      (hx.comp continuous_fst.continuousOn (mapsTo_univ ..))
      (hy.comp continuous_fst.continuousOn (mapsTo_univ ..))
      (K := fun z => K z.1) (hk.comp (continuous_fst.fst.prodMk continuous_snd))
      continuous_snd).continuousOn
  · intro z t _ ht
    exact by_contra fun hn => ht (pulse_support e p q h.radius.1 _ _ _ hn)

end Page

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
