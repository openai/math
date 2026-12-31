module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.One.TrainNC
import OAI.MathematicalPhysics.NewtonianGravity.LegNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.One.Straight.Crossing
import OAI.MathematicalPhysics.NewtonianGravity.One.Control
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Window

/-!
# Straight models: prediction and control

Results `Layout.read`, `Layout.straight`, for application in the
construction of links and the true flight transfers.

## Predicting layout references

Use NC computation of the layout data (`Predictable`), supplying
the mass vector and score prefix. Masses themselves need not be
available in NC: we use uniform Lipschitz estimates and transfer to
cheap evaluation. Lipschitz constants can depend on design;
we need no NC uniformity across designs. Together with pose prediction
this gives the actual layouts at both incident legs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Straight

open Filter
open scoped Topology FastNormed FastBox FastBoxCLM

set_option maxSynthPendingDepth 3

section

open Metric Set NC
open Three (hierarchy Knobs)
open Problem (Query Run Outer Seen Readable)
open scoped FastCoord

variable {P : Problem} {α : Type} {S : Late P.Outer α} {q : α → P.Query}

lemma cheap_mass (seen : Seen S q) : Cheap S (fun _ => P.sep) :=
  (P.t.ncAt_sep NCAt.id).cheap seen.mass tendsto_const_nhds

lemma cheap_env (seen : Seen S q) (gain : Cheap S (fun i => (q i).gain)) :
    Cheap S (fun i => env (q i)) :=
  (cheap_mass seen).pair
    (((P.t.ncAt_k NCAt.id P.m_pos).cheap seen.mass tendsto_const_nhds).pair gain)

structure Reading (S : Late P.Outer α) (q : α → P.Query) : Prop where
  bp : P.Blueprints
  posed : P.Posed
  layouts : P.Layouts
  pose : P.PoseCheap
  seen : Seen S q

namespace Reading

variable (h : Reading S q)
include h

lemma prev : Reading S (fun i => (q i).prev) :=
  { h with seen := h.seen.prev }

lemma tk : Tendsto Outer.k S.outer hierarchy :=
  P.outer_k.mono_left h.seen.outer

lemma designs :
    ∀ᶠ o in S.outer, P.BlueprintsAt o.k (P.blueprint o.k) :=
  h.tk.eventually h.bp

lemma discrete :
    Free S (fun i => ((q i).site, (q i).leg)) := by
  apply h.seen.idx.supply
  filter_upwards [h.designs, h.seen.fiber_k] with o ho hk
  intro sm
  have hi := Runs.extra (m := .nc) (hx := sm)
  apply ((ho.predictable.site hi).pair (ho.predictable.leg hi.edge)).congr
  exact hk.mono fun i e => by rw [← e]; rfl

/-! ### Scalar transfer data

Packet: unit change, width, time and full central-data transfer to
this leg. As functions of separated masses, with fixed design,
the last two are uniformly Lipschitz locally, so superaccurate mass
predictions entail superaccurate packet predictions
(`packet_near`). Thus, by `Cheap.transfer`, cheap evaluation of
the packet reduces to NC evaluation from nearby masses and chosen
free discrete inputs. -/

omit h in
def packet (b : P.Query) (μ : Mass (SplitIx P.D.p)) :=
  ((b.gain,
    (P.blueprint b.k).h b.song.c,
    (P.blueprint b.k).time μ b.song.tape (edge b.i)),
    (P.blueprint b.k).full μ b.song.tape (edge b.i) .future)

lemma moderate_of_bound {E : Type} [Norm E] {x : P.Query → E}
    (hx : OuterBound P.queries Query.o x) :
    S.Moderate (fun i => x (q i)) := by
  obtain ⟨B, e⟩ := hx
  exact (.of_le (.proj B) ((h.seen.proj.and (h.seen.query.eventually e)).mono fun i v =>
    v.1.symm ▸ v.2))

lemma packet_bound : S.Moderate (fun i => packet (q i) P.sep) := by
  refine ((h.moderate_of_bound P.gain_compact.bound).pair (.pair ?_
    (h.moderate_of_bound h.layouts.time_unit.bound))).pair ?_
  · refine Late.Moderate.of_bounded_fiber ?_
    filter_upwards [h.designs, h.seen.fiber_k] with o ho hk
    refine ⟨1, hk.mono fun i e => ?_⟩
    rw [e]
    have hw := ho.valid.width (q i).song.c
    have hw₀ : (0 : ℝ) ≤ _ := le_trans (by positivity) hw.1
    rw [Real.norm_of_nonneg hw₀]
    exact hw.2.trans (pow_le_one₀ ho.valid.rate.1.le ho.valid.rate.2.le)
  · refine Late.Moderate.of_bounded_fiber ?_
    filter_upwards [h.designs, h.seen.fiber_k] with o ho hk
    obtain ⟨C, r, u⟩ := ho.valid.uniform
    refine ⟨C, hk.mono fun i e => ?_⟩
    rw [e]
    exact (u.coherent (mem_closedBall_self u.radius.le)).full ..

omit h in
lemma mass_limit {μ : α → Mass (SplitIx P.D.p)}
    (he : S.Near (fun _ => P.sep) μ) :
    ∀ᶠ o in S.outer, Tendsto μ (S.fiber o) (𝓝 P.sep) := by
  filter_upwards [S.eventually_l.mp (he 1)] with o e
  simp only [Real.rpow_neg_one] at e
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (e.mono fun i hi => dist_comm (μ i) P.sep ▸ hi) (S.tendsto_L_fiber o).inv_tendsto_atTop)

lemma packet_near {μ : α → Mass (SplitIx P.D.p)}
    (he : S.Near (fun _ => P.sep) μ) :
    S.Near (fun i => packet (q i) P.sep) (fun i => packet (q i) (μ i)) := by
  apply he.of_le_mul .L
  rw [S.eventually_l]
  filter_upwards [mass_limit he, h.designs, h.seen.fiber_k] with o lim ho hk
  obtain ⟨C, r, u⟩ := ho.valid.uniform
  filter_upwards [lim.eventually (closedBall_mem_nhds _ u.radius), hk,
    (S.tendsto_L_fiber o).eventually (eventually_ge_atTop C)] with i hi e eC
  refine le_trans ?_ (mul_le_mul_of_nonneg_right eC dist_nonneg)
  have hz : 0 ≤ C * dist P.sep (μ i) := mul_nonneg u.coef.le dist_nonneg
  rw [packet, packet, e]
  simp only [Prod.dist_eq, dist_self, max_le_iff]
  exact ⟨⟨hz, hz, u.lip_time (mem_closedBall_self u.radius.le) hi _ _⟩,
    u.lip_full (mem_closedBall_self u.radius.le) hi _ _ _⟩

lemma cheap_packet : Cheap S (fun i => packet (q i) P.sep) := by
  -- Supply discrete data through depth n.
  have depth := h.seen.free_n
  have tape := h.seen.free_take depth
    ⟨fun _ => 2, S.eventually_l.mp (h.seen.size.mono fun _ hi => hi.1)⟩
  apply Cheap.transfer (h.seen.idx.pair (h.seen.center.pair (depth.pair tape)))
    (cheap_mass h.seen) h.packet_bound
  intro μ e
  refine ⟨_, h.packet_near e, ?_⟩
  filter_upwards [mass_limit e, h.designs, h.seen.fiber_k, h.seen.fiber_theme,
    h.seen.poly_c, h.seen.poly_n] with o lim ho hk theme pc pn
  obtain ⟨r, hr, comp⟩ := ho.predictable.compute
  intro z hz C runs m
  have kn : Song.Known .nc C (fun i => (q i).song) (fun i => (q i).n) :=
    ⟨runs.snd.fst, pc, runs.snd.snd.fst, pn, runs.snd.snd.snd⟩
  have le (i) (n : ℕ) : (edge (q i).i).i / n ≤ (q i).n :=
    (Nat.div_le_self ..).trans ((edgeAt_i_le (q i).i .future).trans
      ((q i).i_le_h.trans (q i).h_le_n))
  have ed := runs.fst.edge
  have gain := kn.step theme ed (Eventually.of_forall fun i => le i _)
  have width := ho.predictable.h kn.runs_c kn.poly_c
  have data := comp m (lim.eventually (closedBall_mem_nhds _ hr)) kn ed (.const .future)
    (Eventually.of_forall fun i => le i _)
  apply ((gain.pair (width.pair data.1)).pair data.2.2).congr
  exact hk.mono fun i w => by rw [← w]; rfl

/-! ### Assembling the sticking array -/

local notation "Row" => SiteRow P.D.Ext

lemma cheap_const {f : Knobs → Row}
    (hf : ∀ᶠ k in hierarchy, NCConst (f k)) :
    Cheap S (fun i => f (q i).k) :=
  (Cheap.proj (v := fun o : P.Outer => f o.k) (h.tk.eventually hf)).congr
    (h.seen.proj.mono fun _ e => congrArg (fun o => f o.k) e)

lemma cheap_y : Cheap S (fun i => (q i).y) := by
  have data := (h.bp.and h.posed.frame).mono fun _ e => e.1.predictable.frame e.2
  have r := h.cheap_const (h.bp.mono fun _ b => b.predictable.first)
  have y := h.cheap_const (data.mono fun _ e => e.1)
  have v := h.cheap_const (data.mono fun _ e => e.2.1)
  have z₀ := h.cheap_const (data.mono fun _ e => e.2.2.1)
  have z₁ := h.cheap_const (data.mono fun _ e => e.2.2.2)
  have u := h.pose h.seen
  have z := (z₀.add (u.smul (z₁.sub z₀))).congr
    (((P.query_k.comp h.seen.query).eventually (h.bp.and h.posed.frame)).mono
      fun i e => (e.1.valid.affine e.2 (q i).x.poseVar).symm)
  have d := h.cheap_packet
  have w := d.fst.snd.fst
  have f := d.snd
  apply Cheap.pi
  intro j
  simp only [Query.y, Run.layout, Blueprint.play, Blueprint.tip, Blueprint.assemble]
  split
  · exact (f.clm_apply r).fst
  split
  · exact (w.smul (f.clm_apply (y.add (u.smul v)))).fst
  · exact ((w.pow 2).smul (f.clm_apply z)).fst

/-! ### Local quantities

Finish by NC evaluation on the regular locus. -/

omit h in
def stats (l : Leg P.D.p) (x : Env P × ℝ × Rows P) :=
  let g := x.1.2.2
  let t := x.2.1
  let y := x.2.2
  let w := l.winding x.1.1 x.1.2.1 0 t y
  (l.splitV x.1.1 t y, g.2⁻¹ • l.endV t y, w, t / g.time, w / g.ratio)

omit h in
lemma stats_nc {l : Leg P.D.p} {b t w y z} (h : Base l b t w y z) :
    NCAt (stats l) (b, t, y) := by
  have ht := h.gain.time_pos.ne'
  have hr := h.gain.ratio_pos.ne'
  unfold stats Gain.time Gain.ratio
  unfold Gain.time at ht
  unfold Gain.ratio at hr
  nc [h.gain.2.ne', ht, hr, h.reg.time_pos, h.reg.energy, h.k, h.m]

omit h in
def box (r : P.Query) := (env r, r.time, r.y)

lemma guarded :
    NCGuard S.l (fun i => (q i).o) (fun i => (q i).leg) (fun i => box (q i)) stats := by
  have lane : Lane S.l q (fun _ => gb _) :=
    ⟨h.layouts, h.seen.query, Eventually.of_forall fun _ => Gr.gb_mem_box _⟩
  filter_upwards [lane.limits] with _ ⟨r⟩
  have t := r.tt.prodMk_nhds r.ty
  simp only [tc, yc, Gr.gb_timeFactor, Gr.gb_act, one_mul] at t
  exact ⟨_, _, r.leg, r.tb.prodMk_nhds t, stats_nc r.base⟩

lemma gain : Cheap S (fun i => (q i).gain) := h.cheap_packet.fst.fst

lemma time : Cheap S (fun i => (q i).time) := h.cheap_packet.fst.snd.snd

lemma cheap_stats : Cheap S (fun i => stats (q i).leg (box (q i))) := by
  have : Nonempty (Leg P.D.p) := ⟨⟨⟨0, Nat.lt_trans (by decide) P.hp⟩, false⟩⟩
  exact h.guarded.cheap h.seen.proj h.discrete.snd
    ((cheap_env h.seen h.gain).pair (h.time.pair h.cheap_y))

lemma result : Readable S q := by
  have a := h.cheap_stats
  have b := h.prev.cheap_stats
  refine ⟨h.discrete.fst, h.discrete.snd, h.gain, h.cheap_y, h.time,
    a.snd.snd.fst, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact a.fst
    · exact b.snd.fst
  · rintro (_ | _)
    · exact h.time
    · exact b.snd.snd.snd.fst
  · rintro (_ | _)
    · exact a.snd.snd.fst
    · exact b.snd.snd.snd.snd

end Reading

/-- Predicting layout data. -/
public theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.One.Layout.read (P : Problem)
    (bp : P.Blueprints) (posed : P.Posed) (layouts : P.Layouts)
    (pose : P.PoseCheap) : P.Legible := by
  intro _ _ _ seen
  exact Reading.result ⟨bp, posed, layouts, pose, seen⟩

end

/-!
## Forward reachability for the quotient transfers

We show how duration-control of the raw scalar transfers, installed with
the blueprints, leads to forward reachability in shape (§B and ZA).
At each control window of fixed length:

* At its last station, a shape variation in the gauge can be realized by a Hamiltonian action
  on the rows, by infinitesimal isotropy. For the rank-exceptional case
  (space with two leaves), the variation stays in plane (using the triangular
  gauge).
* From that action, get row actions across the window propagated by
  duration control, starting with action zero.
* These actions are intertwined with the shape transfers: vary duration
  to realize the row variations, reading the corresponding winding controls
  in the quotient. We reach the specified shape tangent.

Since we work with undivided rows, we track costs throughout, including a
quantitative infinitesimal action bound.
-/

section

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Jet (x : ℝ → E) (x₀ dx : E) : Prop where
  at_zero : x 0 = x₀
  slope : HasDerivAt x dx 0

lemma jet_const (v : E) : Jet (fun _ => v) v 0 :=
  ⟨rfl, hasDerivAt_const ..⟩

lemma jet_line (x v : E) : Jet (fun s => x + s • v) x v :=
  ⟨by rw [zero_smul, add_zero], by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x⟩

variable {x : ℝ → E} {x₀ dx : E} {y : ℝ → F} {y₀ dy : F}

lemma Jet.pair (hx : Jet x x₀ dx) (hy : Jet y y₀ dy) :
    Jet (fun s => (x s, y s)) (x₀, y₀) (dx, dy) :=
  ⟨Prod.ext hx.at_zero hy.at_zero, hx.slope.prodMk hy.slope⟩

lemma Jet.push (hx : Jet x x₀ dx) {f : E → F} (hf : DifferentiableAt ℝ f x₀) :
    Jet (fun s => f (x s)) (f x₀) (fderiv ℝ f x₀ dx) :=
  ⟨congrArg f hx.at_zero,
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx.slope hx.at_zero.symm⟩

lemma Jet.eq (hx : Jet x x₀ dx) {z z₀ dz} (hz : Jet z z₀ dz) (h : x =ᶠ[𝓝 0] z) : dx = dz :=
  hx.slope.unique (hz.slope.congr_of_eventuallyEq h)

lemma Jet.tendsto (hx : Jet x x₀ dx) : Tendsto x (𝓝 0) (𝓝 x₀) :=
  hx.at_zero ▸ hx.slope.continuousAt

lemma Jet.fst {p : ℝ → E × F} {p₀ dp} (hp : Jet p p₀ dp) :
    Jet (fun s => (p s).1) p₀.1 dp.1 :=
  ⟨congrArg _ hp.at_zero,
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ hp.slope⟩

end

/-! ### Infinitesimal action on rows -/

section
variable {p d : ℕ}

local notation "Row" => SiteRow (Fin p)
local notation "Stick" => Y (Fin p) d
local notation "Ω" => RowEnd.Ω p

lemma Jet.row {y : ℝ → Stick} {y₀ dy} (hy : Jet y y₀ dy) (i : Fin d) :
    Jet (fun s => y s i) (y₀ i) (dy i) :=
  ⟨congrFun hy.at_zero i, hasDerivAt_pi.mp hy.slope i⟩

lemma Jet.pairs {y : ℝ → Stick} {y₀ dy} (hy : Jet y y₀ dy)
    (ha : ∀ᶠ s in 𝓝 0, Y.angular (y s) = 0)
    (i j : Fin d) :
    Ω (dy i) (y₀ j) = Ω (dy j) (y₀ i) := by
  have zero : (fun s => Ω (y s i) (y s j)) =ᶠ[𝓝 0] (fun _ => 0) :=
    ha.mono fun _ hs => Gauge.isotropic hs i j
  have h : HasDerivAt (fun s => Ω (y s i)) (Ω (dy i)) 0 :=
    (RowEnd.Ω p).hasFDerivAt.comp_hasDerivAt _ (hy.row i).slope
  have eq := (h.clm_apply (hy.row j).slope).unique
    ((hasDerivAt_const 0 0).congr_of_eventuallyEq zero)
  rw [hy.at_zero, SiteRow.isSymp_omega.skew (y₀ i), ← sub_eq_add_neg] at eq
  exact sub_eq_zero.mp eq

/-- Operator with columns the rows. -/
def span (y : Stick) : (Fin d → ℝ) →L[ℝ] Row :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (y i)

lemma span_apply (y : Stick) (x) : span y x = ∑ i, x i • y i := by
  rw [span, sum_apply]
  rfl

lemma span_single (y : Stick) (i) : span y (Pi.single i 1) = y i := by
  simp [span_apply, Pi.single_apply]

lemma span_norm (y : Stick) : ‖span y‖ ≤ d * ‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [span_apply]
  have h : ∀ i, ‖x i • y i‖ ≤ ‖x‖ * ‖y‖ := fun i =>
    (norm_smul_le ..).trans (mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..)
      (norm_nonneg _) (norm_nonneg _))
  apply (norm_sum_le_of_le _ (fun i _ => h i)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, mul_comm ‖x‖]

lemma pair_span (y z : Stick) (h : ∀ i j, Ω (z i) (y j) = Ω (z j) (y i)) (a b) :
    Ω (span z a) (span y b) = Ω (span z b) (span y a) := by
  simp only [span_apply, map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h, smul_comm]

def applyRows (y : Stick) (X : RowEnd p) : Stick :=
  fun i => X (y i)

lemma applyRows_norm (y : Stick) (X : RowEnd p) :
    ‖applyRows y X‖ ≤ ‖X‖ * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (norm_nonneg _))

def liftFee (y : Stick) (b : ℝ) : ℝ :=
  d * |b| * (2 + d * ‖y‖ * |b|) * ‖Ω‖ * ‖(RowEnd.Ω p).inverse‖

lemma realize_rows {y z : Stick} {b : ℝ} (hy : Layout.Poised y b)
    (hz : ∀ i j, Ω (z i) (y j) = Ω (z j) (y i))
    (h0 : ∀ i : Fin d, p ≤ i.val → z i = 0) :
    ∃ X : RowEnd p, X.Hamiltonian ∧ applyRows y X = z ∧
      ‖X‖ ≤ liftFee y b * ‖z‖ := by
  obtain ⟨A, ha, e⟩ := hy.dual
  have one i : span z (A (y i)) = z i := by
    by_cases h : i.val < p
    · rw [e i h, span_single]
    · rw [hy.row_zero (not_lt.mp h), h0 _ (not_lt.mp h), map_zero, map_zero]
  have ok x : span z (A (span y x)) = span z x := by
    rw [span_apply y, span_apply z x]
    simp only [map_sum, map_smul, one]
  obtain ⟨X, ham, eq, le⟩ :=
    SiteRow.isSymp_omega.exists_spAlg_norm_le (pair_span _ _ hz) ok
  refine ⟨X, ham, funext fun i => ?_, ?_⟩
  · simpa only [span_single, applyRows] using eq (Pi.single i 1)
  · have a := ha.trans (le_abs_self _)
    unfold liftFee
    apply le.trans
    calc
      _ ≤ (d * ‖z‖) * |b| * (2 + d * ‖y‖ * |b|) * ‖Ω‖ * ‖(RowEnd.Ω p).inverse‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        est [a, span_norm z, span_norm y]
      _ = _ := by ac_rfl

/-- Transport of row variations by duration control. -/
lemma step_jet {m : Mass (SplitIx p)} (hm : m.Pos) {g : Gain} (hg : g.Pos) {l : Leg p}
    {Y : ℝ → Stick} {y z : Stick} {T : ℝ → ℝ} {t dt : ℝ} {U W : RowEnd p}
    (ht : 0 < t) (hit : l.step m g t y = z)
    (c : l.Control m g t dt U W) (t' : Jet T t dt) (y' : Jet Y y (applyRows y U)) :
    Jet (fun s => l.step m g (T s) (Y s)) z (applyRows z W) := by
  subst z
  refine ⟨by rw [t'.at_zero, y'.at_zero], hasDerivAt_pi.mpr fun i => ?_⟩
  simp only [applyRows, l.step_row hm]
  rw [← mul_apply_eq_comp W (l.stepS m g t), c, add_apply, mul_apply_eq_comp, add_comm]
  have d : HasDerivAt (fun s => l.stepS m g (T s)) _ 0 :=
    (l.hasDerivAt_stepS hm hg ht).scomp_of_eq _ t'.slope t'.at_zero.symm
  have e := d.clm_apply (y'.row i).slope
  rw [t'.at_zero, y'.at_zero] at e
  simp only [applyRows] at e
  exact e

end

/-! ### Pointwise regular legs -/

variable {P : Problem}

section
variable (q : P.Query)

def getShape (y : Rows P) : ShapeCoord P := readXi q.y y

def setShape (x : ShapeCoord P) : Rows P := makeY q.y x (gb _) 0

def Project : Prop :=
  ∀ᶠ p in 𝓝 (q.time, q.y), Y.angular p.2 = 0 →
    (q.fiberMove (initial q p)).1 = getShape q.next (q.leg.step P.sep q.gain p.1 p.2)

/-- Good locus on which the differentiation arguments work. -/
structure Good : Prop where
  exact : q.Exact
  decode : DifferentiableAt ℝ (getShape q) q.y
  encode : DifferentiableAt ℝ (setShape q) 0
  center : setShape q 0 = q.y
  ready : ∀ᶠ x in 𝓝 0, Gauge.Ready q.y x
  send : DifferentiableAt ℝ (initial q) (q.time, q.y)
  send_zero : initial q (q.time, q.y) = 0
  move : DifferentiableAt ℝ q.fiberMove 0
  project : Project q

def shapeJet (X : RowEnd P.D.p) : ShapeCoord P :=
  fderiv ℝ (getShape q) q.y (applyRows q.y X)

def quotJet (X : RowEnd P.D.p) (dt : ℝ) : Fiber P :=
  fderiv ℝ (initial q) (q.time, q.y) (dt, applyRows q.y X)

def liftCost (b : ℝ) : ℝ :=
  |liftFee q.y b| * ‖fderiv ℝ (setShape q) 0‖

def stepCost : ℝ :=
  ‖fderiv ℝ (initial q) (q.time, q.y)‖ * (1 + ‖q.y‖)

end

variable {q : P.Query}

lemma Good.lift (h : Good q) {b} (poised : Layout.Poised q.y b) (ξ : ShapeCoord P) :
    ∃ X : RowEnd P.D.p, X.Hamiltonian ∧ shapeJet q X = ξ ∧ ‖X‖ ≤ liftCost q b * ‖ξ‖ := by
  let x := fun s : ℝ => 0 + s • ξ
  have j : Jet x 0 ξ := jet_line 0 ξ
  have e := j.push h.encode
  rw [h.center] at e
  have ready := j.tendsto.eventually h.ready
  have id := Gr.positive_of_mem_box (Gr.gb_mem_box P.D.d)
  have pairs := e.pairs (ready.mono fun _ r => r.angular_makeY id 0)
  have zero i hi := (e.row i).eq (jet_const 0) (ready.mono fun _ r =>
    r.makeY_zero_row hi (poised.row_zero hi))
  obtain ⟨X, ham, eq, le⟩ := realize_rows poised pairs zero
  refine ⟨X, ham, ?_, le.trans ?_⟩
  · rw [shapeJet, eq]
    exact (e.push h.decode).eq j (ready.mono fun _ r => r.readXi_makeY id 0)
  · rw [liftCost, mul_assoc]
    exact mul_le_mul (le_abs_self _) (ContinuousLinearMap.le_opNorm ..)
      (norm_nonneg _) (abs_nonneg _)

/-! ### Transport and projection of variations -/

/-- A row variation realized by a curve on the zero-angular level.
Transport this condition along the control window by the legs themselves. -/
def Realized (r : P.Query) (U : RowEnd P.D.p) : Prop :=
  ∃ y, Jet y r.y (applyRows r.y U) ∧ ∀ᶠ s in 𝓝 0, Y.angular (y s) = 0

lemma Good.realized_zero (h : Good q) : Realized q 0 :=
  ⟨_, jet_const q.y, Eventually.of_forall fun _ => h.exact.angular⟩

lemma shapeJet_zero : shapeJet q 0 = 0 :=
  map_zero _

lemma Good.advance (h : Good q) (h' : Good q.next) {U W : RowEnd P.D.p} {dt : ℝ}
    (c : q.leg.Control P.sep q.gain q.time dt U W)
    (a : Realized q U) :
    Realized q.next W ∧
    (q.M (shapeJet q U, (quotJet q U dt).2)).1 = shapeJet q.next W := by
  obtain ⟨y, j, ang⟩ := a
  have t := jet_line q.time dt
  have st := step_jet P.sepMass_pos h.exact.gain_pos h.exact.time_pos h.exact.step c t j
  constructor
  · refine ⟨_, st, ?_⟩
    filter_upwards [ang, t.tendsto.eventually (lt_mem_nhds h.exact.time_pos)] with s hy pos
    rw [Leg.angular_step _ P.sepMass_pos _ pos, hy, smul_zero]
  · have sent := (t.pair j).push h.send
    rw [h.send_zero] at sent
    have val : (quotJet q U dt).1 = shapeJet q U :=
      sent.fst.eq (j.push h.decode) EventuallyEq.rfl
    rw [← val]
    apply (sent.push h.move).fst.eq (st.push h'.decode)
    have rel := (t.pair j).tendsto.eventually h.project
    simp only at rel
    exact ang.mp rel

lemma quotJet_le {D : ℝ} {U : RowEnd P.D.p} {dt : ℝ} (hu : ‖U‖ ≤ D) (ht : |dt| ≤ D) :
    |(quotJet q U dt).2| ≤ stepCost q * D := by
  have e : ‖(dt, applyRows q.y U)‖ ≤ (1 + ‖q.y‖) * D := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    est [ht, hu, applyRows_norm q.y U]
  rw [← Real.norm_eq_abs, stepCost, mul_assoc, quotJet]
  exact (norm_snd_le _).trans ((ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_left e (norm_nonneg _)))

/-! ### Reach on a control window -/

local notation "K" => (2 * P.period)

def run (q : P.Query) (i : ℕ) := q.shift i

lemma run_succ (i : ℕ) : run q (i + 1) = (run q i).next := by
  simp only [run, Problem.Query.shift, Problem.Query.next, Nat.cast_add, Nat.cast_one, add_assoc]

def CanSteer (q : P.Query) (b : ℝ) : Prop :=
  Layout.Steer (P.blueprint q.k) P.sep q.song b

def price (q : P.Query) (b c : ℝ) : ℝ :=
  1 + ‖fun i : Fin K => stepCost (run q i)‖ * |c| * |liftCost (run q K) b|

lemma price_one (b c : ℝ) : 1 ≤ price q b c :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (abs_nonneg _))

lemma reach_window {b c : ℝ}
    (g : ∀ i, Good (run q i))
    (p : Layout.Poised (run q K).y b)
    (s : CanSteer q c) :
    Link.Reach (price q b c) K (fun i => (run q i).M) := by
  intro ξ
  obtain ⟨X, ham, eq, le⟩ := (g _).lift p ξ
  obtain ⟨F, dt, z, e, action, step⟩ := s q.i X ham
  change F K = X at e
  let y i := shapeJet (run q i) (F i)
  let u i := (quotJet (run q i) (F i) (dt i)).2
  refine ⟨y, u, by simp only [y, z, shapeJet_zero], by simpa only [y, e] using eq, ?_⟩
  have adv (i : ℕ) (hi : i < K) (a : Realized (run q i) (F i)) :
      Realized (run q (i + 1)) (F (i + 1)) ∧ ((run q i).M (y i, u i)).1 = y (i + 1) := by
    have g' := g (i + 1)
    simp only [y, u]
    rw [run_succ] at g' ⊢
    exact (g i).advance g' (step i hi).1 a
  have all (i : ℕ) (hi : i ≤ K) : Realized (run q i) (F i) := by
    induction i with
    | zero =>
      rw [z]
      exact (g 0).realized_zero
    | succ i ih => exact (adv i hi (ih (Nat.le_of_succ_le hi))).1
  intro i hi
  refine ⟨(adv i hi (all i hi.le)).2, ?_⟩
  have t := (step i hi).2
  apply (quotJet_le (action i hi.le).2 t).trans
  have h : |stepCost (run q i)| ≤ ‖fun i : Fin K => stepCost (run q i)‖ :=
    norm_le_pi_norm (fun i : Fin K => stepCost (run q i)) ⟨i, hi⟩
  unfold price
  rw [add_mul, mul_assoc, mul_assoc]
  apply le_add_of_nonneg_of_le (mul_nonneg zero_le_one (norm_nonneg _))
  apply mul_le_mul ((le_abs_self _).trans h) _ ((abs_nonneg _).trans t) (norm_nonneg _)
  exact mul_le_mul (le_abs_self _) (le.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _)

/-! ### Availability with moderate costs -/

open Problem (Query)
local notation "Mod" => Moderate P.queries Query.a

abbrev PureLane (P : Problem) := Lane P.queries (fun q => q) (fun _ => gb _)

section
variable (h : PureLane P)
include h

lemma set_arrow : Arrow P.queries Query.a (fun _ => 0) Query.y setShape := by
  have a := h.dep.write_arrow
  unfold yc at a
  simp only [Gr.gb_act] at a
  have z := a.comp ((Arrow.const (.const (gb _))).pair (.ident (.const (0 : ShapeCoord P))))
  unfold setShape
  simpa only [writeAt, Gauge.encode] using z

lemma get_arrow : Arrow P.queries Query.a Query.y (fun _ => 0) getShape := by
  have a := h.dep.read_arrow
  unfold yc at a
  simp only [Gr.gb_act] at a
  have z := a.snd
  unfold getShape
  simpa only [readAt, Gauge.decode] using z

lemma send_arrow : Arrow P.queries Query.a (fun q => (q.time, q.y)) (fun _ => 0) initial := by
  simpa only [tc, yc, Gr.gb_timeFactor, Gr.gb_act, one_mul] using h.initial_arrow

lemma ready : ∀ᶠ q in P.queries, ∀ᶠ x in 𝓝 0, Gauge.Ready q.y x := by
  have x : Near (micro P.queries Query.a (fun _ => (0 : ShapeCoord P)))
      (fun p => p.1.a) Prod.snd (fun _ => 0) := tiny_micro
  have near : ∀ᶠ p in micro P.queries Query.a (fun _ => 0), Gauge.Ready p.1.y p.2 :=
    ((h.reindex micro_fst).dep.patch.ready
      ((Near.self _).pair ((Near.self _).pair x))).mono fun _ r => r.1
  exact tendsto_micro_self.eventually (eventually_micro_nhds near)

lemma project : ∀ᶠ q in P.queries, Project q := by
  let l := micro P.queries Query.a (fun q => (q.time, q.y))
  let q : P.Query × (ℝ × Rows P) → P.Query := Prod.fst
  let g : P.Query × (ℝ × Rows P) → Gr P.D.d := fun _ => gb _
  have near : Near l (cost q) Prod.snd (fun p => (tc q g p, yc q g p)) := by
    simp only [tc, yc, g, Gr.gb_timeFactor, Gr.gb_act, one_mul]
    exact tiny_micro
  have rel := (h.reindex micro_fst).exact_shot near
  filter_upwards [tendsto_micro_self.eventually (eventually_micro_nhds rel)] with q eq
  apply eq.mono
  intro p e he
  rw [e he, fire_step]
  simp only [Problem.Query.fiberProj, readAt, Gauge.decode, getShape]

lemma eventually_good : ∀ᶠ q in P.queries, Good q := by
  filter_upwards [h.exact, ((get_arrow h).tame 1).diff, ((set_arrow h).tame 1).diff,
    (set_arrow h).hit, ready h, ((send_arrow h).tame 1).diff, (send_arrow h).hit,
    (h.move_arrow.tame 1).diff, project h]
  exact fun _ => Good.mk

lemma mod_step : Mod stepCost :=
  ((send_arrow h).tame 1).fderiv.moderate.norm.mul
    ((Moderate.const _).add (set_arrow h).moderate.norm)

lemma mod_lift {b : P.Query → ℝ} (hb : Mod b) : Mod (fun q => liftCost q (b q)) := by
  have f : Mod (fun q => liftFee q.y (b q)) := by
    unfold liftFee
    growth [hb, (set_arrow h).moderate]
  exact f.norm.mul ((set_arrow h).tame 1).fderiv.moderate.norm

omit h in
lemma mod_run {f : P.Query → ℝ} (hf : Mod f) (i : ℕ) :
    Mod (fun q => f (run q i)) :=
  (hf.comp_tendsto (P.tendsto_shift i)).scale (shift_scale tendsto_id i)

lemma mod_price {b c : P.Query → ℝ} (hb : Mod b) (hc : Mod c) :
    Mod (fun q => price q (b (run q K)) (c q)) := by
  have st : Mod (fun q (i : Fin K) => stepCost (run q i)) :=
    Moderate.pi fun i => mod_run (mod_step h) i
  exact (Moderate.const _).add
    ((st.norm.mul hc.norm).mul (mod_run (mod_lift h hb) K).norm)

end

lemma mod_design (f : Three.Knobs → ℝ) : Mod (fun q => f q.k) :=
  OuterBound.moderate ⟨fun o => ‖f o.k‖, Eventually.of_forall fun _ => le_rfl⟩ P.above_a

lemma poised (bp : P.Blueprints) (pose : P.Posed) :
    ∃ b : P.Query → ℝ, Mod b ∧ ∀ᶠ q in P.queries, Layout.Poised q.y (b q) := by
  choose! c ok using fun k (h : P.BlueprintsAt k (P.blueprint k))
    (f : (P.blueprint k).frame (P.poseRow k).1 (P.poseRow k).2) => h.strong.poised f
  have u : Mod Query.u := by growth [P.sep_u_a]
  refine ⟨_, (mod_design c).mul u, ?_⟩
  filter_upwards [P.query_k.eventually bp, P.query_k.eventually pose.frame,
    P.query_x.eventually pose.range] with q h f r
  exact ok _ h f q.song rfl _ r q.i

lemma steer (bp : P.Blueprints) :
    ∃ c : P.Query → ℝ, Mod c ∧ ∀ᶠ q in P.queries, CanSteer q (c q) := by
  choose! c ok using fun k (h : P.BlueprintsAt k (P.blueprint k)) => h.strong.control
  exact ⟨_, mod_design c, (P.query_k.eventually bp).mono fun q h => ok _ h q.song rfl⟩

theorem reach (bp : P.Blueprints) (pose : P.Posed) (layouts : P.Layouts) :
    ∃ B : P.Query → ℝ, Mod B ∧ ∀ᶠ q in P.queries,
      1 ≤ B q ∧ Link.Reach (B q) K (fun i => (q.shift i).M) := by
  obtain ⟨b, hb, p⟩ := poised bp pose
  obtain ⟨c, hc, s⟩ := steer bp
  have h : PureLane P :=
    ⟨layouts, tendsto_id, Eventually.of_forall fun _ => Gr.gb_mem_box _⟩
  have g : ∀ᶠ q in P.queries, ∀ i, Good (run q i) :=
    P.eventually_queries.mpr ((P.eventually_queries.mp (eventually_good h)).mono
      fun _ ok _ _ => ok _)
  refine ⟨_, mod_price h hb hc, ?_⟩
  filter_upwards [g, s, (P.tendsto_shift K).eventually p] with q good control target
  exact ⟨price_one .., reach_window good target control⟩

end

/-!
## Conclusion on straight transfers

We supply the final prediction part: evaluation of the quotient derivative
from layout data, via local NC at the regular legs and cheap numerical
differentiation. We then assemble the geometric properties and linear
reachability as `Layout.straight`.
-/

open NC
open scoped FastCoord

variable {P : Problem} {α : Type} {S : Late P.Outer α} {q : α → P.Query}
    {g : α → Gr P.D.d}

lemma cheap_cross (h : Lane S.l q g) (legible : P.Legible) (seen : Problem.Seen S q)
    {x : α → Aug P} (hx : Near S.l (cost q) x (xc q g)) (cx : Cheap S x) :
    Cheap S (fun i => (q i).cross (x i)) := by
  have : Nonempty (Leg P.D.p) := ⟨⟨⟨0, Nat.lt_trans (by decide) P.hp⟩, false⟩⟩
  have a := seen.window_w.subscale
  have r := legible seen
  have cy := h.dep.fit.cheap_encode h.dep.box a r.y (.pair .zero cx.fst)
    ((Near.self _).pair hx.fst)
  have sc := ((h.dep.room.near hx.fst.fst).sigmaU).scale a
  have cargs : Cheap S (fun i => args (q i) (x i)) := by
    have cs := cx.fst.fst.snd
    have safe : S.Safe (fun i => ‖(x i).1.1.sigma ^ (3 : ℕ)‖) := by growth [sc]
    have ct := (cs.snd.div (cs.fst.pow 3) safe).mul r.time
    exact (cheap_env seen r.gain).pair ((ct.pair cy).pair cx.snd)
  have cd : Cheap S (fun i => drive (q i) (x i)) :=
    (h.forward_guard (h.args_arrow.near hx)).cheap seen.proj r.leg cargs
  simp only [cross_eq]
  exact (h.arr.fit.cheap_decode h.arr.box a (legible seen.next).y cd.snd
    (h.drive_arrow.snd.near hx)).snd

lemma cheap_proj (h : Lane S.l q g) (cw : Cheap S (fun i => (q i).ω))
    (a : Subscale S.l (cost q) S.L)
    {x : α → Aug P} (hx : Near S.l (cost q) x (xc q g)) (cx : Cheap S x) :
    Cheap S (fun i => (q i).fiberProj (x i)) := by
  have safe : S.Safe (fun i => ‖(x i).1.1.zeta‖) := by
    growth [(h.dep.room.near hx.fst.fst).zetaU.scale a]
  exact cx.fst.snd.pair ((cx.snd.div cx.fst.fst.snd.snd safe).sub cw)

lemma cheap_M (layouts : P.Layouts) (legible : P.Legible) (seen : Problem.Seen S q) :
    Cheap S (fun i => (q i).M) := by
  have h : Lane S.l q (fun _ => gb _) :=
    ⟨layouts, seen.query, Eventually.of_forall fun _ => Gr.gb_mem_box _⟩
  apply (h.move_arrow.tame 2).cheap_fderiv seen.window_w .zero
  intro v cv near
  have cw := (legible seen).ω
  let x i := (q i).fiberLift (gb _, v i)
  have hx : Near S.l (cost q) x (xc q (fun _ => gb _)) :=
    h.lift_arrow.near ((Near.self _).pair (seen.window_w.tiny.of_modLe near))
  have gb : Cheap S (fun _ => gb P.D.d) := .pair .zero (.pair .one .one)
  have cx : Cheap S x := (gb.pair cv.fst).pair (Cheap.one.mul (cv.snd.add cw))
  have cy := cheap_cross h legible seen hx cx
  exact cheap_proj h cw seen.window_w.subscale (x := fun i => ((q i).cross (x i), (x i).2))
    ((h.cross_arrow.near hx).pair hx.snd) (cy.pair cx.snd)

lemma crosses {l : Filter α} (h : Lane l q g) : Problem.Crosses l q g :=
  ⟨h.cross_arrow.tame, h.cross_arrow.hit, h.det, h.quotient⟩

/-- Straight crossing and reachability results. -/
public theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.One.Layout.straight
    (P : Problem) (bp : P.Blueprints) (pose : P.Posed) (layouts : P.Layouts)
    (legible : P.Legible) : P.Straight := by
  have h : Lane P.queries (fun r => r) (fun _ => gb _) :=
    ⟨layouts, tendsto_id, Eventually.of_forall fun _ => Gr.gb_mem_box _⟩
  exact {
    crosses := fun query box => crosses ⟨layouts, query, box⟩
    fiber := h.move_arrow.tame
    zero := h.move_arrow.hit
    iso := h.iso
    reach := reach bp pose layouts
    cheap := cheap_M layouts legible
  }

end OAI.MathematicalPhysics.NewtonianGravity.One.Straight
