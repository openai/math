module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.ExactArcAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Grid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# Clocks and crossings along the emission arc

Proofs for §§20,30 on one regular line, using the exact threshold,
calibration and profile lemmas.

Against the same positive-step grid used to do scalar inversion
(`Grid`), compare

* an emission, located by chamber time and log threshold;
* the first mark of level Y;
* the crossing at log threshold d.

This gives uniform pairing for all large levels; the log threshold of
the marked emission predicts (up to bounded error) log elapsed time on
the infalling clock. Also at crossing the peak predicts log remaining
time. A bounded shift in d sweeps a full period wide enough for reading
both signs at scale peak, as well as giving an estimate with elapsed
time between crossings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

section
namespace Law.Line
open Filter Set Real
open scoped Topology

noncomputable section
open SmoothBranching

variable {l : Line} {x : Carrier} {θ : V 4 → ℝ} {h₀ T : ℝ}

structure Trip (l : Line) (x : Carrier) (θ : V 4 → ℝ) (h₀ T : ℝ) : Prop where
  r : l.Regular
  e : l.Exact h₀ T θ
  g : x.Good l.g l.ρ l.c.T l.c.decay true

namespace Trip
variable (s : Trip l x θ h₀ T)

-- Coordinates of an emission; predicted second coordinate at a marked level

def imageX (_s : Trip l x θ h₀ T) (t : ℝ) := 4 * l.ρ * x.time t
def imageY (_s : Trip l x θ h₀ T) (t : ℝ) := -log (θ (x.base t))
def cost (_s : Trip l x θ h₀ T) (Y : ℝ) := l.B ⌊log Y / (4 * l.L)⌋₊

local notation "row" => fun n : ℕ => 4 * l.L * n

include s

lemma γpos : 0 < l.γ := div_pos (mul_pos (by norm_num) s.r.rate) s.r.decay
lemma step : 0 < 4 * l.L := mul_pos (by norm_num) (mul_pos s.r.rate s.r.period)
lemma linear : PositiveSteps row := steps_linear s.step

lemma tail : ∀ᶠ t in 𝓝[<] 0, t ∈ Ioo x.a 0 ∧ x.base t ∈ late T := by
  filter_upwards [Ioo_mem_nhdsLT s.g.emitter.neg, s.g.tip.eventually (eventually_gt_atTop T)]
    with t ht hT
  exact ⟨ht, s.g.emitter.mem t ht, hT⟩

/-- Locate any late emission near the grid via the exact threshold scale.
The calendar estimate then relates its proper time to its first coordinate. -/
lemma point : ∃ C W, ∀ᶠ t in 𝓝[<] 0,
    Spot row l.B C (s.imageX t) (s.imageY t) ∧ Accurate W (-t) (s.imageX t / l.γ) := by
  obtain ⟨A, h⟩ := s.e.scale
  obtain ⟨W, k⟩ := s.g.sharp
  refine ⟨max (4 * l.L) A, W, ?_⟩
  filter_upwards [s.tail, s.g.tip.eventually (eventually_ge_atTop 0), k]
    with t ht tpos sharp
  refine ⟨⟨⌊x.time t / l.c.T⌋₊, ?_, ?_⟩, neg_pos.mpr ht.1.2, ?_⟩
  · apply le_max_of_le_left
    dsimp only
    rw [imageX, L, ← mul_assoc, mul_assoc (4 * l.ρ), ← mul_sub,
      abs_mul, abs_of_pos (mul_pos (by norm_num) s.r.rate)]
    exact mul_le_mul_of_nonneg_left (floor_error s.r.period tpos)
      (mul_pos (by norm_num) s.r.rate).le
  · rw [imageY, ← neg_add', abs_neg]
    exact le_max_of_le_right (h _ ht.2)
  · have p := s.r.rate
    rw [imageX, γ, show 4 * l.ρ * x.time t / _ = l.c.decay * x.time t by field_simp]
    exact sharp

omit s in
lemma goes {α} {f : Filter α} {a b : α → ℝ} {U V : ℕ → ℝ} {C : ℝ}
    (h : PositiveSteps U) (k : PositiveSteps V)
    (p : ∀ᶠ t in f, Spot U V C (a t) (b t)) (ha : Tendsto a f atTop) :
    Tendsto b f atTop := by
  have zero : Spot U V 0 (U 0) (V 0) := ⟨0, by simp, by simp⟩
  refine tendsto_atTop.mpr fun d => ?_
  obtain ⟨K, j⟩ := h.far k 0 C (d - V 0)
  filter_upwards [p, ha.eventually (eventually_ge_atTop (K + U 0))] with t ht hK
  exact ((sub_lt_sub_iff_right _).mp (j zero ht (le_sub_iff_add_le.mpr hK))).le

lemma y_top : Tendsto s.imageY (𝓝[<] 0) atTop :=
  let ⟨_, _, p⟩ := s.point
  goes s.linear s.r.steps (p.mono fun _ => And.left)
    (s.g.tip.const_mul_atTop (mul_pos (by norm_num) s.r.rate))

lemma peak_spot : ∃ C, ∀ᶠ d in atTop, Spot row l.B C (l.peak d) d :=
  let ⟨_, g⟩ := s.r.peak.grid s.r.steps
  g.spot

lemma peak_top : Tendsto l.peak atTop atTop :=
  let ⟨_, p⟩ := s.peak_spot
  goes s.r.steps s.linear (p.mono fun _ => Spot.swap) tendsto_id

lemma adjust {D C t a b} (h : Accurate C t (a / l.γ)) (e : |b - a| ≤ D) :
    Accurate (C + D / l.γ) t (b / l.γ) :=
  h.shift (by rw [← sub_div, abs_div, abs_of_pos s.γpos]
              exact div_le_div_of_nonneg_right e s.γpos.le)

/-! ### Marked levels -/

structure Hit (s : Trip l x θ h₀ T) (U D Y : ℝ) (σ : Option Bool) : Prop where
  least : IsLeast {t ∈ Ioo x.a 0 | polarity σ (x.k l.g t) = Y} (l.mark x σ Y)
  location : x.base (l.mark x σ Y) ∈ late T
  accuracy : Accurate U (-l.mark x σ Y) (log Y / l.γ)
  price : |s.imageY (l.mark x σ Y) - s.cost Y| ≤ D

lemma marks [Carrier.LevelAPI] (σ) : Tendsto (l.mark x σ) atTop (𝓝[<] 0) :=
  (Carrier.levels s.g s.r.smooth s.r.rate s.r.period s.r.decay σ).1

/-- Mark the first level Y as in §20, any polarity. Then the first coordinate
of the mark is within bounded distance of log Y, so by positive steps we can
predict the second coordinate (minus log threshold) up to bounded error.
`Carrier.levels` is the periodic profile input. -/
lemma hits [Carrier.LevelAPI] : ∃ U D, ∀ᶠ Y in atTop, ∀ σ, s.Hit U D Y σ := by
  choose err herr using fun σ =>
    (Carrier.levels s.g s.r.smooth s.r.rate s.r.period s.r.decay σ).2
  obtain ⟨M, hM⟩ := (finite_range err).bddAbove
  obtain ⟨C, W, h⟩ := s.point
  obtain ⟨D, k⟩ := s.linear.close s.r.steps (4 * l.L) C M
  refine ⟨W + M / l.γ, D, eventually_all.mpr fun σ => ?_⟩
  filter_upwards [herr σ, (s.marks σ).eventually h, (s.marks σ).eventually s.tail,
    eventually_ge_atTop 1] with Y hm hp ht hy
  have e : |s.imageX (l.mark x σ Y) - log Y| ≤ M := hm.2.trans (hM (mem_range_self σ))
  exact ⟨hm.1, ht.2, s.adjust hp.2 (by rwa [abs_sub_comm]),
    k (spot_floor _ s.step (log_nonneg hy)) hp.1 e⟩

/-! ### Matching -/

variable {p : l.Patch}

def read (_s : Trip l x θ h₀ T) (p : l.Patch) (t : ℝ)
    (w : (l.s 0).Clock) (n : sph 2) :=
  sInf {z | (l.s 0).Matches w (l.place 0 (x.base t)) n (p.τ w + z)}

lemma match_iff {t} {w : (l.s 0).Clock} {n u z}
    (h : (l.s 0).sky.first (l.place 0 (x.base t)) n u)
    (k : ∀ y, p.First w y n u ↔ y = z) :
    (∀ y, (l.s 0).Matches w (l.place 0 (x.base t)) n y ↔ y = p.τ w + z) ∧
    s.read p t w n = z := by
  have e y : (l.s 0).Matches w (l.place 0 (x.base t)) n (p.τ w + y) ↔ y = z := by
    rw [← k]
    exact ⟨fun ⟨live, v, h', g⟩ => ⟨live, IsLeast.unique h' h ▸ g⟩,
      fun ⟨live, g⟩ => ⟨live, u, h, g⟩⟩
  refine ⟨fun y => ?_, ?_⟩
  · rw [← add_sub_cancel (p.τ w) y, e, add_right_inj]
  · unfold read
    simp only [e, ofPred_eq_eq_singleton, csInf_singleton]

/-- The first arrival depth grows uniformly with second coordinate. Beyond
a fixed depth all arrivals are covered by the clock calibration, giving
existence, uniqueness and estimated time of match. -/
lemma matching (v : p.Valid) :
    ∃ C, ∀ᶠ t in 𝓝[<] 0, ∀ w ∈ p.set, ∀ n,
      (∀ y, (l.s 0).Matches w (l.place 0 (x.base t)) n y ↔ y = p.τ w + s.read p t w n) ∧
      Accurate C (-s.read p t w n) (s.imageY t) := by
  obtain ⟨B, first⟩ := s.e.first
  obtain ⟨A, D, back⟩ := v.backward
  refine ⟨A+B, ?_⟩
  filter_upwards [s.tail, s.y_top.eventually (eventually_ge_atTop (D+B))] with t ht hd w hw n
  obtain ⟨u, hu, e⟩ := first _ ht.2 0 ⟨le_rfl, (s.e.bounds ht.2).1⟩ n
  have b : |s.imageY t - l.depth 0 n u| ≤ B := by
    rw [abs_sub_comm, imageY, sub_neg_eq_add]
    simpa only [sub_zero] using e
  obtain ⟨z, k, zneg, E⟩ := back w hw n u (by linear_combination hd + (abs_le.mp b).2)
  obtain ⟨g, eq⟩ := s.match_iff hu k
  rw [eq]
  exact ⟨g, Accurate.shift ⟨neg_pos.mpr zneg, by rwa [add_comm]⟩ b⟩

def cal (s : Trip l x θ h₀ T) (p : l.Patch) : l.Calendar :=
  fun σ w n Y => s.read p (l.mark x σ Y) w n

structure Session (s : Trip l x θ h₀ T) (p : l.Patch) (U D W Y : ℝ) (σ : Option Bool) :
    Prop extends s.Hit U D Y σ where
  reading (w) : w ∈ p.set → ∀ n t,
    ((l.s 0).Matches w (l.place 0 (x.base (l.mark x σ Y))) n t ↔
      t = p.τ w + s.cal p σ w n Y)
  prediction (w) : w ∈ p.set → ∀ n, Accurate W (-s.cal p σ w n Y) (s.cost Y)

lemma sessions [Carrier.LevelAPI] (v : p.Valid) :
    ∃ U D W, ∀ᶠ Y in atTop, ∀ σ, s.Session p U D W Y σ := by
  obtain ⟨U, D, h⟩ := s.hits
  obtain ⟨C, k⟩ := s.matching v
  refine ⟨U, D, C+D, eventually_all.mpr fun σ => ?_⟩
  filter_upwards [h, (s.marks σ).eventually k] with Y a b
  exact ⟨a σ, fun w hw n => (b w hw n).1, fun w hw n =>
    (b w hw n).2.shift (by rw [abs_sub_comm]; exact (a σ).price)⟩

/-- Elapsed-time estimates by taking levels Y and Z far enough apart.
Both negative log remaining times are then far enough apart by the grid
geometry (`Rising.run`), so both elapsed times are well predicted. -/
lemma elapsed {U D W} (h : ∀ᶠ Y in atTop, ∀ σ, s.Session p U D W Y σ) :
    ∃ Λ > 1, l.Elapsed x θ p (s.cal p) Λ := by
  obtain ⟨A, ha, j⟩ := (mark_rising s.γpos).run U
  obtain ⟨B, _, k⟩ := (s.r.steps.clock_rising s.step).run W
  have gap := ha.trans_le (le_max_left A B)
  refine ⟨_, gap, max (U+log 2) (max (W+log 2) (W+log 2+D)), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_forall_ge_atTop.mpr h] with Y hy start σ Z hz
  have pos := zero_le_one.trans hy
  have h₁ := start Y le_rfl σ
  have h₂ := start Z ((le_mul_of_one_le_left pos gap.le).trans hz) σ
  have j' := j hy ((mul_le_mul_of_nonneg_right (le_max_left ..) pos).trans hz)
    h₁.accuracy h₂.accuracy
  refine ⟨j'.mono (le_max_left ..), fun w hw n => ?_⟩
  have k' := k hy ((mul_le_mul_of_nonneg_right (le_max_right ..) pos).trans hz)
    (h₁.prediction w hw n) (h₂.prediction w hw n)
  exact ⟨k'.mono (le_max_of_le_right (le_max_left ..)),
    (k'.shift h₁.price).mono (le_max_of_le_right (le_max_right ..))⟩

lemma paired [Carrier.LevelAPI] (v : p.Valid) :
    ∃ cal Λ, l.Paired x θ T p cal Λ := by
  obtain ⟨U, _, W, h⟩ := s.sessions v
  obtain ⟨Λ, gap, E⟩ := s.elapsed h
  exact ⟨s.cal p, Λ, s.marks,
    h.mono (fun _ k σ => ⟨(k σ).least, (k σ).location, (k σ).reading⟩),
    ⟨W, h.mono fun _ k σ => (k σ).prediction⟩, gap, E⟩

/-! ### Crossing event -/

open SmoothBranching.Lor hiding exp log

local notation "J" => Ioo x.a 0

lemma path : MapsTo x.base J chamber := fun _ => s.g.emitter.mem _
lemma cont : ContinuousOn x.base J :=
  fun _ ht => (s.g.emitter.geo.hasVelWithinAt ht).continuousWithinAt

lemma k_cont [KAPI] : ContinuousOn (x.k l.g) J :=
  fun _ ht => (s.r.smooth.kretsch_continuousAt (s.path ht)).comp_continuousWithinAt
    (s.cont _ ht)

lemma physical [KAPI] (h) (hh : h ∈ Icc 0 h₀) (t) (ht : t ∈ J) :
    (l.s h).g.kretsch (l.place h (x.base t)) = x.k l.g t :=
  let ready := s.e.ready _ hh
  ready.iso.kretsch_iso ready.signal.spacetime (s.path ht)

lemma chron [GeoAPI] [PathCalc] {t u} (ht : t ∈ J) (hu : u ∈ J) (lt : t < u) :
    l.g.Chron chamber (x.base t) (x.base u) :=
  have time : l.g.Time (x.γ t) := (s.r.smooth.good _ (s.path ht)).time_iff_causal.mpr
    ⟨s.g.emitter.causal _ ht, (s.g.emitter.norm _ ht).trans_lt (by norm_num)⟩
  (s.g.emitter.geo.timelikeOn_of s.r.smooth s.path ordConnected_Ioo ht time).chron_of_lt
    s.path lt (ordConnected_Ioo.out ht hu)

lemma past [GeoAPI] [PathTheory] [PushAPI] {h} (hh : h ∈ Icc 0 h₀) {t u}
    (ht : t ∈ J) (hu : u ∈ J) (lt : t < u) :
    l.place h (x.base u) ∈ (l.s h).sky.visible →
      l.place h (x.base t) ∈ (l.s h).sky.visible :=
  let r := s.e.ready _ hh
  r.signal.past_visible (r.iso.map_causal ((s.chron ht hu lt).causal s.r.smooth.toGoodOn))

lemma contact [GeoAPI] [PathTheory] [PushAPI] (t) (ht : t ∈ J) :
    l.place 0 (x.base t) ∈ (l.s 0).sky.visible := by
  obtain ⟨u, hu, lt⟩ := (s.tail.and (Ioo_mem_nhdsLT ht.2)).exists
  have zero := left_mem_Icc.mpr s.e.positive.le
  exact s.past zero ht hu.1 lt.1 ((s.e.visible hu.2 zero).mpr (s.e.bounds hu.2).1)

lemma range : ∀ᶠ d in atTop, exp (-d) ∈ Icc 0 h₀ := by
  have h := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  exact (h.eventually (ge_mem_nhds s.e.positive)).mono fun _ hd => ⟨(exp_pos _).le, hd⟩

variable {b : ℝ} {c : ℝ → ℝ}
local notation "arc" => Ico b 0

/-- On a fixed final stretch, minus log threshold is strictly increasing;
it covers all large d, with inverse c. -/
structure Inverse (s : Trip l x θ h₀ T) (b : ℝ) (c : ℝ → ℝ) : Prop where
  start : b < 0
  in_j : Ico b 0 ⊆ J
  in_chamber : MapsTo x.base (Ico b 0) (late T)
  strict : StrictMonoOn s.imageY (Ico b 0)
  left : LeftInvOn c s.imageY (Ico b 0)
  right : ∀ᶠ d in atTop, c d ∈ Ico b 0 ∧ s.imageY (c d) = d

lemma inverse [GeoAPI] [PathCalc] : ∃ b c, s.Inverse b c := by
  obtain ⟨b, hb, h⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp s.tail
  have pos t ht := (s.e.bounds (h (a := t) ht).2).1
  have cont : ContinuousOn s.imageY (Ico b 0) :=
    ((s.e.continuous.comp (s.cont.mono (fun _ ht => (h ht).1))
      (fun _ ht => (h ht).2)).log (fun t ht => (pos t ht).ne')).neg
  have strict : StrictMonoOn s.imageY (Ico b 0) :=
    fun _ ht _ hu lt => neg_lt_neg <| log_lt_log (pos _ hu) <|
      s.e.decreases (h ht).2 (h hu).2 (s.chron (h ht).1 (h hu).1 lt)
  refine ⟨b, _, hb, fun _ ht => (h ht).1, fun _ ht => (h ht).2, strict,
    strict.injOn.leftInvOn_invFunOn, ?_⟩
  filter_upwards [eventually_ge_atTop (s.imageY b)] with d hd
  obtain ⟨t, high, ht⟩ :=
    ((s.y_top.eventually (eventually_ge_atTop d)).and (Ico_mem_nhdsLT hb)).exists
  exact Function.invFunOn_pos <| isPreconnected_Ico.intermediate_value
    (left_mem_Ico.mpr hb) ht cont ⟨hd, high⟩

lemma ending (i : s.Inverse b c) : Tendsto c atTop (𝓝[<] 0) := by
  intro _ h
  obtain ⟨t, ht, a⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  have m : max b t ∈ arc := ⟨le_max_left .., max_lt i.start ht⟩
  apply mem_map.mpr
  filter_upwards [i.right, eventually_gt_atTop (s.imageY (max b t))] with d hd high
  exact a ⟨(le_max_right ..).trans_lt ((i.strict.lt_iff_lt m hd.1).mp (high.trans_eq hd.2.symm)),
    hd.1.2⟩

lemma crossing [GeoAPI] [PathTheory] [PushAPI] (i : s.Inverse b c) :
    ∀ᶠ d in atTop, l.Crosses x (exp (-d)) (c d) := by
  filter_upwards [i.right, s.range, (s.ending i).eventually (Ioo_mem_nhdsLT i.start)]
    with d hd hh bc
  let h := exp (-d)
  have price t (ht : t ∈ arc) : θ (x.base t) = exp (-s.imageY t) := by
    rw [imageY, neg_neg, exp_log (s.e.bounds (i.in_chamber ht)).1]
  have vis t (ht : t ∈ arc) :
      l.place h (x.base t) ∈ (l.s h).sky.visible ↔ t < c d := by
    rw [s.e.visible (i.in_chamber ht) hh, price _ ht, exp_lt_exp, neg_lt_neg_iff,
      ← i.strict.lt_iff_lt ht hd.1, hd.2]
  refine ⟨i.in_j hd.1, fun t ht => ?_⟩
  rcases le_or_gt b t with bt|tb
  · have ht' : t ∈ arc := ⟨bt, ht.2⟩
    refine ⟨vis _ ht', ?_⟩
    rw [s.e.horizon (i.in_chamber ht') hh, price _ ht', exp_eq_exp, neg_inj,
      ← i.strict.injOn.eq_iff ht' hd.1, hd.2]
  have r := s.e.ready _ hh
  have mem := left_mem_Ico.mpr i.start
  have v := s.past hh ht (i.in_j mem) tb ((vis _ mem).mpr bc.1)
  have lt := tb.trans bc.1
  exact ⟨iff_of_true v lt, iff_of_false (fun hor =>
    (r.signal.open_visible.frontier_eq ▸ hor.1).2 v) lt.ne⟩

lemma sharp_bound (cross : ∀ᶠ d in atTop, l.Crosses x (exp (-d)) (c d)) :
    ∀ᶠ d in atTop, IsLUB (l.visiblePeaks (exp (-d))) (exp (l.peak d)) := by
  filter_upwards [cross, s.range] with d hc hd
  obtain ⟨t, ht, td⟩ := exists_between hc.1.1
  have v := (hc.2 t ⟨ht, td.trans hc.1.2⟩).1.mpr td
  obtain ⟨K, k⟩ := (s.e.ready _ hd).bounded (exp_pos _)
  let g p := 1 + |(l.s (exp (-d))).g.kretsch p|
  have pos p : 0 < g p := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  let S := (log ∘ g) '' (l.s (exp (-d))).sky.visible
  have ne : S.Nonempty := ⟨_, _, v, rfl⟩
  have peak : IsLUB S (l.peak d) :=
    isLUB_csSup ne ⟨log (1+K), by
      rintro _ ⟨p, hp, rfl⟩
      exact log_le_log (pos p) (add_le_add_right (k p hp) _)⟩
  have e : exp '' S = _ := image_image _ _ _
  rw [show (fun p => exp ((log ∘ g) p)) = g from funext fun p => exp_log (pos p)] at e
  change exp '' S = l.visiblePeaks (exp (-d)) at e
  exact e ▸ peak.isLUB_of_tendsto (exp_monotone.monotoneOn _) ne
    continuous_exp.continuousAt.continuousWithinAt

def Envelope (_s : Trip l x θ h₀ T) (c : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ t ∈ J, t ≤ c d → 1 + |x.k l.g t| ≤ exp (l.peak d)

/-- Bound even at the crossing, by taking a limit from the visible side. -/
lemma envelope [KAPI] (cross : ∀ᶠ d in atTop, l.Crosses x (exp (-d)) (c d)) :
    ∀ᶠ d in atTop, s.Envelope c d := by
  filter_upwards [cross, s.range, s.sharp_bound cross] with d hc hd hp t ht td
  have k : ContinuousAt (fun u => 1 + |x.k l.g u|) t :=
    continuousAt_const.add (s.k_cont.continuousAt (isOpen_Ioo.mem_nhds ht)).abs
  refine le_of_tendsto (k.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
  have a : u ∈ J := ⟨hu.1, hu.2.trans ht.2⟩
  rw [← s.physical _ hd u a]
  exact hp.1 ⟨_, (hc.2 u a).1.mpr (hu.2.trans_le td), rfl⟩

/-- Both coordinate pairs (crossing, peak) on the same grid up to error;
and at common second coordinate d. Hence first coordinates are close. -/
lemma remaining (i : s.Inverse b c) :
    ∃ W, ∀ᶠ d in atTop, Accurate W (-c d) (l.peak d / l.γ) := by
  obtain ⟨B, h⟩ := s.peak_spot
  obtain ⟨C, U, k⟩ := s.point
  obtain ⟨D, close⟩ := s.r.steps.close s.linear C B 0
  refine ⟨U + D / l.γ, ?_⟩
  filter_upwards [i.right, h, (s.ending i).eventually k] with d hd p q
  exact s.adjust q.2 (close q.1.swap p.swap (by rw [hd.2, sub_self, abs_zero]))

/-! ### Sweep -/

lemma span (M : ℝ) : ∃ A > 0, ∃ D, ∀ᶠ d in atTop,
    M < l.peak (d+A) / l.γ - l.peak d / l.γ ∧
    ∀ d' ∈ Icc d (d+A), |l.peak d' - l.peak d| ≤ D := by
  obtain ⟨C, h⟩ := s.peak_spot
  obtain ⟨K, far⟩ := s.r.steps.far s.linear C C (M * l.γ)
  obtain ⟨A, hA⟩ := exists_gt (max 0 K)
  obtain ⟨pos, gap⟩ := max_lt_iff.mp hA
  obtain ⟨D, close⟩ := s.r.steps.close s.linear C C A
  refine ⟨A, pos, D, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h] with d hd
  constructor
  · rw [← sub_div, lt_div_iff₀ s.γpos]
    exact far (hd d le_rfl).swap (hd _ (le_add_of_nonneg_right pos.le)).swap
      (by simpa using gap.le)
  · intro d' h'
    exact close (hd d le_rfl).swap (hd d' h'.1).swap (by
      rw [abs_of_nonneg (sub_nonneg.mpr h'.1), sub_le_iff_le_add']; exact h'.2)

/-- The level equal to exp peak is high enough that neither sign can
be read before (or at) crossing. -/
lemma between {d d' U D W} {σ}
    (h : s.Hit U D (exp (l.peak d)) σ)
    (env : s.Envelope c d)
    (j : Accurate W (-c d') (l.peak d' / l.γ))
    (gap : U + W < l.peak d' / l.γ - l.peak d / l.γ) :
    l.mark x σ (exp (l.peak d)) ∈ Ioo (c d) (c d') := by
  have k := h.accuracy
  rw [log_exp] at k
  refine ⟨lt_of_not_ge fun le => ?_, neg_lt_neg_iff.mp (k.later j gap)⟩
  have pol σ t : polarity σ t ≤ |t| := by
    cases σ with
    | none => exact le_rfl
    | some b => cases b; exact neg_le_abs _; exact le_abs_self _
  exact (lt_add_of_pos_left _ zero_lt_one).not_ge <|
    (env _ h.least.1.1 le).trans (h.least.1.2.symm.trans_le (pol _ _))

/-- Starting at gap exp(−d), a fixed shift A traverses a full period in log
remaining time and includes readings equal to ± exp(peak d); we know this
because we can predict *both* crossing and first mark log times with bounded
errors. All readings in between occur by continuity. The elapsed estimate,
against the second peak, uses bounded change in peak. -/
lemma sweep [Carrier.LevelAPI] [KAPI] (i : s.Inverse b c)
    (env : ∀ᶠ d in atTop, s.Envelope c d) :
    ∃ A > 0, ∃ C, ∀ᶠ d in atTop, l.Sweep x c A C d := by
  obtain ⟨W, h⟩ := s.remaining i
  obtain ⟨U, _, m⟩ := s.hits
  obtain ⟨A, pos, D, k⟩ := s.span <|
    max (U+W) (max (log 2 + W + W) (l.c.decay * l.c.T + W + W))
  refine ⟨A, pos, max D (max W (W + log 2 + D/l.γ)), ?_⟩
  have shift := tendsto_atTop_add_const_right _ A tendsto_id
  filter_upwards [h, shift.eventually h, k, env, (tendsto_exp_atTop.comp s.peak_top).eventually m,
    i.right, shift.eventually i.right]
    with d h₁ h₂ pair ne hits r₁ r₂
  obtain ⟨g, step⟩ := max_lt_iff.mp pair.1
  obtain ⟨g₁, g₂⟩ := max_lt_iff.mp step
  have short := h₁.shorter h₂ g₁.le
  have diff := h₁.diff h₂.pos short
  rw [neg_sub_neg] at diff
  have acc := s.adjust diff (pair.2 _ (right_mem_Icc.mpr (le_add_of_nonneg_right pos.le)))
  refine {
    earlier := short
    period := ((lt_sub_iff_add_lt).mpr (lt_sub_iff_add_lt.mpr g₂)).trans_le (h₁.sep h₂)
    stable d' hw := le_max_of_le_left (pair.2 d' hw)
    remaining := h₁.mono (le_max_of_le_right (le_max_left ..))
    elapsed := acc.mono (le_max_of_le_right (le_max_right ..))
    covers := ?_ }
  intro K hK
  have sub : Ioo (c d) (c (d+A)) ⊆ arc :=
    fun _ ht => ⟨r₁.1.1.trans ht.1.le, ht.2.trans r₂.1.2⟩
  have within σ := s.between (hits σ) ne h₂ g
  have in_range : K ∈ x.k l.g '' Ioo (c d) (c (d+A)) := by
    refine isPreconnected_Ioo.intermediate_value (within (some false)) (within (some true))
      (s.k_cont.mono (sub.trans i.in_j)) ⟨?_, ?_⟩
    · exact (neg_eq_iff_eq_neg.mp (hits (some false)).least.1.2).trans_le (abs_le.mp hK).1
    · exact (abs_le.mp hK).2.trans_eq (hits (some true)).least.1.2.symm
  obtain ⟨t, ht, e⟩ := in_range
  refine ⟨s.imageY t, ⟨r₁.2.symm.trans_lt (i.strict r₁.1 (sub ht) ht.1),
    (i.strict (sub ht) r₂.1 ht.2).trans_eq r₂.2⟩, ?_⟩
  rw [i.left (sub ht)]
  exact ⟨ht, e⟩

/-! ### Joint cluster set -/

open Asymptotics
omit s

lemma abs_signed (k) : |signedLog k| = log (1 + |k|) := by
  rw [signedLog, apply_ite abs, abs_neg, ite_self]
  exact abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (abs_nonneg _)))

lemma signed_range {y B} (hy : |y| ≤ B) : ∃ k, |k| ≤ exp B ∧ signedLog k = y := by
  let a := exp |y| - 1
  have pos : 0 ≤ a := sub_nonneg.mpr (one_le_exp (abs_nonneg y))
  have bound : |a| ≤ exp B := (abs_of_nonneg pos).trans_le
    ((sub_le_self _ zero_le_one).trans (exp_le_exp.mpr hy))
  have read : log (1 + |a|) = |y| := by rw [abs_of_nonneg pos]; simp [a]
  rcases lt_or_ge y 0 with h|h
  · have p : 0 < a := sub_pos.mpr (one_lt_exp_iff.mpr (abs_pos.mpr h.ne))
    exact ⟨-a, by rwa [abs_neg], by rw [signedLog, ite_eq_left (neg_neg_of_pos p), abs_neg,
      read, abs_of_neg h, neg_neg]⟩
  · exact ⟨a, bound, by rw [signedLog, ite_eq_right pos.not_gt, read, abs_of_nonneg h]⟩

lemma asymptotic {f g : ℝ → ℝ} (C : ℝ) (h : Tendsto g atTop atTop)
    (k : ∀ᶠ d in atTop, |f d - g d| ≤ C) : f ~[atTop] g :=
  ((isBigO_one_iff ℝ (f := f - g) (l := atTop)).mpr ⟨C, k⟩).trans_isLittleO (one_little h)

lemma select {p : ℝ → ℝ → Prop} (h : ∀ᶠ x in atTop, ∃ y, p x y) :
    ∃ f : ℝ → ℝ, ∀ᶠ x in atTop, p x (f x) :=
  ⟨fun x => Classical.epsilon (p x), h.mono fun x h => Classical.epsilon_spec (p := p x) h⟩

/-- Where P/d approaches r, target Q = z P, z r = q. Arrange this target
exactly by sweeping d within bounded distance (both d and P stable to
lower order). -/
lemma wedge {P Q : ℝ → ℝ} (p : Tendsto P atTop atTop)
    (bound : ∀ᶠ d in atTop, |Q d| ≤ P d)
    (A C : ℝ) (covers : ∀ᶠ d in atTop, ∀ y, |y| ≤ P d →
      ∃ t, |t - d| ≤ A ∧ |P t - P d| ≤ C ∧ Q t = y)
    (r q : ℝ) :
    MapClusterPt (r,q) atTop (fun d => (P d / d, Q d / d)) ↔
      MapClusterPt r atTop (fun d => P d / d) ∧ |q| ≤ r := by
  constructor
  · rintro h
    obtain ⟨u, hu, m⟩ := mapClusterPt_iff_ultrafilter.mp h
    rw [nhds_prod_eq] at m
    refine ⟨mapClusterPt_iff_ultrafilter.mpr ⟨u, hu, m.fst⟩,
      le_of_tendsto_of_tendsto m.snd.abs m.fst (hu ?_)⟩
    filter_upwards [bound, eventually_ge_atTop 0] with d h pos
    change |Q d / d| ≤ _
    rw [abs_div, abs_of_nonneg pos]
    exact div_le_div_of_nonneg_right h pos
  rintro ⟨h, qr⟩
  have image : q ∈ (fun z => z*r) '' Icc (-1) 1 :=
    intermediate_value_Icc (by norm_num) (continuousOn_id.mul continuousOn_const)
      (by simpa using abs_le.mp qr)
  obtain ⟨z, hz, rfl⟩ := image
  obtain ⟨u, hu, m⟩ := mapClusterPt_iff_ultrafilter.mp h
  have start : ∀ᶠ d in atTop, ∃ t, |t-d| ≤ A ∧ |P t - P d| ≤ C ∧ Q t = z*P d := by
    filter_upwards [covers, p.eventually (eventually_ge_atTop 0)] with d cov pos
    apply cov
    rw [abs_mul, abs_of_nonneg pos]
    exact mul_le_of_le_one_left pos (abs_le.mpr hz)
  obtain ⟨f, hf⟩ := select start
  have a := asymptotic A tendsto_id (hf.mono fun _ => And.left)
  have b := asymptotic C p (hf.mono fun _ h => h.2.1)
  refine MapClusterPt.of_comp (a.symm.tendsto_atTop tendsto_id) <|
    mapClusterPt_iff_ultrafilter.mpr ⟨u, hu,
      (((b.div a).mono hu).symm.tendsto_nhds m).prodMk_nhds ?_⟩
  have k : Tendsto (fun d => P d / f d) u (𝓝 r) :=
    (((IsEquivalent.refl (u := P)).div a).mono hu).symm.tendsto_nhds m
  refine (k.const_mul z).congr' ((hf.filter_mono hu).mono fun d h => ?_)
  dsimp only
  rw [h.2.2, mul_div_assoc]

/-! ### Assembly -/

include s

lemma transit [GeoAPI] [PathTheory] [PushAPI] [KAPI] [Carrier.LevelAPI] :
    ∃ c, l.Transit x c := by
  obtain ⟨b, c, i⟩ := s.inverse
  have cross := s.crossing i
  have env := s.envelope cross
  have sweep := s.sweep i env
  refine ⟨c, s.contact, cross, s.ending i, s.peak_top, s.sharp_bound cross, sweep, ?_⟩
  obtain ⟨A, _, C, k⟩ := sweep
  apply wedge s.peak_top _ A C
  · filter_upwards [k] with d hd y hy
    obtain ⟨z, hz, e⟩ := signed_range hy
    obtain ⟨t, ht, _, read⟩ := hd.covers z hz
    exact ⟨t, (abs_of_pos (sub_pos.mpr ht.1)).trans_le (sub_le_iff_le_add'.mpr ht.2.le),
      hd.stable t (Ioo_subset_Icc_self ht), read.symm ▸ e⟩
  · filter_upwards [cross, env] with d hd e
    rw [abs_signed, log_le_iff_le_exp (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))]
    exact e _ hd.1 le_rfl

end Trip

public lemma arc [Lor.GeoAPI] [Lor.PathTheory] [Lor.PushAPI] [KAPI] [Carrier.LevelAPI] :
    ArcAPI where
  arises r e v _ g :=
    let s := Trip.mk r e g
    ⟨s.physical, s.paired v, s.transit⟩

end
end Law.Line
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Law.Line.arc
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
