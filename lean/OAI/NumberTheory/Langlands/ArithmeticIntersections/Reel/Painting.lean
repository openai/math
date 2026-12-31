module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.Negative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Pool.Fill
public import OAI.NumberTheory.Langlands.AlbumNear
public import OAI.NumberTheory.Langlands.Tension
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Painting

Constructing the continuous extension. A gauge packages the
uniform costs (in supremum evaluation rank distance) of dry
variation and of swelling. The same gauge prices variation
of paint, by closedness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Filter Set Arith.Place
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {R : Arith} {v : R.Place}

namespace Request

variable (r : Request p)

/-- Common scalar bound. -/
def ceiling := r.a * r.blurCost

/-- A gauge at threshold ε. -/
structure Gauge (ε δ : ℝ) : Prop where
  pos : 0 < δ
  thin : ∃ t ≥ δ, ∃ η, r.f.Thin t (r.s - r.r) η ∧
    2 * max (r.a * (r.r + r.f.cost - r.s)) 0 * η ≤ ε
  swell : r.a * r.gain * δ ≤ ε

variable {r} (c : r.f.Clean)

include c

lemma blurCost_nonneg : 0 ≤ r.blurCost :=
  add_nonneg (gain_nonneg c) (cost_nonneg c)

lemma le_ceiling : r.fee ≤ r.ceiling :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (gain_nonneg c)) r.a.prop.le

lemma ceiling_nonneg : 0 ≤ r.ceiling :=
  (r.fee_nonneg c).trans (le_ceiling c)

omit c in
private lemma small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∃ t > 0, a * t ≤ b := by
  have h : Continuous (fun t => a * t) := continuous_const.mul continuous_id'
  exact ((eventually_mem_nhdsWithin (a := 0) (s := Ioi 0)).and
    (h.continuousWithinAt.eventually (ge_mem_nhds (by simpa)))).exists

lemma gauge {ε} (he : 0 < ε) : ∃ δ, r.Gauge ε δ := by
  obtain ⟨η, hη, h⟩ := small (2 * max (r.a * (r.r + r.f.cost - r.s)) 0) he
  obtain ⟨t, ht, k⟩ := c.thins (r.s - r.r) η hη
  obtain ⟨u, hu, i⟩ := small (r.a * r.gain) he
  exact ⟨min t u, lt_min ht hu, ⟨t, min_le_left .., η, k, h⟩,
    (mul_le_mul_of_nonneg_left (min_le_right ..)
      (mul_nonneg r.a.prop.le (gain_nonneg c))).trans i⟩

/-- Threshold on tension sufficient to give ε on ordinary and evaluated metrics. -/
structure Threshold (r : Request p) (ε t : ℝ) : Prop where
  pos : 0 < ε
  total : (2 * r.ceiling) * t ≤ ε ^ 2
  normalized : (2 * r.ceiling) * (t / r.block.rank) ≤ ε ^ 2

omit c in
lemma threshold (r : Request p) {ε} (he : 0 < ε) :
    ∃ t > 0, r.Threshold ε t := by
  obtain ⟨t, ht, h⟩ := small (max (2 * r.ceiling) ((2 * r.ceiling) / r.block.rank))
    (sq_pos_of_pos he)
  rw [max_mul_of_nonneg _ _ ht.le] at h
  refine ⟨t, ht, he, (max_le_iff.mp h).1, ?_⟩
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  exact (max_le_iff.mp h).2

end Request

namespace ReelCase

variable {r : Request p} {d : ReelCase p v}

abbrev box (d : ReelCase p v) (r : Request p) : Set (v.Lat (d.base r)) :=
  Icc (shift 0 (-r.fee)) (shift 0 r.fee)

abbrev wide (d : ReelCase p v) (r : Request p) : Set (v.Lat (d.base r)) :=
  Icc (shift 0 (-r.ceiling)) (shift 0 r.ceiling)

variable (c : r.f.Clean) {ε t : ℝ}

include c

lemma box_sub : d.box r ⊆ d.wide r :=
  Icc_subset_Icc (shift_mono le_rfl (neg_le_neg (Request.le_ceiling c)))
    (shift_mono le_rfl (Request.le_ceiling c))

lemma dry_mem (x) : d.dry r x ∈ d.box r :=
  imprint_mem _ _ (Request.cost_nonneg c)

lemma threshold_dist (h : r.Threshold ε t)
    {x y} (hx : x ∈ d.wide r) (hy : y ∈ d.wide r) (k : Tension t x y) :
    dist x y ≤ ε :=
  le_of_sq_le_sq ((BTMetric.control hx hy).trans
    ((mul_le_mul_of_nonneg_left k.le
      (mul_nonneg (by norm_num) (Request.ceiling_nonneg c))).trans h.total)) h.pos.le

namespace Valid

variable (hd : d.Valid)
include hd

lemma threshold_near [LMS.RevalueAPI.{0}] (h : r.Threshold ε t)
    {x y} (hx : x ∈ d.wide r) (hy : y ∈ d.wide r) (k : Tension t x y) :
    d.Near r ε x y := by
  refine ⟨threshold_dist c h hx hy k, fun pos e => ?_⟩
  have b := k.pt_le (A := d.row r pos) e
  have dim : (d.row r pos).dim = r.block.rank := hd.law.rank_eq r.a _
  rw [dim] at b
  exact le_of_sq_le_sq ((BTMetric.control (pt_mem e hx) (pt_mem e hy)).trans
    ((mul_le_mul_of_nonneg_left b
      (mul_nonneg (by norm_num) (Request.ceiling_nonneg c))).trans h.normalized)) h.pos.le

variable {x y : r.f.Space} {δ : ℝ}

lemma value_dry (e : v.Eval) (hx : x ∈ r.f.blue) :
    e.value (d.dry r x) = r.value := by
  let := d.central
  have m := d.shelf.negative_dry hd c hx
  rw [← e.bRank_formalLat]
  change e.length.bRank (v.formalLat _ (d.shelf.reel.dry r x)) = _
  rw [m]
  exact (d.shelf.negative_eval hd e).rank_dry c hx

lemma tension_dry (g : r.Gauge ε δ)
    (hx : x ∈ r.f.blue) (hy : y ∈ r.f.blue) (h : r.f.sep x y ≤ δ) :
    Tension ε (d.dry r x) (d.dry r y) := by
  let := d.central
  change Tension ε (d.shelf.reel.dry r x) (d.shelf.reel.dry r y)
  intro e
  rw [e.wobble_eq, ← e.bGap_formalLat, ← e.bGap_formalLat,
    d.shelf.negative_dry hd c hx, d.shelf.negative_dry hd c hy]
  obtain ⟨_, ht, _, k, b⟩ := g.thin
  have u := d.shelf.negative_eval hd e
  have v := u.gap_dry c k hx hy (h.trans ht)
  have w := u.gap_dry c k hy hx ((c.symm ..).trans_le (h.trans ht))
  rw [mul_assoc, two_mul] at b
  exact (add_le_add v w).trans b

lemma tension_swell (g : r.Gauge ε δ)
    {z F} (ht : t ≤ δ) (hF : F ∈ r.blur t z) :
    ∃ x ∈ r.f.blue, r.f.sep x (r.f.obs z) ≤ δ ∧
      Tension ε (d.imprint r.a F r.blurCost) (d.dry r x) := by
  let := d.central
  obtain ⟨x, hx, i, P, k, j⟩ := hF
  have hF : F ∈ r.blur t z := ⟨x, hx, i, P, k, j⟩
  refine ⟨x, hx, i.trans ht, ?_⟩
  change Tension ε (d.shelf.reel.imprint ..) (d.shelf.reel.dry r x)
  intro e
  obtain ⟨l, b⟩ := (d.shelf.negative_eval hd e).gap_blur c hF hx k j
  rw [e.wobble_eq, ← e.bGap_formalLat, ← e.bGap_formalLat, d.shelf.negative_dry hd c hx,
    d.shelf.negative_imprint hd _ (Request.blurCost_nonneg c)
      (Request.good_blur c hF) (Request.bound_blur c hF), e.length.bGap_of_le l, add_zero]
  exact b.trans ((mul_le_mul_of_nonneg_left ht
    (mul_nonneg r.a.prop.le (Request.gain_nonneg c))).trans g.swell)

lemma dry_uniform : r.f.UniformBlue (d.dry r) := by
  intro ε hε
  obtain ⟨t, ht, h⟩ := r.threshold hε
  obtain ⟨δ, g⟩ := Request.gauge c ht
  exact ⟨δ, g.pos, fun x hx y hy i =>
    threshold_dist c h (box_sub c (dry_mem c x)) (box_sub c (dry_mem c y))
      (hd.tension_dry c g hx hy i)⟩

variable [R.Complete]

lemma fills : r.f.Fills (d.dry r) (d.paint r) :=
  c.toClear.fills_fill (hd.dry_uniform c) (fun _ _ => dry_mem c _)
    (BTMetric.isComplete_Icc _ _)

lemma painted (hx : x ∈ r.f.blue) : d.paint r x = d.dry r x :=
  (hd.fills c).eq c.toClear hx

lemma painted_mem (hx : x ∈ r.f.valid) : d.paint r x ∈ d.box r :=
  (hd.fills c).mem c.toClear (BTMetric.isComplete_Icc _ _).isClosed
    (fun _ _ => dry_mem c _) hx

lemma tension_paint (g : r.Gauge ε δ)
    (hx : x ∈ r.f.valid) (hy : y ∈ r.f.valid) (i : r.f.sep x y ≤ δ) :
    Tension ε (d.paint r x) (d.paint r y) := by
  have := c.toClear.neBot hx
  have := c.toClear.neBot hy
  refine Tension.limit ((hd.fills c x hx).comp tendsto_fst) ((hd.fills c y hy).comp tendsto_snd)
    ?_
  exact (c.toClear.close g.pos i).mono fun _ h => hd.tension_dry c g h.1 h.2.1 h.2.2

lemma tension_blur (g : r.Gauge ε δ)
    {z F} (hz : r.f.obs z ∈ r.f.valid) (ht : t ≤ δ) (hF : F ∈ r.blur t z) :
    Tension (ε + ε) (d.imprint r.a F r.blurCost) (d.stroke r z) := by
  obtain ⟨x, hx, i, k⟩ := hd.tension_swell c g ht hF
  rw [← hd.painted c hx] at k
  exact k.trans (hd.tension_paint c g (c.subset hx) hz i)

lemma value_paint (e : v.Eval) (hx : x ∈ r.f.valid) :
    e.value (d.paint r x) = r.value := by
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε he => ?_))
  obtain ⟨δ, g⟩ := Request.gauge c he
  obtain ⟨y, hy, i⟩ := c.dense hx δ g.pos
  have k := (hd.tension_paint c g (c.subset hy) hx i).symm.abs e
  rw [hd.painted c hy, hd.value_dry c e hy] at k
  simpa

lemma facts : d.PaintFacts r where
  paint_eq := hd.painted c
  bound := hd.painted_mem c
  value e := hd.value_paint c e
  rank hx := by
    rw [← integral_value]
    simp [fun e => hd.value_paint c e hx]

end Valid

lemma uniform [LMS.RevalueAPI.{0}] (he : 0 < ε) : ∃ δ > 0, r.Uniform ε δ := by
  obtain ⟨s, hs, b⟩ := r.threshold he
  obtain ⟨δ, g⟩ := Request.gauge c (half_pos hs)
  refine ⟨δ, g.pos, ?_⟩
  intro R _ v d hd
  have w {x} (hx : x ∈ r.f.valid) := box_sub c (hd.painted_mem c hx)
  constructor
  · intro x y hx hy i
    exact hd.threshold_near c b (w hx) (w hy)
      ((hd.tension_paint c g hx hy i).mono (half_lt_self hs).le)
  · intro z hz t ht F hF
    exact hd.threshold_near c b (imprint_mem _ _ (Request.blurCost_nonneg c)) (w hz)
      ((hd.tension_blur c g hz ht hF).mono (add_halves s).le)

end ReelCase

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
