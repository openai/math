module
public import OAI.NumberTheory.BSD.C04.G.S.MaxTailFinite
public import OAI.NumberTheory.BSD.C04.G.S.Cert
public import OAI.NumberTheory.BSD.C04.G.B.Geometry
import OAI.NumberTheory.BSD.C04.Down.Flag
import OAI.NumberTheory.BSD.C04.G.S.Estimate
import OAI.NumberTheory.BSD.C04.G.S.Realize
import OAI.NumberTheory.BSD.C04.G.P.BinFacts

/-!
# Scores sampled at right endpoints, and finite search bound

Snap age coordinates to right cell endpoints (only inside the grid).
Thus the sampled target score has superlevels covering whole target
prefixes for cells scoring high.

Compute the moments by partitioning age space; column summation in
`Round.mean`/`Round.sd` factors out. Then apply the Canvas estimate.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Round

open MeasureTheory

namespace Partition
variable (p : Partition)

def interval (i : p.Idx) := Set.Ioc (p.lo i) (p.hi i)

lemma cover {x : ℝ} (h : x ∈ Set.Ioc p.first p.last) : ∃ i, x ∈ p.interval i := by
  rw [p.cover_cells p.mark_first p.mark_last] at h
  obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp h
  exact ⟨i, hi⟩

lemma unique {x : ℝ} {i j} (hi : x ∈ p.interval i) (hj : x ∈ p.interval j) : i = j :=
  by_contra fun h => Set.disjoint_left.mp (p.disjoint h) hi hj

open Classical in
def snap (x : ℝ) := if h : ∃ i, x ∈ p.interval i then p.hi h.choose else x

lemma le_snap (x : ℝ) : x ≤ p.snap x := by
  unfold snap
  split
  · rename_i h; exact h.choose_spec.2
  · exact le_rfl

lemma snap_eq {x : ℝ} {i} (hi : x ∈ p.interval i) : p.snap x = p.hi i := by
  have h : ∃ i, x ∈ p.interval i := ⟨i, hi⟩
  rw [snap, dite_eq_left h, p.unique h.choose_spec hi]

lemma snap_mono : Monotone p.snap := by
  intro x y le
  by_cases h : ∃ i, x ∈ p.interval i
  · obtain ⟨i, hi⟩ := h
    rw [p.snap_eq hi]
    rcases le_total (p.hi i) y with h | h
    · exact h.trans (p.le_snap _)
    · rw [p.snap_eq ⟨hi.1.trans_le le, h⟩]
  · rw [snap, dite_eq_right h]; exact le.trans (p.le_snap _)

lemma snap_hi (i) : p.snap (p.hi i) = p.hi i := p.snap_eq ⟨p.lo_lt_hi i, le_rfl⟩

lemma snap_err (x : ℝ) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, p.len i ≤ d) :
    p.snap x - x ≤ d := by
  unfold snap
  split
  · rename_i e
    exact (sub_le_sub le_rfl e.choose_spec.1.le).trans (h _)
  · simpa

end Partition

variable {b : GRW} (r : Round b) (j : r.J)

def finAge (x : Age (Fin b.g)) : Fin b.D → ℝ := Fin.cases x.1 x.2

/-- Score function of a proposed tuple of age endpoints. -/
def depthScore (y : Fin b.D → ℝ) := max (1 - ∑ i, y i / r.H j i) 0

lemma depthScore_antitone : Antitone (r.depthScore j) := fun _ _ h =>
  max_le_max (sub_le_sub le_rfl (Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (h i) (r.H_pos j i).le)) le_rfl

lemma shape_depthScore (x : Age (Fin b.g)) :
    shapeScore (r.ell j) (r.smallSlope j) x = r.depthScore j (finAge x) := by
  rw [shapeScore, depthScore, Fin.sum_univ_succ]
  simp only [finAge, Fin.cases_zero, Fin.cases_succ, smallSlope, ← sub_sub, div_eq_inv_mul]
  rfl

def snappedScore (x : Age (Fin b.g)) :=
  r.depthScore j (fun i => (r.age i).snap (finAge x i))

lemma snappedScore_antitone : Antitone (r.snappedScore j) := by
  intro x y h
  refine r.depthScore_antitone j (fun i => (r.age i).snap_mono ?_)
  cases i using Fin.cases with
  | zero => exact h.1
  | succ i => exact h.2 i

lemma snappedScore_nonneg (x) : 0 ≤ r.snappedScore j x := le_max_right ..

lemma snappedScore_le (x) :
    r.snappedScore j x ≤ shapeScore (r.ell j) (r.smallSlope j) x := by
  rw [shape_depthScore]
  exact r.depthScore_antitone j (fun _ => Partition.le_snap ..)

lemma le_snappedScore (x) :
    shapeScore (r.ell j) (r.smallSlope j) x ≤
      r.snappedScore j x + Real.exp (-(r.T : ℝ)^3 / 3) := by
  let d := Real.exp (-(r.T : ℝ)^3 / 2)
  rw [shape_depthScore, snappedScore, depthScore, depthScore, ← max_add_add_right]
  refine max_le_max ?_ (by positivity)
  rw [← sub_le_iff_le_add', sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.sum_le_sum (g := fun _ => d) ?_)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    money
  · intro i _
    rw [← sub_div]
    apply (div_le_div_of_nonneg_right
      ((r.age i).snap_err _ (Real.exp_pos _).le (r.age_spec i).length) (r.H_pos j i).le).trans
    money

lemma raw_le_snappedScore (m : r.Cells) (x : Age (Fin b.g))
    (h : ∀ i, finAge x i ≤ (r.age i).hi (m i).age) :
    r.raw j m ≤ r.snappedScore j x :=
  r.depthScore_antitone j (fun i =>
    ((r.age i).snap_mono (h i)).trans_eq ((r.age i).snap_hi _))

lemma depthScore_pos {y} (hy : ∀ i, 0 ≤ y i) (h : 0 < r.depthScore j y) (i) :
    y i < r.H j i := by
  have hs : ∑ i, y i / r.H j i < 1 := by simpa [depthScore] using h
  rw [← div_lt_one (r.H_pos j i)]
  exact (Finset.single_le_sum
    (f := fun i => y i / r.H j i)
    (fun i _ => div_nonneg (hy i) (r.H_pos j i).le) (Finset.mem_univ i)).trans_lt hs

namespace Sample

/-! ## Moment quadrature -/

abbrev Keys := (i : Fin b.D) → (r.age i).Idx

def reading (a : Keys r) := r.depthScore j (fun i => (r.age i).hi (a i))

def tile (a : Keys r) : Set (Age (Fin b.g)) :=
  (r.age 0).interval (a 0) ×ˢ
  (Set.univ.pi fun i => (r.age i.succ).interval (a i.succ))

lemma measurableSet_tile (a) : MeasurableSet (tile r a) :=
  measurableSet_Ioc.prod (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc))

lemma mem_tile {a x} :
    x ∈ tile r a ↔ ∀ i, finAge x i ∈ (r.age i).interval (a i) := by
  constructor
  · intro h i
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact h.2 i (Set.mem_univ i)
  · exact fun h => ⟨h 0, fun i _ => h i.succ⟩

lemma tile_unique {a a' x} (h : x ∈ tile r a) (h' : x ∈ tile r a') : a = a' := by
  rw [mem_tile] at h h'
  exact funext fun i => (r.age i).unique (h i) (h' i)

lemma score_tile {a x} (h : x ∈ tile r a) : r.snappedScore j x = reading r j a := by
  unfold snappedScore reading
  rw [mem_tile] at h
  exact congrArg (r.depthScore j) (funext fun i => (r.age i).snap_eq (h i))

abbrev μ := ageMeasure (r.ell j) (fun _ : Fin b.g => (b.R : ℝ))

lemma sum_tile (f : ℝ → ℝ) (hf : f 0 = 0) :
    (fun x => f (r.snappedScore j x)) =ᵐ[μ r j]
      fun x => ∑ a, (tile r a).indicator (fun _ => f (reading r j a)) x := by
  filter_upwards [ageMeasure_ae _ _] with x hx
  by_cases h : ∃ a, x ∈ tile r a
  · obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) (fun a' _ ne =>
      Set.indicator_of_notMem (fun e => ne (tile_unique r e ha)) _),
      Set.indicator_of_mem ha, score_tile r j ha]
  · rw [Finset.sum_eq_zero (fun a _ => Set.indicator_of_notMem (fun e => h ⟨a,e⟩) _)]
    suffices r.snappedScore j x = 0 by rw [this, hf]
    apply le_antisymm _ (r.snappedScore_nonneg j x)
    by_contra! hs
    have pos : ∀ i, 0 < finAge x i := by
      rw [mem_ageBox] at hx
      intro i
      cases i using Fin.cases with
      | zero => exact hx.1.1
      | succ i => exact (hx.2 i).1
    have bound : ∀ i, finAge x i < r.H j i :=
      r.depthScore_pos j (fun i => (pos i).le)
        (by rw [← shape_depthScore]; exact hs.trans_le (r.snappedScore_le j x))
    have cov : ∀ i, ∃ a, finAge x i ∈ (r.age i).interval a :=
      fun i => (r.age i).cover ⟨(r.age_spec i).first.trans_lt (pos i),
        (bound i).le.trans ((r.age_spec i).H j).le_last⟩
    choose a ha using cov
    exact h ⟨a, (mem_tile r).mpr ha⟩

lemma axis (i c) {h} (hc : (r.age i).hi c < h) :
    (axisMeasure h).real ((r.age i).interval c) = (r.age i).len c / h := by
  have hh := (r.age_hi_pos i c).trans hc
  rw [axisMeasure, Partition.interval, Measure.real_def, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioo_of_left_lt hc,
    max_eq_left (r.age_lo_nonneg i c), Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← Partition.len, ENNReal.toReal_ofReal ((r.age i).len_pos c).le, div_eq_inv_mul]

def factor := (r.ell j)^2 / (b.W * (r.d : ℝ))

def base (a : Keys r) := ∏ i, (r.age i).len (a i) / r.denom i

lemma tile_mass (a) (h : reading r j a ≠ 0) :
    factor r j * (μ r j).real (tile r a) = r.ell j * base r a := by
  have bound : ∀ i, (r.age i).hi (a i) < r.H j i :=
    r.depthScore_pos j (fun _ => (r.age_hi_pos ..).le)
      (lt_of_le_of_ne (le_max_right _ _) (Ne.symm h))
  rw [μ, ageMeasure, tile, Measure.real_def, Measure.prod_prod, Measure.pi_pi,
    ENNReal.toReal_mul, ENNReal.toReal_prod, factor, base, Fin.prod_univ_succ]
  simp only [← Measure.real_def]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  · rw [axis r _ _ (show _ < r.ell j from bound 0), denom, ite_eq_left rfl]
    have := (r.ell_pos j).ne'
    field_simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [denom, ite_eq_right (Fin.succ_ne_zero i)]
    exact axis r _ _ ((bound i.succ).trans_le (by money))

lemma integral_tiles (f : ℝ → ℝ) (hf : f 0 = 0) :
    factor r j * (∫ x, f (r.snappedScore j x) ∂μ r j) =
      r.ell j * ∑ a, f (reading r j a) * base r a := by
  rw [integral_congr_ae (sum_tile r j f hf),
    integral_finsetSum _ (fun a _ => (integrable_const _).indicator (measurableSet_tile r a)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator (measurableSet_tile r a), setIntegral_const, smul_eq_mul]
  by_cases h : reading r j a = 0
  · simp [h, hf]
  rw [← mul_assoc, tile_mass r j a h]
  ring

abbrev Columns := (i : Fin b.D) → (r.col i).Idx

def shuffle : Keys r × Columns r ≃ r.Cells where
  toFun ac i := ⟨ac.2 i, ac.1 i⟩
  invFun m := (fun i => (m i).age, fun i => (m i).col)

lemma shuffle_vol (a : Keys r) (c : Columns r) :
    r.vol (shuffle r (a,c)) = base r a * ∏ i, (r.col i).len (c i) := by
  rw [vol, base, mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mass, mul_div_assoc]
  rfl

lemma columns :
    (∑ c : Columns r, ∏ i, (r.col i).len (c i)) = 2 * r.radius := by
  rw [← Fintype.prod_sum, Fin.prod_univ_succ, Partition.sum_len, r.col_spec.first,
    r.col_spec.last, Finset.prod_eq_one, mul_one]
  · ring
  · intro i _
    rw [Partition.sum_len, r.col_unit (Fin.succ_ne_zero i)]
    simp [Partition.first, Partition.last, Partition.unit]

lemma moment (f : ℝ → ℝ) (hf : f 0 = 0) :
    factor r j * (∫ x, f (r.snappedScore j x) ∂μ r j) =
      r.ell j / (2 * r.radius) * ∑ m, f (r.raw j m) * r.vol m := by
  have score (a c) : r.raw j (shuffle r (a,c)) = reading r j a := rfl
  rw [integral_tiles r j f hf, ← (shuffle r).sum_comp, Fintype.sum_prod_type]
  simp only [score, shuffle_vol, ← Finset.mul_sum, columns]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : r.radius ≠ 0 := by money
  field_simp

end Sample

end OAI.NumberTheory.BSD.C04.G.Round

namespace OAI.NumberTheory.BSD.C04.G.Search

open ShaFiniteness HeckeWeil.AR MeasureTheory RankCircuits RankCircuits.EC Round

variable {E : Geo} {b : GRW} {C : ℝ} {g : Game E b C}

namespace Match
variable (m : Match g) (j : g.r.J) (t : Tag g.r)

abbrev sheet :=
  g.probes.rep (g.r.smallBox j ((m.trial t).lo j)) g.sel (m.trial t).P

def sample : F g.A.L := (m.sheet j t).flag (g.r.snappedScore j)

lemma sheet_len :
    len ((m.sheet j t).cut ⊤) = Sample.factor g.r j := by
  rw [sheet, g.law.rep_len (g.r.smallBox_m_le ..) g.sel_ok (m.trial_ok t),
    g.r.smallBox_m, g.sel_deg]
  rfl

lemma sample_nonneg : 0 ≤ m.sample j t :=
  (m.sheet j t).flag_nonneg (g.r.snappedScore_antitone j)

lemma sample_len : len (m.sample j t) = g.r.mean j := by
  rw [sample, (m.sheet j t).len_flag (g.r.snappedScore_antitone j)
    (g.r.snappedScore_nonneg j), sheet_len]
  exact Sample.moment g.r j id rfl

lemma sample_size : size (m.sample j t) = g.r.sd j := by
  have ha := g.r.snappedScore_antitone j
  have hn := g.r.snappedScore_nonneg j
  rw [sd, ← Sample.moment g.r j (fun x => x^2) (by simp)]
  conv_lhs => rw [← Real.sqrt_sq (size_nonneg (m.sample j t))]
  rw [sample, (m.sheet j t).size_sq_flag ha hn, sheet_len]
  rfl

lemma sample_close : dist (m.sample j t) (g.old j (m.trial t)) ≤ Tiny g.r := by
  let D := m.sheet j t
  let f := g.r.snappedScore j
  let w := shapeScore (g.r.ell j) (g.r.smallSlope j)
  have hf : Antitone f := g.r.snappedScore_antitone j
  have hw : Antitone w := shapeScore_antitone (g.r.ell_pos j).le (fun i => (g.r.smallSlope_pos j i).le)
  have hd : 0 ≤ Tiny g.r := (Real.exp_pos _).le
  have lo : D.flag f ≤ D.flag w := D.flag_le hf hw fun x _ => g.r.snappedScore_le j x
  have hi : D.flag w ≤ shift (D.flag f) (Tiny g.r) := by
    refine le_iff_cut.mpr (fun u => ?_)
    rw [cut_shift, D.cut_flag hf]
    split
    · exact le_top
    · rename_i h
      rw [D.cut_flag_pos hw (by linarith)]
      apply D.cut_mono
      intro x hx
      exact (Age.mem_atLeast hf).mpr (sub_le_iff_le_add.mpr
        (((Age.mem_atLeast hw).mp hx).trans (g.r.le_snappedScore j x)))
  apply (dist_mono_left lo hi).trans
  rw [dist_comm, dist_to_shift, rate_F, g.lift.rank_left, Real.sqrt_one, one_mul, abs_of_nonneg hd]

include m in
lemma fine (geom : g.Geometry) : Fine g.r j := by
  let t : Tag g.r := default
  have hd := m.sample_close j t
  constructor
  · have h := abs_len_sub (m.sample j t) (g.old j (m.trial t))
    rw [sample_len, rate_F, g.lift.rank_left, Real.sqrt_one, one_mul] at h
    have h' := h.trans hd
    rwa [Game.old, geom.small_len _ _ (m.trial_ok t)] at h'
  · have h : |size (m.sample j t) - size (g.old j (m.trial t))| ≤ Tiny g.r :=
      (abs_dist_sub_le ..).trans hd
    rwa [sample_size, Game.old, geom.small_size _ _ (m.trial_ok t)] at h

lemma box_le {a : g.r.Addr} (ha : a.Valid) (ht : a.Tracks t.1)
    (hp : 0 < g.r.score j t.2.1 t.2.2 a.cells) :
    m.box (first a) ≤ g.r.smallBox j ((m.trial t).lo j) := by
  have hm : (first a).2 ∈ g.r.band j t.2.1 t.2.2 0 := by
    unfold score at hp
    split at hp
    · assumption
    · exact (lt_irrefl _ hp).elim
  rw [band, mem_rect, Partition.mem_cells, bandLo, bandHi, ite_eq_left rfl, ite_eq_left rfl] at hm
  refine ⟨⟨?_, ?_⟩, hm.2⟩
  · simp only [smallBox_lo, box, Trial.lo, trial, first_label a t ha ht]
    exact add_le_add le_rfl hm.1.1
  · simp only [smallBox_hi, box, Trial.lo, trial, first_label a t ha ht]
    refine (add_le_add le_rfl hm.1.2).trans_eq ?_
    ring

lemma aligns (geom : g.Geometry) : m.native.Aligned m.sample where
  nonneg := m.sample_nonneg
  size_eq := m.sample_size
  see {a} j t ha ht hp := by
    apply (m.terminal a t geom ht).trans
    apply sup_le_sup le_rfl
    refine (g.law.rep_mono (m.box_le j t ha ht hp) (g.r.smallBox_m_le ..)
      g.sel_ok g.sel_ok le_rfl (m.trial_ok t) (mask a Finset.univ)).trans ?_
    rw [sample, (m.sheet j t).cut_flag_pos (g.r.snappedScore_antitone j) hp]
    apply (m.sheet j t).cut_mono
    intro x hx
    refine (Age.mem_atLeast (g.r.snappedScore_antitone j)).mpr
      ((g.r.score_le_raw ..).trans (g.r.raw_le_snappedScore j a.cells x (fun i => ?_)))
    cases i using Fin.cases with
    | zero => exact hx.1.le
    | succ i => exact (hx.2 i (Finset.mem_univ i)).le

end Match

public theorem maxTailFinite [GeometryGap] [Round.Planner] : MaxTailFinite where
  bound {E b C} g {xs} card sep {z} hz {B} hB hB' {f f'} hf hf' := by
    obtain ⟨m, rfl⟩ := Match.exists_match (g := g) card sep
    let S := m.native.canvas m.good (m.aligns g.geom)
    let G := g.lift.tuple _ g.r.copies_pos
    have e : G ∘ diag _ = g.lift.G := funext (g.lift.tuple_diag _ _)
    have scene : Canvas.Scene S G (fun j => g.join j (g.r.initialFamily m.xs) z) z B := {
      iso := g.lift.isoGaussPi ..
      total := g.lift.rank_left
      fine j := m.fine j g.geom
      cover j t := by
        rw [e]
        exact ⟨_, m.sample_close j t, g.high_le_join j (m.trial_mem t) z⟩
      star := by money only
      hz := hz
      B₁ := hB
      B₂ := hB'
    }
    have h := Canvas.estimate scene f f' hf hf'
    rw [e] at h
    exact h

end OAI.NumberTheory.BSD.C04.G.Search
