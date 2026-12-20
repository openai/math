module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Central
public import OAI.NumberTheory.ShaFiniteness.Flags.Spread
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Flags from chain scores
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.FChain
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open MeasureTheory
open OAI.NumberTheory.ShaFiniteness.WProd (get)

variable {L : Type*} [RankLat L] (c : FChain L)

/-- A score threshold specifies an edge (all layers above threshold included,
all other layers excluded). -/
def Selects (s : c.ι → ℝ) (t : ℝ) (U : L) : Prop :=
  ∀ i, if t ≤ s i then c.hi i ≤ U else U ≤ c.lo i

variable {c} {s : c.ι → ℝ} {t : ℝ} {U : L}

theorem canCatF_center (hs : Antitone s) : c.CanCatF (c.center s) := by
  intro t i j h
  rw [center, WProd.cut_central, WProd.cut_central]
  rcases le_or_gt t (s j) with l|r
  · exact .inl (ite_eq_left (l.trans (hs h.le)))
  · exact .inr (ite_eq_right r.not_ge)

theorem selects_sup (hs : Antitone s) (t : ℝ) :
    c.Selects s t (⨆ i, ⨆ (_ : t ≤ s i), c.hi i) := by
  intro i
  split
  · rename_i h
    exact le_iSup_of_le i (le_iSup_of_le h le_rfl)
  · rename_i h
    exact iSup_le fun j => iSup_le fun k =>
      c.disjoint (lt_of_not_ge (fun g => h (k.trans (hs g))))

theorem Selects.edge (h : c.Selects s t U) : c.Edge U := by
  refine edge_of_side fun i => ?_
  have k := h i
  split at k
  · exact .inl k
  · exact .inr k

theorem Selects.grade (h : c.Selects s t U) :
    c.grade U = cut (c.center s) t := by
  refine WProd.ext fun i => ?_
  rw [center, WProd.cut_central]
  have k := h i
  split
  · rename_i hi; rw [ite_eq_left hi] at k; exact c.grade_apply_of_hi k
  · rename_i hi; rw [ite_eq_right hi] at k; exact c.grade_apply_of_lo k

theorem Selects.cat (h : c.Selects s t U) :
    c.cat (cut (c.center s) t) = U := by
  rw [← h.grade, h.edge.aligned.cat_grade]

theorem flag_eq_catF (hs : Antitone s) : c.flag s = c.catF (c.center s) := by
  unfold flag catF pushF push
  rw [funext (fun t => (selects_sup hs t).cat)]

theorem Selects.cut_flag (h : c.Selects s t U) (hs : Antitone s) :
    cut (c.flag s) t = U := by
  rw [flag_eq_catF hs, (canCatF_center hs).cut_catF, h.cat]

theorem cut_flag (hs : Antitone s) (t : ℝ) :
    cut (c.flag s) t = ⨆ i, ⨆ (_ : t ≤ s i), c.hi i :=
  (selects_sup hs t).cut_flag hs

theorem selects_flag (hs : Antitone s) (t : ℝ) :
    c.Selects s t (cut (c.flag s) t) := by
  rw [cut_flag hs]
  exact selects_sup hs _

theorem edge_cut_flag (hs : Antitone s) (t : ℝ) : c.Edge (cut (c.flag s) t) :=
  (selects_flag hs _).edge

theorem alignedF_flag (hs : Antitone s) : c.AlignedF (c.flag s) :=
  fun _ => (edge_cut_flag hs _).aligned

theorem simple_flag (hs : Antitone s) : Simple (c.flag s) := by
  rw [flag_eq_catF hs]
  exact (canCatF_center hs).simple_catF (c.simple_center _)

theorem simpleOn_flag {D : Set L} (hs : Antitone s) (h : ∀ u, c.Edge u → u ∈ D) :
    SimpleOn D (c.flag s) :=
  ⟨simple_flag hs, fun _ => h _ (edge_cut_flag hs _)⟩

theorem hi_le_cut_flag (hs : Antitone s) {i} (h : t ≤ s i) : c.hi i ≤ cut (c.flag s) t := by
  simpa only [ite_eq_left h] using selects_flag hs t i

theorem cut_flag_le_lo (hs : Antitone s) {i} (h : s i < t) : cut (c.flag s) t ≤ c.lo i := by
  simpa only [ite_eq_right h.not_ge] using selects_flag hs t i

theorem cut_flag_score (hs : StrictAnti s) (i) : cut (c.flag s) (s i) = c.hi i := by
  refine Selects.cut_flag (fun j => ?_) hs.antitone
  split
  · rename_i h; exact c.mono_hi (le_of_not_gt (fun l => (hs l).not_ge h))
  · rename_i h; exact c.disjoint (lt_of_not_ge (fun g => h (hs.antitone g)))

theorem edge_iff_flag (hs : StrictAnti s) :
    c.Edge U ↔ ∃ t, cut (c.flag s) t = U := by
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact (simple_flag hs.antitone).bot_mem
    · exact ⟨s i, cut_flag_score hs _⟩
  · rintro ⟨_,rfl⟩
    exact edge_cut_flag hs.antitone _

theorem flag_le_flag {s' : c.ι → ℝ} (hs : Antitone s) (hs' : Antitone s') (h : s ≤ s') :
    c.flag s ≤ c.flag s' := by
  refine le_iff_cut.mpr fun t => ?_
  rw [cut_flag hs]
  exact iSup_le fun i => iSup_le fun k => hi_le_cut_flag hs' (k.trans (h i))

theorem gradeF_flag (hs : Antitone s) : c.gradeF (c.flag s) = c.center s := by
  rw [flag_eq_catF hs, (canCatF_center hs).gradeF_catF]

theorem flag_eq_of_grade (hs : Antitone s) {x} (h : c.gradeF x = c.center s) :
    c.flag s = x :=
  (alignedF_flag hs).unique ((gradeF_flag hs).trans h.symm)

theorem flag_const (c : FChain L) (a : ℝ) : c.flag (fun _ => a) = anchor a :=
  flag_eq_of_grade antitone_const ((c.gradeF_anchor _).trans (WProd.central_const _).symm)

theorem inCap_flag {a b : ℝ} (hs : Antitone s) (lo : ∀ i, a ≤ s i) (hi : ∀ i, s i ≤ b) :
    InCap a b (c.flag s) :=
  ⟨(c.flag_const a).symm.trans_le (flag_le_flag antitone_const hs lo),
   (flag_le_flag hs antitone_const hi).trans_eq (c.flag_const b)⟩

theorem flag_add {s' : c.ι → ℝ} (hs : Antitone s) (hs' : Antitone s') :
    c.flag (s + s') = cadd (c.flag s) (c.flag s') := by
  refine flag_eq_of_grade (hs.add hs') ?_
  rw [(alignedF_flag hs).gradeF_cadd, gradeF_flag hs, gradeF_flag hs']
  exact (WProd.central_add ..).symm

theorem flag_smul {r : ℝ} (hr : 0 ≤ r) (hs : Antitone s) :
    c.flag (r • s) = dil r (c.flag s) := by
  refine flag_eq_of_grade (fun _ _ h => mul_le_mul_of_nonneg_left (hs h) hr) ?_
  rw [gradeF_dil, gradeF_flag hs]
  exact (WProd.central_smul _ hr).symm

theorem len_flag (hs : Antitone s) : len (c.flag s) = ∑ i, c.mass i * s i := by
  rw [← c.len_gradeF, gradeF_flag hs, len_center]

theorem size_flag_sq (hs : Antitone s) : size (c.flag s) ^ 2 = ∑ i, c.mass i * s i ^ 2 := by
  rw [← c.size_gradeF, gradeF_flag hs, size_center_sq]

theorem pair_flag_gradeF (hs : Antitone s) (x : F L) :
    pair x (c.flag s) = pair (c.gradeF x) (c.center s) := by
  rw [pair_comm, ← (alignedF_flag hs).pair_gradeF, gradeF_flag hs, pair_comm]

theorem pair_flag (hs : Antitone s) (x : F L) :
    pair x (c.flag s) =
      ∑ i, s i * (pair x (indic (c.hi i)) - pair x (indic (c.lo i))) := by
  rw [pair_flag_gradeF hs, pair_center]
  simp only [len_get_gradeF]

theorem pair_flag_flag {s' : c.ι → ℝ} (hs : Antitone s) (hs' : Antitone s') :
    pair (c.flag s) (c.flag s') = ∑ i, c.mass i * (s i * s' i) := by
  rw [pair_flag_gradeF hs', gradeF_flag hs]
  simp only [center, WProd.pair_central_central, total_layer, one_mul]

theorem dist_flag_sq {s' : c.ι → ℝ} (hs : Antitone s) (hs' : Antitone s') :
    dist (c.flag s) (c.flag s') ^ 2 = ∑ i, c.mass i * (s i - s' i) ^ 2 := by
  rw [dist_sq_eq, size_flag_sq hs, size_flag_sq hs', pair_flag_flag hs hs',
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Refine.flag {d : FChain L} (r : c.Refine d) (hs : Antitone s) :
    d.flag (s ∘ r.parent) = c.flag s := by
  refine flag_eq_of_grade (hs.comp_monotone r.mono) ?_
  rw [← r.trF_gradeF, gradeF_flag hs, r.trF_center]

theorem strictify_flag (hs : Antitone s) :
    c.strictify.flag (fun i => s i.1) = c.flag s :=
  c.strictifyRefine.flag hs

section
variable {M : Type*} [RankLat M] {f : L → M}

theorem cut_flag_mapOn {m b v} (hs : Antitone s) (t : ℝ) :
    cut ((c.mapOn f m b v).flag s) t = f (cut (c.flag s) t) := by
  refine Selects.cut_flag (fun i => ?_) hs
  have e := edge_cut_flag hs t
  split
  · rename_i h; exact m (c.edge_hi i) e (hi_le_cut_flag hs h)
  · rename_i h; exact m e (c.edge_lo i) (cut_flag_le_lo hs (not_le.mp h))

theorem pushF_flag {r} (p : Push r f) (hs : Antitone s) :
    pushF f (c.flag s) = (c.map f p.mono p.bot p.top).flag s :=
  cut_ext fun t => (p.cut_pushF ..).trans (cut_flag_mapOn hs t).symm

end

/-! ## Evaluation of the layer extension -/

/-- At a chain flag, layer integration of any function vanishing at bottom
is the contraction of layer scores with endpoint increments. -/
theorem integral_layer_flag {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] (hs : Antitone s) {f : L → A} (hb : f ⊥ = 0) :
    ∫ t, (f (cut (c.flag s) t) - if t ≤ 0 then f ⊤ else 0) =
      ∑ i, s i • (f (c.hi i) - f (c.lo i)) := by
  let Δ i := f (c.hi i) - f (c.lo i)
  let g i (t : ℝ) := (if t ≤ s i then Δ i else 0) - if t ≤ 0 then Δ i else 0
  have e (t : ℝ) : (∑ i, g i t) =
      f (cut (c.flag s) t) - if t ≤ 0 then f ⊤ else 0 := by
    unfold g Δ
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, c.telesc_prefix f
      (fun i => hi_le_cut_flag hs) (fun i h => cut_flag_le_lo hs (not_le.mp h)), hb, sub_zero]
    by_cases h : t ≤ 0
    · simp only [h, ite_true, c.telesc', hb, sub_zero]
    · simp [h]
  have h (i) : Integrable (g i) ∧ ∫ t, g i t = s i • Δ i := by
    rcases le_total 0 (s i) with hi|hi
    · have eq : g i = (Set.Ioc 0 (s i)).indicator (fun _ => Δ i) := by
        funext t
        by_cases k : t ≤ 0
        · simp [g, k, k.trans hi, k.not_gt]
        · simp [g, Set.indicator_apply, k, not_le.mp k]
      rw [eq]
      refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _), ?_⟩
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
      simp [hi]
    · have eq : g i = (Set.Ioc (s i) 0).indicator (fun _ => -Δ i) := by
        funext t
        by_cases k : t ≤ s i
        · simp [g, k, k.trans hi, k.not_gt]
        · by_cases j : t ≤ 0 <;> simp [g, k, not_le.mp k, j]
      rw [eq]
      refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _), ?_⟩
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
      simp [hi]
  rw [← funext e, integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

theorem spread_flag (hs : Antitone s) {f : L → ℝ} (hb : f ⊥ = 0) :
    spread f (c.flag s) = ∑ i, s i * (f (c.hi i) - f (c.lo i)) :=
  integral_layer_flag hs hb

/-! ## Quantitative separation of endpoints -/

theorem pair_flag_indic (hs : Antitone s) (U : L) :
    pair (c.flag s) (indic U) = ∑ i, s i * len (c.grade U i) := by
  rw [pair_comm, pair_flag_gradeF hs, pair_center, gradeF_indic]
  simp only [WProd.get_indic, indic, len_ind]

theorem pair_flag_net (hs : Antitone s) (U : L) (t : ℝ) :
    pair (c.flag s) (indic U) - t * len U = ∑ i, (s i - t) * len (c.grade U i) := by
  rw [pair_flag_indic hs, ← c.len_grade U, RProd.len_eq, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]

/-- At price in the gap, the chain weight picks out the intervening endpoint with
a linear penalty for every deviation. -/
theorem separate (hs : Antitone s) {δ : ℝ} {A : L}
    (h : ∀ i, (c.hi i ≤ A ∧ t + δ ≤ s i) ∨ (A ≤ c.lo i ∧ s i + δ ≤ t))
    (U : L) :
    δ * dist A U ≤ (pair (c.flag s) (indic A) - t * len A) -
      (pair (c.flag s) (indic U) - t * len U) := by
  have a : c.Edge A := edge_of_side fun i => (h i).imp And.left And.left
  rw [pair_flag_net hs, pair_flag_net hs, ← a.aligned.dist_grade, RProd.dist_eq,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases h i with ⟨l,k⟩|⟨r,k⟩
  · rw [c.grade_apply_of_hi l, dist_comm, dist_top, ← mul_sub]
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (len_le_total _))
  · rw [c.grade_apply_of_lo r, dist_comm, dist_bot, len_bot, mul_zero, zero_sub, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (len_nonneg _)

theorem Edge.exists_gap (ha : c.Edge U) (hs : Antitone s) {δ : ℝ}
    (sep : ∀ ⦃i j⦄, i < j → s j + 2 * δ ≤ s i) :
    ∃ t, ∀ i, (c.hi i ≤ U ∧ t + δ ≤ s i) ∨ (U ≤ c.lo i ∧ s i + δ ≤ t) := by
  rcases ha with rfl|⟨j,rfl⟩
  · obtain ⟨m,h⟩ := (Set.finite_range s).bddAbove
    exact ⟨m + δ, fun i => .inr ⟨bot_le, add_le_add_left (h (Set.mem_range_self i)) _⟩⟩
  · refine ⟨s j - δ, fun i => ?_⟩
    rcases le_or_gt i j with l|g
    · exact .inl ⟨c.mono_hi l, by rw [sub_add_cancel]; exact hs l⟩
    · exact .inr ⟨c.disjoint g, by linarith [sep g]⟩

open Filter Topology in
theorem exists_uniform_gap (hs : StrictAnti s) :
    ∃ δ > (0 : ℝ), ∀ ⦃i j⦄, i < j → s j + 2 * δ ≤ s i := by
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i < j → s j + 2 * δ ≤ s i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have p : 0 < (s i - s j) / 2 := by linarith [hs h]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with δ hδ _
      have : δ < (s i - s j) / 2 := hδ
      linarith
    · exact .of_forall (fun _ h' => (h h').elim)
  obtain ⟨δ,h,k⟩ := (eventually_mem_nhdsWithin.and ev).exists
  exact ⟨δ,h,k⟩

theorem exists_separation (hs : StrictAnti s) :
    ∃ δ > (0 : ℝ), ∀ A, c.Edge A → ∃ t, ∀ U,
      δ * dist A U ≤ (pair (c.flag s) (indic A) - t * len A) -
        (pair (c.flag s) (indic U) - t * len U) := by
  obtain ⟨δ,hδ,h⟩ := exists_uniform_gap hs
  refine ⟨δ,hδ,fun A ha => ?_⟩
  obtain ⟨t,g⟩ := ha.exists_gap hs.antitone h
  exact ⟨t,separate hs.antitone g⟩

/-! ## Representing arbitrary simple flags -/

/-- Chain from upper endpoints, monotone with supremum top. -/
def ofHi {I : Type} [LinearOrder I] [Fintype I] (f : I → L)
    (mono : Monotone f) (top : ⨆ i, f i = (⊤ : L)) : FChain L :=
  ofSteps (fun i => ⨆ j, ⨆ (_ : j < i), f j) f
    (fun _ => iSup_le fun _ => iSup_le fun h => mono h.le)
    (fun {i _} h => le_antisymm (le_iSup_of_le i (le_iSup_of_le h.lt le_rfl))
      (iSup_le fun _ => iSup_le fun k => mono (h.le_of_lt k)))
    (fun h => bot_unique (iSup_le fun _ => iSup_le fun k => (k.not_ge (h k.le)).elim))
    (fun {i} h => top_unique (top.symm.trans_le
      (iSup_le fun j => mono ((le_total j i).elim id (fun e => h e)))))
    (fun _ => top_unique (top.symm.trans_le (iSup_le isEmptyElim)))

section
variable {g : Levels} {x : F L}

/-- Chain realizing a flag supported on a grid. -/
def ofLevels (h : g.Supports x) : FChain L :=
  ofHi (fun i : (Fin (g.n + 1))ᵒᵈ => cut x (g (OrderDual.ofDual i)))
    (fun _ _ l => (isFil_cut x).anti (g.strictMono.monotone l))
    (top_unique (le_iSup_of_le (OrderDual.toDual 0) (h.lo le_rfl).ge))

abbrev levelScores (h : g.Supports x) (i : (ofLevels h).ι) : ℝ :=
  g (OrderDual.ofDual i)

theorem strictAnti_levelScores (h : g.Supports x) : StrictAnti (levelScores h) :=
  fun _ _ l => g.strictMono l

theorem flag_ofLevels (h : g.Supports x) : (ofLevels h).flag (levelScores h) = x := by
  have hs := strictAnti_levelScores h
  have p : g.Supports ((ofLevels h).flag (levelScores h)) := by
    intro t u k
    have e (i) : t ≤ levelScores h i ↔ u ≤ levelScores h i := k _
    simp only [cut_flag hs.antitone, e]
  exact p.ext h (fun i => cut_flag_score hs (OrderDual.toDual i.succ))

end

/-- Every simple flag admits strict chain and score representation.
Then `c.Edge U ↔ ∃ t, cut x t = U` by `edge_iff_flag`. -/
theorem _root_.OAI.NumberTheory.ShaFiniteness.Simple.exists_fchain {x : F L} (hx : Simple x) :
    ∃ (c : FChain L) (s : c.ι → ℝ), c.Strict ∧ StrictAnti s ∧ c.flag s = x := by
  obtain ⟨g,h⟩ := hx.levels
  have hs := strictAnti_levelScores h
  exact ⟨(ofLevels h).strictify, fun i => levelScores h i.1,
    strict_strictify _, fun _ _ l => hs l, (strictify_flag hs.antitone).trans (flag_ofLevels h)⟩

theorem flag_le_flag_iff {s' : c.ι → ℝ} (hc : c.Strict)
    (hs : Antitone s) (hs' : Antitone s') :
    c.flag s ≤ c.flag s' ↔ s ≤ s' := by
  refine ⟨fun h i => le_of_not_gt fun k => (hc i).not_ge ?_, flag_le_flag hs hs'⟩
  exact (hi_le_cut_flag hs le_rfl).trans
    ((le_iff_cut.mp h _).trans (cut_flag_le_lo hs' k))

theorem inCap_flag_iff {a b : ℝ} (hc : c.Strict) (hs : Antitone s) :
    InCap a b (c.flag s) ↔ ∀ i, a ≤ s i ∧ s i ≤ b := by
  rw [InCap, ← c.flag_const a, ← c.flag_const b, flag_le_flag_iff hc antitone_const hs,
      flag_le_flag_iff hc hs antitone_const, forall_and]
  rfl

end OAI.NumberTheory.BSD.RADCOM.FChain
