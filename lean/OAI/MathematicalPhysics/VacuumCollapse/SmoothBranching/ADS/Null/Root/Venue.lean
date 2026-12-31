module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RootScore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawCost

/-!
# Bookkeeping for the critical estimates

Continuing the estimates of ADS Xflat and Xray, especially for
higher products. Here we set up localization at events. We also
introduce some tools for the multilinear expansions.

### Vertices

We localize cubic and quartic terms to **venues** (events used
in a partition, including an overflow band). Two vertices
to estimate: `cube`, symmetric, and `quarter`, ordered with
the two connection slots first.

Keeping profile bounds in a `Book`, we can estimate these vertices:

* `cube_pay`, `quarter_pay`: Cauchy bounds on local interactions;
* `cube_mirror`, `quarter_mirror`: reflection identities;
* `cube_life`, `quarter_life`: participation criteria (e.g. to
  eliminate remote interactions).

### Decompositions

We encode some decompositions by their tests (`Reduces`).

We also define inputs for these estimates. A fee will pay for
each slot, with a saving for regular and dispersed inputs:

* `Author` players accepted with this fee;
* `Voice` fields, either a single band or from a correction;
* `Whole` total fields decomposable into voices.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root

set_option autoImplicit false

public section
noncomputable section
open scoped Ultra.Auction
section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real FastInstances FastInstances.Normed

/-! ## Paying L² costs -/

section
variable {X : Type} [MeasurableSpace X]

lemma lp_transfer [Nonempty X] {μ : Hy (Measure X)} {f g : Hy (X → ℝ)}
    {b : Budget} {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (A : Hy ℝ) (s : Hy (Set X)) (hs : Ev (∀ᵐ x ∂μ, x ∈ s))
    (hf : Ev (AEStronglyMeasurable f μ)) (hg : Ev (MemLp g 2 μ))
    (h : ∀ x : Hy X, Ev (x ∈ s) → R (f x) (A * g x)) :
    Ev (MemLp f 2 μ) ∧ R (lpNorm f 2 μ) (A * lpNorm g 2 μ) := by
  obtain ⟨C, hC, cp, m⟩ := GRel.uniform (fun x => x ∈ s) f (fun x => A * g x) h
  have t : Ev (MemLp f 2 μ ∧ lpNorm f 2 μ ≤ |C*A| * lpNorm g 2 μ) := by
    filter_upwards [hs, hf, hg, m, cp] with _ hs hf hg m cp
    have l : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖((C*A) • g) x‖ := by
      filter_upwards [hs] with x hx
      simpa [abs_mul, abs_of_pos cp, mul_assoc] using m x hx
    rw [← ltwo_smul]
    have hm := hg.const_smul (C*A)
    exact ⟨hm.mono hf l, ltwo_mono hm l⟩
  refine ⟨t.mono And.left, ?_⟩
  rcases GRel.either (R := R) with rfl|rfl <;>
    aprice [t.mono And.right, hC,
      Ev.of_forall (show 0 ≤ lpNorm f 2 μ from lpNorm_nonneg)]

private lemma cs {μ : Measure X} {g h : X → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (∫ x, |g x * h x| ∂μ) ≤ lpNorm g 2 μ * lpNorm h 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hg.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hh.aestronglyMeasurable]
  have g' : MemLp g (ENNReal.ofReal 2) μ := by simpa
  have h' : MemLp h (ENNReal.ofReal 2) μ := by simpa
  simpa [abs_mul] using integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two g' h'

lemma int_pay [Nonempty X] {μ : Hy (Measure X)} {F : Hy (X → ℂ)}
    {f g : Hy (X → ℝ)}
    (A : Hy ℝ) (s : Hy (Set X)) (hs : Ev (∀ᵐ x ∂μ, x ∈ s))
    (hf : Ev (MemLp f 2 μ)) (hg : Ev (MemLp g 2 μ))
    (h : ∀ x : Hy X, Ev (x ∈ s) → ‖F x‖ ≲ A * f x * g x) :
    ‖∫ x, F x ∂μ‖ ≲ A * lpNorm f 2 μ * lpNorm g 2 μ := by
  obtain ⟨C, hC, cp, m⟩ := GRel.uniform (fun x => x ∈ s) (fun x => ‖F x‖)
    (fun x => A * f x * g x)
    (fun x hx => Budget.base.of_bound (h x hx))
  have t : Ev (‖∫ x, F x ∂μ‖ ≤ C * |A| * (lpNorm f 2 μ * lpNorm g 2 μ)) := by
    filter_upwards [hs, hf, hg, m, cp] with _ hs hf hg m cp
    refine le_trans (b := ∫ x, C * |A| * |f x * g x| ∂μ) ?_ ?_
    · refine norm_integral_le_of_norm_le ((hf.integrable_mul hg).abs.const_mul _) ?_
      filter_upwards [hs] with x hx
      simpa [abs_mul, mul_assoc] using m x hx
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (cs hf hg) (by positivity)
  aprice [t, hC]

end

/-! ## Profiles -/

section
variable [Period] [RawKit]

@[expose] def zoneVol (e : Event) := cylVol.restrict e.zone
omit [RawKit] in
instance zone_finite (e : Event) : IsFiniteMeasure (zoneVol e) := by
  unfold zoneVol; infer_instance
@[expose] def rent (e : Event) (g : ESU → ℝ) := lpNorm g 2 (zoneVol e)
@[expose] def line (v : RawField) (x : ESU) := ‖toFn (projectConn v) x‖

omit [RawKit] in
lemma measurable_zone [LocalGeoAPI] (e : Event) : MeasurableSet e.zone := by
  apply measurableSet_le _ measurable_const
  exact (GeoMetric.continuous_cdist.comp (continuous_id.prodMk continuous_const)).measurable

end

section
variable [HPeriod] {e : Hy Event}

@[expose] def Limit (e : Hy Event) (f : Hy (ESU → ℝ)) (A : Hy ℝ) (b : Budget) :=
  ∀ x : Hy ESU, Ev (x ∈ e.zone) → f x ≲[b] A

variable [LocalGeoAPI] {b : Budget} {f g : Hy (ESU → ℝ)}

lemma zone_ae (f : Hy Event) : Ev (∀ᵐ x ∂zoneVol f, x ∈ f.zone) :=
  .of_forall (ae_restrict_mem (measurable_zone _))

lemma product_pay {A : Hy ℝ}
    (hf : Ev (AEStronglyMeasurable f (zoneVol e))) (h : Limit e f A b)
    (hg : Ev (MemLp g 2 (zoneVol e))) :
    Ev (MemLp (f*g) 2 (zoneVol e)) ∧ rent e (f*g) ≲[b] A * rent e g := by
  refine lp_transfer A _ (zone_ae e) ?_ hg (fun x hx => (h x hx).mul .rfl)
  filter_upwards [hf, hg] with _ u v
  exact u.mul v.aestronglyMeasurable

end

section

variable [Request] [Design] [Scene] [RawKit]

/-- Qualifications of a field at a frequency, sufficient for
estimating vertices. -/
structure Book (e : Hy Event) (p : Hy ℝ) (v : Hy RawField) : Prop where
  freq : Ev (0 < p)
  stock : 1 ≲[coarse] p
  conorm : Conorm v
  line_meas : Ev (AEStronglyMeasurable (line v) (zoneVol e))
  sup : Limit e (line v) 1 coarse
  mem : Ev (MemLp (fieldMag p v) 2 (zoneVol e))
  rough : rent e (fieldMag p v) ≲[coarse] 1

namespace Book

variable {e : Hy Event} {p q : Hy ℝ} {x y : Hy RawField}

lemma thru_line (hx : Book e p x) (t : Hy ESU) :
    line x t ≲ fieldMag p x t / p := by
  have h : Ev (p * line x t ≤ fieldMag p x t ∧ 0 ≤ line x t) := by
    unfold fieldMag line
    apply Ev.of_forall
    intro
    exact ⟨le_add_of_nonneg_left (by positivity), norm_nonneg _⟩
  aprice [hx.freq, h]

lemma thru_phase (hx : Book e p x) (t : Hy ESU) :
    ‖realizePhase x t‖ ≲ fieldMag p x t := by
  have h : Ev (‖realizePhase x t‖ ≤ fieldMag p x t) := hx.freq.mono fun hp =>
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _))
      (mul_nonneg hp.le (norm_nonneg _))
  aprice [h]

lemma mag_meas (hx : Book e p x) :
    Ev (AEStronglyMeasurable (fieldMag p x) (zoneVol e)) :=
  hx.mem.mono fun h => h.aestronglyMeasurable

variable [LocalGeoAPI]

lemma wedge_mem (hx : Book e p x) (hy : Book e q y) :
    Ev (MemLp (line x * fieldMag q y) 2 (zoneVol e)) :=
  (product_pay hx.line_meas hx.sup hy.mem).1

lemma wedge (hx : Book e p x) (hy : Book e q y) :
    rent e (line x * fieldMag q y) ≲[coarse] rent e (fieldMag q y) := by
  simpa only [one_mul] using (product_pay hx.line_meas hx.sup hy.mem).2

lemma wedge_rough (hx : Book e p x) (hy : Book e q y) :
    rent e (line x * fieldMag q y) ≲[coarse] 1 :=
  (hx.wedge hy).trans hy.rough

lemma wedge_compare (hx : Book e p x) (hy : Book e q y)
    (h : Ev (MemLp (fieldMag p x * fieldMag q y) 2 (zoneVol e))) :
    rent e (line x * fieldMag q y) ≲ rent e (fieldMag p x * fieldMag q y) / p := by
  simp only [div_eq_inv_mul]
  apply Budget.bound_base.mp
  refine (lp_transfer _ _ (zone_ae e) ((hx.wedge_mem hy).mono fun h => h.aestronglyMeasurable) h ?_).2
  intro t _
  simp only [Pi.mul_apply]
  aprice [hx.thru_line t]

lemma deal (hx : Book e p x) (hy : Book e q y)
    {b : Budget} {A : Hy ℝ} (h : Limit e (fieldMag p x) A b) :
    Ev (MemLp (fieldMag p x * fieldMag q y) 2 (zoneVol e)) ∧
    rent e (fieldMag p x * fieldMag q y) ≲[b] A * rent e (fieldMag q y) :=
  product_pay hx.mag_meas h hy.mem

end Book

@[expose] def Hits (e : Hy Event) (p : Hy ℝ) (x : Hy RawField) : Prop :=
  ∃ t : Hy ESU, Ev (t ∈ e.zone) ∧ ¬ fieldMag p x t ≺[coarse] 1

@[expose] def Pays (e : Hy Event) (p : Hy ℝ) (x : Hy RawField) : Prop :=
  ¬ rent e (fieldMag p x) ≺[coarse] 1

variable {e : Hy Event} {p q : Hy ℝ} {x y : Hy RawField}

omit [RawKit] in
lemma rent_const [Sparse] :
    rent e (fun _ => 1) ≲[coarse] 1 := by
  have h : Ev (rent e (fun _ => 1) ≤ lpNorm (fun _ => (1:ℝ)) 2 cylVol ∧
      0 ≤ rent e (fun _ => 1)) :=
    .of_forall ⟨ltwo_mono_measure (memLp_const _) (Measure.restrict_le_self), lpNorm_nonneg⟩
  have g : Ev (lpNorm (fun _ => (1:ℝ)) 2 cylVol = cylVol.real Set.univ ^ (2:ℝ)⁻¹) := by
    apply Ev.of_forall
    intro
    rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) aestronglyMeasurable_const]
    simp
  aprice [h, g, vol_cost, (show faint ≤ coarse from Budget.subpow_le_poly ..),
    Ev.of_forall (show 0 ≤ cylVol.real Set.univ from measureReal_nonneg)]

variable [LocalGeoAPI]

lemma Book.hit [Sparse] (hx : Book e p x) (h : Pays e p x) : Hits e p x := by
  by_contra! nh
  have nt (t : Hy ESU) (ht : Ev (t ∈ e.zone)) : fieldMag p x t ≺₀[coarse] 1 := by
    aprice [show fieldMag p x t ≺[coarse] 1 from by
      by_contra g
      exact nh ⟨t, ht, g⟩]
  have r : rent e (fieldMag p x) ≺₀[coarse] 1 * rent e (fun _ => 1) :=
    (lp_transfer _ _ (zone_ae e) hx.mag_meas (.of_forall (memLp_const _))
      (fun t ht => by simpa using nt t ht)).2
  apply h; aprice [r, rent_const (e := e)]

lemma Book.alive (hx : Book e p x) (hy : Book e q y)
    (h : ¬ rent e (line x * fieldMag q y) ≺[coarse] 1) :
    Hits e p x ∧ Pays e q y := by
  refine ⟨?_, ?_⟩
  · by_contra nh
    have r : rent e (line x * fieldMag q y) ≺₀[coarse] 1 * rent e (fieldMag q y) := by
      refine (lp_transfer _ _ (zone_ae e) ((hx.wedge_mem hy).mono fun h => h.aestronglyMeasurable) hy.mem ?_).2
      intro t ht
      have n : fieldMag p x t ≺[coarse] 1 := by by_contra g; exact nh ⟨t, ht, g⟩
      simp only [Pi.mul_apply]
      aprice [n, hx.thru_line t, hx.stock]
    aprice [r, hy.rough, h]
  · unfold Pays
    aprice [hx.wedge hy, h]
end

/-! ## Event indexing -/

variable [Request] [Design]

section
variable [Scene] [Mosaic]

open Classical in
@[expose] def roster [UIdx] (k : ℝ) : Finset Event :=
  (tiles k ×ˢ Finset.univ).image fun a => ⟨k, a.1, a.2⟩

lemma roster_iff [UIdx] (k) (e : Event) :
    e ∈ roster k ↔ e.k = k ∧ e.tile ∈ tiles e.k := by
  classical
  cases e
  simp [roster]
  grind

lemma sum_roster [UIdx] {E : Type*} [AddCommMonoid E] (k : ℝ) (f : Event → E) :
    ∑ e ∈ roster k, f e =
      ∑ t ∈ tiles k, (f ⟨k, t, false⟩ + f ⟨k, t, true⟩) := by
  classical
  unfold roster
  rw [Finset.sum_image, Finset.sum_product]
  · simp [add_comm]
  · exact fun a _ c _ h => Prod.ext (congrArg Event.tile h) (congrArg Event.flip h)

structure Venue (e : Hy Event) : Prop where
  band : Ev (e.k ∈ allBands)
  tile : Ev (e.tile ∈ tiles e.k)

variable {e : Hy Event}

lemma venue_roster {k : Hy ℝ} (h : Ev (k ∈ allBands)) (g : Ev (e ∈ roster k)) : Venue e := by
  refine ⟨?_, g.mono fun v => ((roster_iff ..).mp v).2⟩
  filter_upwards [h, g] with _ h g
  rwa [((roster_iff ..).mp g).1]

lemma Venue.opposite (h : Venue e) : Venue (opp e) := ⟨h.band, h.tile⟩

variable [Pace]

omit [Pace] in
lemma venue_play [Span] {i : HPane} (h : Playing i e) : Venue e := ⟨h.band, h.tile⟩

lemma venue_site [SiteAPI] [CutAPI] (h : Venue e) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C e) := by
  obtain ⟨C, a, g⟩ := SiteAPI.sites
  refine ⟨C, a, ?_⟩
  filter_upwards [g, h.band, h.tile] with _ j m t
  exact j.2.1 _ (allBands_size m).1 t

lemma roster_card [Sparse] [MosaicOK] [CutAPI] {k : Hy ℝ} (hk : Ev (k ∈ allBands)) :
    ↑(roster k).card ≲[faint] 1 := by
  classical
  have h : Ev (((roster k).card : ℝ) ≤ Yperiod * d⁻¹ * 2) := by
    filter_upwards [hk, MosaicOK.count] with _ g c
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (c _ (allBands_size g).1) (by norm_num))
    exact_mod_cast show (roster k).card ≤ (tiles k).card * 2 from by
      unfold roster
      refine Finset.card_image_le.trans ?_
      simp
  price [h, period_cost, Front.Epoch.M_faint]
end

/-! ## Quarter and weighted integrals -/

section
variable [Moment]

section
variable [RawKit] [Horizon]

/-- One order of the localized quartic term, first two slots connections. -/
@[expose] def quarter (e : Event) (x y z w : RawField) : ℂ :=
  hintegral cylVol fun t => e.weight t •
    quartAt t (realizePhase x t) (realizePhase y t) (realizePhase z t) (realizePhase w t)

lemma linear_quarter (e : Event) : Laws₄ (quarter e) := by
  unfold quarter
  simp only [← Complex.coe_smul]
  constructor <;> intros <;>
    refine Laws.comp (hintegral _).isLinear (Laws.pi (fun _ => Laws.smul ?_))
  · exact linear_quartAt.one.comp linear_realizePhase
  · exact linear_quartAt.two.comp linear_realizePhase
  · exact linear_quartAt.three.comp linear_realizePhase
  · exact linear_quartAt.four.comp linear_realizePhase

variable [StagePt]

lemma linear_tri (e : Event) (d : Bool) : Laws₃ (e.tri d) := by
  unfold Event.tri
  simp only [← Complex.coe_smul]
  constructor <;> intros <;>
    refine Laws.comp (hintegral _).isLinear (Laws.pi (fun _ => Laws.smul ?_))
  · exact linear_triAt.one.comp linear_realizePhase
  · exact linear_triAt.two.comp linear_realizePhase
  · exact linear_triAt.three.comp linear_realizePhase

lemma linear_cube (e : Event) (d : Bool) : Laws₃ (e.cube d) := by
  unfold Event.cube
  have h := (linear_tri e d).shuffle
  exact ⟨h.one.div, h.two.div, h.three.div⟩

lemma cube_rotate (e : Event) (d) (x y z) :
    e.cube d x y z = e.cube d y z x := by
  unfold Event.cube triShuffle; ring

lemma cube_swap [RawBasic] (e : Event) (d) (x y z) :
    e.cube d x y z = e.cube d x z y := by
  have h u v w : e.tri d u v w = e.tri d u w v := by
    unfold Event.tri
    congr 1
    funext t
    congr 1
    unfold triAt
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [RawBasic.tri_comm, mul_right_comm]
  unfold Event.cube triShuffle
  rw [h x, h y, h z, add_right_comm]
end
end

attribute [irreducible] quarter

/-! ## Partition and gathering -/

section
variable [Scene] [Mosaic]

/-- The partition property, at one period. -/
@[expose] def Partition [UIdx] [Horizon] : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∀ t : ESU, ∑ e ∈ roster k, e.weight t = 1

lemma partition [Pace] [MosaicOK] [Span] [GoodSpan] : Ev Partition := by
  filter_upwards [MosaicOK.partition] with _ h k hk t
  rw [sum_roster]
  exact h k hk t

variable [UIdx] [Horizon] {k : ℝ}

private lemma Partition.integrals (h : Partition) (hk : 1 ≤ k) (f : ESU → ℂ) :
    ∑ e ∈ roster k, hintegral cylVol (fun t => e.weight t • f t) =
    hintegral cylVol f := by
  rw [← map_sum]
  congr 1
  funext t
  rw [Finset.sum_apply, ← Finset.sum_smul, h _ hk, one_smul]

variable [RawKit]

lemma Partition.quarters (h : Partition) (hk : 1 ≤ k) (x y z w) :
    ∑ e ∈ roster k, quarter e x y z w = rawQuart x y z w := by
  unfold quarter rawQuart
  exact h.integrals hk _

variable [StagePt]

lemma Partition.cubes (h : Partition) (hk : 1 ≤ k) (x y z) :
    ∑ e ∈ roster k, e.cube false x y z = 3 * cubic x y z := by
  unfold Event.cube cubic triThird triShuffle Event.tri rawTri
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, trimming, Bool.false_eq_true, ↓reduceIte, mul_one,
    h.integrals hk]
  ring

end

/-! ## Cauchy bounds -/

section
variable [Moment] [Horizon]

private def gauze (e : Event) (d : Bool) (t : ESU) : ℝ :=
  e.weight t * trimming d e.k t

private lemma gauze_false (e : Event) : gauze e false = e.weight := by
  funext t; simp [gauze, trimming]

variable {C : ℝ} {e : Event}

private lemma gauze_le (he : Site C e) (d : Bool) (t : ESU) :
    ‖gauze e d t‖ ≤ 1 := by
  unfold gauze
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) _)
  · unfold trimming
    split
    · rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · simp
  rw [Real.norm_of_nonneg (he.range t).1]
  exact (he.range t).2

private lemma gauze_int (he : Site C e) (d : Bool)
    {f : ESU → ℂ} (hf : Integrable f cylVol) :
    Integrable (fun t => gauze e d t • f t) cylVol := by
  refine hf.bdd_smul (φ := gauze e d) 1 (Continuous.aestronglyMeasurable ?_)
    (.of_forall (gauze_le he d))
  refine he.smooth.continuous.mul (g := trimming d e.k) ?_
  unfold trimming
  split
  · exact Real.smoothTransition.continuous.comp
      (((continuous_const.mul (ESU.cm_z.continuous (k := 0)).abs).div_const _).sub continuous_const)
  · exact continuous_const

private lemma gauze_eq (he : Site C e) (d : Bool)
    {f : ESU → ℂ} (hf : Integrable f cylVol) :
    hintegral cylVol (fun t => gauze e d t • f t) =
      ∫ t, gauze e d t • f t ∂zoneVol e := by
  rw [hintegral_eq _ (gauze_int he d hf)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro t ht
  have hz : e.weight t = 0 := by
    by_contra hn
    apply ht
    show cdist t e.center ≤ _
    linarith only [he.support hn, he.pos]
  simp [gauze, hz]

end

private lemma cube_triangle [Moment] [Horizon] [RawKit] [StagePt] (e : Event) (d x y z) :
    ‖e.cube d x y z‖ ≤ (‖e.tri d x y z‖ + ‖e.tri d y z x‖ + ‖e.tri d z x y‖) / 2 := by
  unfold Event.cube triShuffle
  rw [norm_div, Complex.norm_ofNat]
  gcongr
  exact norm_add₃_le

variable [Scene]

private lemma gauze_pay [Mosaic] [Pace] [Span] [CutAPI] [SiteAPI] [LocalGeoAPI]
    {e : Hy Event} (he : Venue e) (d : Hy Bool) {F : Hy (ESU → ℂ)}
    (hi : Ev (Integrable F cylVol)) (A : Hy ℝ)
    {f g : Hy (ESU → ℝ)} (hf : Ev (MemLp f 2 (zoneVol e))) (hg : Ev (MemLp g 2 (zoneVol e)))
    (h : ∀ t : Hy ESU, ‖F t‖ ≲ A * f t * g t) :
    ‖hintegral cylVol (fun t => gauze e d t • F t)‖ ≲ A * rent e f * rent e g := by
  obtain ⟨_, _, v⟩ := venue_site he
  have q : Ev (‖hintegral cylVol (fun t => gauze e d t • F t)‖ =
      ‖∫ t, gauze e d t • F t ∂zoneVol e‖) := by
    filter_upwards [hi, v] with _ i s
    rw [gauze_eq s d i]
  refine Bound.trans (y := ‖∫ t, gauze e d t • F t ∂zoneVol e‖) (by aprice [q]) ?_
  refine int_pay _ _ (zone_ae e) hf hg ?_
  intro t _
  simp only [norm_smul]
  aprice [h t, v.mono (fun s => gauze_le s d t)]

variable [RawKit] [Stage]

section

omit [Request] [Design] [Scene] [RawKit] [Stage] in
private lemma pay_sum {I : Type} {f : Hy (I → ℂ)} {s : Finset I} {A : Hy ℝ}
    (h : ∀ i ∈ s, ‖f i‖ ≲ A) : ‖∑ i ∈ s, f i‖ ≲ A := by
  have d : (∑ i ∈ s, ‖f i‖) ≲ A := Bound.sum h
  aprice [d, Ev.of_forall (norm_sum_le s f)]

omit [Stage] in
private lemma paying_conn (x : Hy RawField) (t : Hy ESU) (a : Ix.a) :
    Ev (‖realizePhase x t (.inl a)‖ ≤ line x t) := by
  apply Ev.of_forall
  intro
  rw [← conn_eq]
  exact norm_le_pi_norm _ _

omit [Stage] in
private lemma paying_comp (x : Hy RawField) (t : Hy ESU) (a : Ix.Phase) :
    Ev (‖realizePhase x t a‖ ≤ ‖realizePhase x t‖) := .of_forall (norm_le_pi_norm _ _)

variable [RawCost]

private lemma tri_density (x y z : Hy RawField) (t : Hy ESU) :
    ‖triAt t (realizePhase x t) (realizePhase y t) (realizePhase z t)‖ ≲
      line x t * ‖realizePhase y t‖ * ‖realizePhase z t‖ := by
  unfold triAt
  refine pay_sum fun a _ => pay_sum fun i _ => pay_sum fun j _ => ?_
  simp only [norm_mul]
  aprice [(RawCost.tri a i j).bound t, paying_conn x t a, paying_comp y t i, paying_comp z t j]

private lemma quart_density (x y z w : Hy RawField) (t : Hy ESU) :
    ‖quartAt t (realizePhase x t) (realizePhase y t) (realizePhase z t)
        (realizePhase w t)‖ ≲
      line x t * line y t * ‖realizePhase z t‖ * ‖realizePhase w t‖ := by
  unfold quartAt
  refine pay_sum fun a _ => pay_sum fun b _ => pay_sum fun i _ => pay_sum fun j _ => ?_
  simp only [norm_mul]
  aprice [(RawCost.quart a b i j).bound t, paying_conn x t a, paying_conn y t b,
    paying_comp z t i, paying_comp w t j]

end

variable [Pace] [Span] [Mosaic]
variable {e : Hy Event} {x y z w : Hy RawField} {p q r s : Hy ℝ}

section
variable [RawCost] [LocalGeoAPI] [RawFormAPI] [SiteAPI] [CutAPI]

lemma quarter_pay (he : Venue e) (hx : Book e p x) (hy : Book e q y)
    (hz : Book e r z) (hw : Book e s w) :
    (‖quarter e x y z w‖ ≲
      rent e (line x * fieldMag r z) * rent e (line y * fieldMag s w)) ∧
    (‖quarter e x y z w‖ ≲
      rent e (line x * fieldMag s w) * rent e (line y * fieldMag r z)) := by
  have h := RawFormAPI.quart_integrable hx.conorm hy.conorm hz.conorm hw.conorm
  unfold quarter
  simp only [← gauze_false]
  constructor
  · simpa only [one_mul] using gauze_pay he false h 1 (hx.wedge_mem hz) (hy.wedge_mem hw)
      fun t => by simp only [Pi.mul_apply]; aprice [quart_density x y z w t,
        hz.thru_phase t, hw.thru_phase t]
  · simpa only [one_mul] using gauze_pay he false h 1 (hx.wedge_mem hw) (hy.wedge_mem hz)
      fun t => by simp only [Pi.mul_apply]; aprice [quart_density x y z w t,
        hz.thru_phase t, hw.thru_phase t]

lemma quarter_life [Sparse] (he : Venue e) (hx : Book e p x) (hy : Book e q y)
    (hz : Book e r z) (hw : Book e s w)
    (h : ¬ ‖quarter e x y z w‖ ≺[coarse] 1) :
    Hits e p x ∧ Hits e q y ∧ Hits e r z ∧ Hits e s w ∧ Pays e r z := by
  have g := (quarter_pay he hx hy hz hw).1
  obtain ⟨a, b⟩ := hx.alive hz (by aprice [g, h, hy.wedge_rough hw])
  obtain ⟨c, d⟩ := hy.alive hw (by aprice [g, h, hx.wedge_rough hz])
  exact ⟨a, c, hz.hit b, hw.hit d, b⟩

private lemma tri_life [Sparse] (he : Venue e) {d : Hy Bool}
    (hx : Book e p x) (hy : Book e q y) (hz : Book e r z)
    (h : ¬ ‖e.tri d x y z‖ ≺[coarse] 1) :
    Hits e p x ∧ Hits e q y ∧ Hits e r z ∧ Pays e q y := by
  have g : ‖e.tri d x y z‖ ≲ 1 * rent e (line x * fieldMag q y) * rent e (fieldMag r z) :=
    gauze_pay he d (RawFormAPI.tri_integrable hx.conorm hy.conorm hz.conorm) 1
      (hx.wedge_mem hy) hz.mem fun t => by
        simp only [Pi.mul_apply]
        aprice [tri_density x y z t, hy.thru_phase t, hz.thru_phase t]
  obtain ⟨a, b⟩ := hx.alive hy (by aprice [g, h, hz.rough])
  exact ⟨a, hy.hit b, hz.hit (by unfold Pays; aprice [g, h, hx.wedge_rough hy]), b⟩

lemma cube_life [Sparse] (he : Venue e) {d : Hy Bool}
    (hx : Book e p x) (hy : Book e q y) (hz : Book e r z)
    (h : ¬ ‖e.cube d x y z‖ ≺[coarse] 1) :
    Hits e p x ∧ Hits e q y ∧ Hits e r z ∧ (Pays e p x ∨ Pays e q y ∨ Pays e r z) := by
  have i := tri_life (d := d) he hx hy hz
  have j := tri_life (d := d) he hy hz hx
  have k := tri_life (d := d) he hz hx hy
  contrapose! h
  have g : (‖e.tri d x y z‖ ≺[coarse] 1) ∧ (‖e.tri d y z x‖ ≺[coarse] 1) ∧
      (‖e.tri d z x y‖ ≺[coarse] 1) := by
    refine ⟨?_, ?_, ?_⟩
    · by_contra n; obtain ⟨a, b, c, t⟩ := i n; exact (h a b c).2.1 t
    · by_contra n; obtain ⟨a, b, c, t⟩ := j n; exact (h c a b).2.2 t
    · by_contra n; obtain ⟨a, b, c, t⟩ := k n; exact (h b c a).1 t
  aprice [g, Ev.of_forall (cube_triangle e d x y z)]

lemma cube_pay (he : Venue e) (d : Hy Bool)
    (hx : Book e p x) (hy : Book e q y) (hz : Book e r z)
    (hm : Ev (MemLp (fieldMag q y * fieldMag r z) 2 (zoneVol e))) :
    ‖e.cube d x y z‖ ≲ (min p (min q r))⁻¹ *
      rent e (fieldMag p x) * rent e (fieldMag q y * fieldMag r z) := by
  let A : Hy ℝ := (min p (min q r))⁻¹
  have g : (‖e.tri d x y z‖ + ‖e.tri d y z x‖ + ‖e.tri d z x y‖) ≲
      A * rent e (fieldMag p x) * rent e (fieldMag q y * fieldMag r z) := by
    refine Bound.add (Bound.add ?_ ?_) ?_
    all_goals
      refine gauze_pay he d (RawFormAPI.tri_integrable ?_ ?_ ?_) A hx.mem hm ?_
    all_goals first | exact hx.conorm | exact hy.conorm | exact hz.conorm | skip
    all_goals intro t; simp only [A, Pi.mul_apply]
    · aprice [tri_density x y z t, hx.freq, hy.freq, hz.freq,
        hx.thru_line t, hy.thru_phase t, hz.thru_phase t]
    · aprice [tri_density y z x t, hx.freq, hy.freq, hz.freq,
        hy.thru_line t, hz.thru_phase t, hx.thru_phase t]
    · aprice [tri_density z x y t, hx.freq, hy.freq, hz.freq,
        hz.thru_line t, hx.thru_phase t, hy.thru_phase t]
  unfold A at g
  aprice [g, Ev.of_forall (cube_triangle e d x y z)]

end

/-! ## Reflection -/

section
omit [Pace] [Span] [Mosaic] [Stage]
variable [ExtractionCost] [RoughAPI] [MirrorOK] [RawBasic] [BaseAPI]
open scoped Matrix

private lemma mirror_phase (hx : Conorm x) :
    Ev (∀ᵐ t ∂cylVol, realizePhase (reflectState .wall x) t =
      viaPhaseMat .wall t.2 *ᵥ realizePhase x (ESU.mirror t)) := by
  obtain ⟨_, _, g⟩ := glass
  filter_upwards [hx.l2, g] with _ h g
  unfold realizePhase
  rw [g.reflect x h]
  exact ae_mono cylVol_le (MirrorOK.phase.rep .wall (CRep.to_fn (g.phase.ap h))).toFn_ae

end

section
variable [SiteAPI] [CutAPI]

omit [Stage] [RawKit] in
private lemma gauze_reflect (he : Venue e) (d : Hy Bool)
    {f g : Hy (ESU → ℂ)} (h : Ev (Integrable f cylVol))
    (j : Ev (g =ᵐ[cylVol] f ∘ ESU.mirror)) :
    Ev (hintegral cylVol (fun t => gauze (opp e) d t • g t) =
        hintegral cylVol (fun t => gauze e d t • f t)) := by
  obtain ⟨_, _, s⟩ := venue_site he
  filter_upwards [s, h, j] with _ s h j
  have m : MeasurePreserving ESU.mirror cylVol cylVol := cylVol_reflection .wall
  let F (t) := gauze e d t • f t
  have hf : Integrable F cylVol := gauze_int s d h
  have hg : (fun t => gauze (opp e) d t • g t) =ᵐ[cylVol] F ∘ ESU.mirror := by
    filter_upwards [j] with t ht
    rw [ht]
    simp only [Function.comp, F, gauze, trimming, ESU.z_mirror, abs_neg]
    unfold Event.weight
    rw [opp_turn]
    unfold Event.turn; split <;> rfl
  rw [hintegral_eq _ (((m.integrable_comp hf.1).mpr hf).congr hg.symm),
    hintegral_eq _ hf, integral_congr_ae hg]
  calc
    _ = ∫ t, F t ∂Measure.map ESU.mirror cylVol := by
      rw [integral_map m.measurable.aemeasurable (by rw [m.map_eq];exact hf.1)]; rfl
    _ = _ := by rw [m.map_eq]

variable [RawFormAPI] [ExtractionCost] [RoughAPI] [MirrorOK] [RawBasic] [BaseAPI]

lemma quarter_mirror (he : Venue e) (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) (hw : Conorm w) :
    Ev (let m := reflectState .wall
        quarter (opp e) (m x) (m y) (m z) (m w) = quarter e x y z w) := by
  simp only [quarter, ← gauze_false]
  apply gauze_reflect he _ (RawFormAPI.quart_integrable hx hy hz hw)
  filter_upwards [mirror_phase hx, mirror_phase hy, mirror_phase hz, mirror_phase hw] with _ i j k l
  filter_upwards [i, j, k, l] with t a b c d
  rw [a, b, c, d]
  exact RawBasic.quart_reflect .wall _ _ _ _ _

variable [StageOK]

lemma tri_mirror (he : Venue e) (d : Hy Bool) (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) :
    Ev (let m := reflectState .wall
        (opp e).tri d (m x) (m y) (m z) = e.tri d x y z) := by
  apply gauze_reflect he d (RawFormAPI.tri_integrable hx hy hz)
  filter_upwards [mirror_phase hx, mirror_phase hy, mirror_phase hz, StageOK.background] with _ i j k hg
  have w0 : ∀ᵐ t ∂volESU, ESU.z t ≠ 0 := by simpa [ae_iff] using SlabLaw.vol_wall
  have w : ∀ᵐ t ∂cylVol, ESU.z t ≠ 0 := ae_mono cylVol_le w0
  filter_upwards [i, j, k, w] with t a b c ht
  rw [a, b, c]
  exact RawBasic.tri_reflect hg.inversion .wall ht _ _ _

lemma cube_mirror (he : Venue e) (d : Hy Bool) (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) :
    Ev (let m := reflectState .wall
        (opp e).cube d (m x) (m y) (m z) = e.cube d x y z) := by
  filter_upwards [tri_mirror he d hx hy hz, tri_mirror he d hy hz hx, tri_mirror he d hz hx hy]
    with _ a b c
  dsimp only at a b c ⊢
  rw [Event.cube, Event.cube]
  unfold triShuffle
  rw [a, b, c]
end

end

section
open Ultra Micro RM Years Action

variable [Request] [Design] [Moment] [RawKit] [Horizon] {e : Event}

omit [RawKit] [Request] [Design] [Moment] in
lemma inert_weight (h : e.tile.factor tT = 0) (t : ESU) : e.weight t = 0 := by
  simp [Event.weight, Tile.weight, h]

lemma inert_quarter (h : e.tile.factor tT = 0) (x y z w) :
    quarter e x y z w = 0 := by
  simp only [quarter, inert_weight h, zero_smul]
  exact map_zero _

lemma inert_cube [StagePt] (h : e.tile.factor tT = 0) (d x y z) :
    e.cube d x y z = 0 := by
  have g a b c : e.tri d a b c = 0 := by
    simp only [Event.tri, inert_weight h, zero_mul, zero_smul]
    exact map_zero _
  simp [Event.cube, triShuffle, g]

end

/-!
## Costs of sums by testing

We want multilinear estimates on some "whole" inputs x.
We have estimates on "pieces" u. Suppose we can afford this
decomposition of x when tested against **linear** functionals, paying
`a` for x and `b` for u in all estimates. We record this through
`Reduces`. Then we can also use this in our multilinear estimates
with whole inputs in any number of slots.

This reduces the bookkeeping for iterations at several levels:
for instance, a whole input with tie corrections can be decomposed
through hyperfinite sums and the pieces in turn through splitting
into dispersed, soft, and tail pieces.
-/

section

open Ultra Micro RM Years Action

section
variable {E : Type} [SeminormedAddCommGroup E]
  {b : Budget} {x y : Hy E} {A : Hy ℝ}

lemma pay_eq (h : Ev (x = y)) (hy : ‖y‖ ≲[b] A) :
    ‖x‖ ≲[b] A := by aprice [hy, h.mono (congrArg norm)]

lemma pay_add (hx : ‖x‖ ≲[b] A) (hy : ‖y‖ ≲[b] A) :
    ‖x+y‖ ≲[b] A := by aprice [hx, hy, Ev.of_forall (norm_add_le x y)]

lemma pay_total {I : Type} {s : Hy (Finset I)} {f : Hy (I → E)}
    (hs : ↑s.card ≲[b] 1)
    (h : ∀ i : Hy I, Ev (i ∈ s) → ‖f i‖ ≲[b] A) :
    ‖∑ i ∈ s, f i‖ ≲[b] A := by
  cases isEmpty_or_nonempty I
  · simp only [Finset.eq_empty_of_isEmpty, Finset.sum_empty, norm_zero]
    aprice []
  obtain ⟨C, c, _, g⟩ := b.uniform (fun i => i ∈ s) (fun i => ‖f i‖) (fun _ => A) h
  have t : Ev (‖∑ i ∈ s, f i‖ ≤ s.card * (C * |A|)) := by
    filter_upwards [g] with _ g
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact norm_sum_le_of_le _ (fun i hi => by simpa using g i hi)
  aprice [hs, c, t]
end

variable [Request] [Design] [Scene]

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]

@[expose] def Reduces (S : Hy E → Hy ℝ → Prop) (x : Hy E) (a : Hy ℝ) : Prop :=
  ∀ K : Hy ℝ, ∀ L : Hy (E → ℂ), Ev (Laws L) →
    (∀ (y : Hy E) (b : Hy ℝ), S y b → ‖L y‖ ≲[faint] K * b) →
    ‖L x‖ ≲[faint] K * a

namespace Reduces
variable {S T U V : Hy E → Hy ℝ → Prop} {x y z w : Hy E} {a b c d K : Hy ℝ}

lemma self (h : S x a) : Reduces S x a :=
  fun _ _ _ g => g _ _ h

lemma weaken (h : Reduces S x a) (hb : a ≲[faint] b) : Reduces S x b :=
  fun _ _ l g => (h _ _ l g).trans (.mul .rfl hb)

lemma mono (h : Reduces S x a) (m : ∀ (y : Hy E) (b : Hy ℝ), S y b → T y b) : Reduces T x a :=
  fun _ _ l g => h _ _ l fun _ _ q => g _ _ (m _ _ q)

lemma cong (h : Reduces S x a) (e : Ev (x = y)) : Reduces S y a :=
  fun _ _ l g => pay_eq (e.mono fun e => congrArg _ e.symm) (h _ _ l g)

lemma smul (h : Reduces S x a) (v : Hy ℂ) (m : ‖v‖ * a ≲[faint] b) :
    Reduces S (v • x) b := by
  intro K L l g
  refine pay_eq (l.mono fun l => l.map_smul ..) ?_
  simp only [norm_smul]
  aprice [m, h K L l g]

lemma real [Module ℝ E] [IsScalarTower ℝ ℂ E] (h : Reduces S x a) (v : Hy ℝ) :
    Reduces S (v • x) (v*a) := by
  refine cong (h.smul ↑v ?_) (.of_forall (IsScalarTower.algebraMap_smul ℂ v x))
  simp only [Complex.norm_real, Real.norm_eq_abs]
  aprice []

lemma add (gx : Reduces S x a) (gy : Reduces S y a) :
    Reduces S (x+y) a :=
  fun K L l g => pay_eq (l.mono fun l => l.map_add ..) (pay_add (gx K L l g) (gy K L l g))

lemma blend (gx : Reduces S x a) (gy : Reduces S y b) :
    Reduces S (x+y) (|a|+|b|) :=
  add (gx.weaken (by aprice [])) (gy.weaken (by aprice []))

lemma total {I : Type} {s : Hy (Finset I)} {f : Hy (I → E)}
    (hs : ↑s.card ≲[faint] 1)
    (h : ∀ i : Hy I, Ev (i ∈ s) → Reduces S (f i) a) :
    Reduces S (∑ i ∈ s, f i) a :=
  fun _ _ l g => pay_eq (l.mono fun l => Laws.map_sum l ..)
    (pay_total hs (fun i hi => h i hi _ _ l g))

variable {F : Type} [AddCommGroup F] [Module ℂ F]

lemma map {P : Hy F → Hy ℝ → Prop} (gx : Reduces S x a) (M : Hy (E → F)) (l : Ev (Laws M))
    (m : ∀ (y : Hy E) (b : Hy ℝ), S y b → P (M y) b) : Reduces P (M x) a :=
  fun _ L l' g => gx _ (fun u => L (M u)) ((l'.and l).mono fun t => Laws.comp t.1 t.2)
    fun _ _ h => g _ _ (m _ _ h)

lemma two (gx : Reduces S x a) (gy : Reduces T y b)
    {L : Hy (E → E → ℂ)} (l : Ev (Laws₂ L))
    (h : ∀ (u v : Hy E) (i j : Hy ℝ), S u i → T v j → ‖L u v‖ ≲[faint] K * i * j) :
    ‖L x y‖ ≲[faint] K * a * b := by
  have t (u : Hy E) (i : Hy ℝ) (hu : S u i) :
      ‖L u y‖ ≲[faint] K * i * b :=
    gy _ _ (l.mono fun h => h.two) fun _ _ q => h _ _ _ _ hu q
  refine (gx (K*b) (L · y) (l.mono fun h => h.one) ?_).trans ?_
  · intro u i hu; aprice [t u i hu]
  · aprice []

lemma three (gx : Reduces S x a) (gy : Reduces T y b) (gz : Reduces U z c)
    {L : Hy (E → E → E → ℂ)} (l : Ev (Laws₃ L))
    (h : ∀ (u v w : Hy E) (i j k : Hy ℝ), S u i → T v j → U w k →
      ‖L u v w‖ ≲[faint] K * i * j * k) :
    ‖L x y z‖ ≲[faint] K * a * b * c := by
  refine (gx (K*b*c) (L · y z) (l.mono fun h => h.one) ?_).trans ?_
  · intro u i hu
    have d : ‖L u y z‖ ≲[faint] K * i * b * c :=
      gy.two gz (l.mono fun h => h.slot) fun _ _ _ _ => h _ _ _ _ _ _ hu
    aprice [d]
  · aprice []

lemma four (gx : Reduces S x a) (gy : Reduces T y b) (gz : Reduces U z c) (gw : Reduces V w d)
    {L : Hy (E → E → E → E → ℂ)} (l : Ev (Laws₄ L))
    (h : ∀ (u v t r : Hy E) (i j k m : Hy ℝ), S u i → T v j → U t k → V r m →
      ‖L u v t r‖ ≲[faint] K * i * j * k * m) :
    ‖L x y z w‖ ≲[faint] K * a * b * c * d := by
  refine (gx (K*b*c*d) (L · y z w) (l.mono fun h => h.one) ?_).trans ?_
  · intro u i hu
    have t : ‖L u y z w‖ ≲[faint] K * i * b * c * d :=
      gy.three gz gw (l.mono fun h => h.slot)
        fun _ _ _ _ _ _ => h _ _ _ _ _ _ _ _ hu
    aprice [t]
  · aprice []

lemma map₂ {P : Hy F → Hy ℝ → Prop} (gx : Reduces S x a) (gy : Reduces T y b)
    (M : Hy (E → E → F)) (l : Ev (Laws₂ M))
    (h : ∀ (u v : Hy E) (i j : Hy ℝ), S u i → T v j → P (M u v) (i*j)) :
    Reduces P (M x y) (a*b) := by
  intro K L m g
  simp only [← mul_assoc]
  refine gx.two gy (L := fun u v => L (M u v)) ?_ ?_
  · filter_upwards [m, l] with _ f r
    exact ⟨f.comp r.one, f.comp r.two⟩
  · intro _ _ _ _ i j; simpa only [mul_assoc] using g _ _ (h _ _ _ _ i j)
end Reduces
end

scoped notation "dust" => N ^ (-nullGain)

/-! ## Authors

A fee will incorporate the tail bound with a floor at `dust`.
Thus we can use products of fees on multiple slots.
The available dispersion gains on pieces in the critical estimates
are stronger than the product of up to eight of these floors.
-/

variable [Pace] [Span] [Kit] [Front.RakeData]

structure Colored (i : HPane) (x : Hy RunField) (a : Hy ℝ) : Prop extends Tested i x where
  low : dust ≲[faint] a
  color : Lively i x ∨ 1 ≲[faint] a

/-- The additional bandwidth requirement on regular inputs. -/
@[expose] def Cultured (i : HPane) (x : Hy RunField) : Prop :=
  ∃ p : Hy ℝ, Ev (0 < p) ∧ (p ≺[faint] ceiling(i)) ∧ Leak.Bw (N ^ 20) p x

structure Author (i : HPane) (x : Hy RunField) (a : Hy ℝ) : Prop extends Tested i x where
  mirror : Reflected x
  low : dust ≲[faint] a
  full : ¬ Cultured i x → 1 ≲[faint] a
  open_fee : Reduces (Colored i) x a

variable [Sparse]
variable {i : HPane} {x : Hy RunField}

lemma colored_one (h : Tested i x) : Colored i x 1 :=
  ⟨h, by price [], .inr .rfl⟩

lemma author_one (h : Tested i x) (m : Reflected x) : Author i x 1 :=
  ⟨h, m, (colored_one h).low, fun _ => .rfl, .self (colored_one h)⟩

lemma author_star {β : Hy ℝ} (h : Stellar i x β) : Author i x (dust + β) := by
  have low : dust ≲[faint] dust + β := by price [h.beta_nonneg]
  refine ⟨h.toTested, h.mirror, low, fun k => (k h.width).elim, ?_⟩
  obtain ⟨s, d, t, hs, hd, ht, p, q, r, m⟩ := h.split
  have l : Colored i s (dust + β) := ⟨hs, low, .inl ⟨hs, .inl p⟩⟩
  have k : Colored i d (dust + β) := ⟨hd, low, .inl ⟨hd, .inr ⟨q, r⟩⟩⟩
  refine Reduces.cong ?_ (m.mono Eq.symm)
  refine .add (.add (.self l) (.self k)) (.weaken (.real (.self (colored_one ht)) β) ?_)
  price [h.beta_nonneg]

end

/-! ## Reassembling the correction -/

open Ultra Micro RM Years Action

variable [Request] [Design] [Scene] [Mosaic]

section
variable [UIdx]
/-- Sum over a single event with two high bands.
We include even the overflow band in the sum. -/
@[expose] def concert {E : Type*} [AddCommMonoid E] (f : Event → ℝ → ℝ → E) : E :=
  ∑ k ∈ allBands, ∑ e ∈ roster k, ∑ p ∈ allBands, ∑ q ∈ allBands, f e p q

attribute [irreducible] concert
end

section
variable [Tie] [Stage] [TieSym] [Kit]

/-- Exact block decomposition in event conventions. -/
@[expose] def Script [UIdx] [Horizon] : Prop :=
  ∀ x y : RunField, tie (injectPair x) (injectPair y) =
    concert fun e p q => e.correction p q x y

lemma script [TieFormula] [Span] : Ev Script := by
  filter_upwards [TieFormula.tie_eq] with _ h x y
  rw [h, concert]
  have sub : dyads ⊆ allBands := fun _ => dyad_band
  rw [← Finset.sum_subset sub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_subset sub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      conv_rhs => rw [Finset.sum_comm]
      rw [← Finset.sum_subset sub]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [sum_roster]
        simp [Event.correction, Event.turnRaw, hk, hp, hq]
      · intro q _ hq
        simp [Event.correction, hq]
    · intro p _ hp
      simp [Event.correction, hp]
  · intro k _ hk
    rw [sum_roster]
    simp [Event.correction, hk]
end

lemma pay_concert [Sparse] [Pace] [CutAPI] [DyadAPI] [MosaicOK]
    {E : Type} [SeminormedAddCommGroup E] {f : Hy (Event → ℝ → ℝ → E)} {A : Hy ℝ}
    (h : ∀ (e : Hy Event) (p q : Hy ℝ), Venue e →
      Ev (p ∈ allBands) → Ev (q ∈ allBands) → ‖f e p q‖ ≲[faint] A) :
    ‖concert f‖ ≲[faint] A := by
  unfold concert
  exact pay_total allBands_card fun _ hk => pay_total (roster_card hk) fun _ he =>
    pay_total allBands_card fun _ hp => pay_total allBands_card fun _ hq =>
      h _ _ _ (venue_roster hk he) hp hq

/-! ## Parts, voices, and whole inputs -/

structure Part where
  freq : Hy ℝ
  tied : Bool
  rich : Prop

variable [Pace] [Kit] [Front.RakeData] [Span]

/-- Ordinary part, in a high or even overflow band; there will be
a 'breach' price at P instead of a price at the frequency. -/
@[expose] def breach (i : HPane) (r : Part) : Prop :=
  r.tied = false ∧ ceiling(i) ≲[faint] r.freq

variable [RawKit] [Stage] [TieSym]

/-- One voice. For cases on a proof of `Voice i r x a`, it's helpful
to write the type as `Voice i r @x @a` (so `cases` will see indices
that are variables, not lambdas). -/
inductive Voice (i : HPane) : Part → Hy RawField → Hy ℝ → Prop
  | single {x : Hy RunField} {a p : Hy ℝ}
      (hx : Author i x a) (hp : Ev (p ∈ allBands)) :
      Voice i ⟨p, false, Cultured i x⟩ (band p x) a
  | duet {x y : Hy RunField} {a b : Hy ℝ} {e : Hy Event} (p q : Hy ℝ)
      (hx : Author i x a) (hy : Author i y b) (he : Venue e) :
      Voice i ⟨e.k, true, True⟩ (e.token ceiling(i) p q x y) (a*b)

/-- Condition `P` on a part. -/
@[expose] def Pieces (i : HPane) (P : Part → Prop) (x : Hy RawField) (a : Hy ℝ) :=
  ∃ r, P r ∧ Voice i r x a

@[expose] def Whole (i : HPane) (P : Part → Prop) := Reduces (Pieces i P)

/-- Any part is allowed. -/
@[expose] def any (_ : Part) : Prop := True

/-- Every part must be tied. -/
@[expose] def must (r : Part) : Prop := r.tied = true ∧ r.rich

namespace Whole
variable {i : HPane} {P Q : Part → Prop} {x : Hy RawField} {a : Hy ℝ}

lemma relax (g : Whole i P x a) (f : ∀ r, P r → Q r) : Whole i Q x a :=
  Reduces.mono g fun _ _ ⟨r, h, v⟩ => ⟨r, f _ h, v⟩

lemma free (g : Whole i P x a) : Whole i any x a := g.relax fun _ _ => trivial

lemma rich (g : Whole i must x a) : Whole i Part.rich x a := g.relax fun _ h => h.2

end Whole

omit [Mosaic] [Front.RakeData] in
lemma recovery (i : HPane) (e : Hy Event) (p q : Hy ℝ) (x y : Hy RunField) :
    Ev (ceiling(i) • e.token ceiling(i) p q x y = e.correction p q x y) :=
  .of_forall (smul_inv_smul₀ (P_pos _).ne' _)

section
variable [CutAPI]

omit [Mosaic] [Pace] [Front.RakeData] [Span] [RawKit] [Stage] [TieSym] in
lemma all_bands [UIdx] (x : RunField) :
    ∑ p ∈ allBands, band p x = injectPair x := by
  unfold band
  rw [← MatOp.sum_ap, cutTop_sum, MatOp.one_ap]

variable {i : HPane} [DyadAPI]

lemma whole_author {x : Hy RunField} {a : Hy ℝ} (hx : Author i x a) :
    Whole i (fun r => Cultured i x → r.rich) (injectPair x) a := by
  refine Reduces.cong ?_ (.of_forall (all_bands x))
  refine Reduces.total allBands_card ?_
  intro p hp
  exact Reduces.self ⟨_, fun t => t, Voice.single hx hp⟩

variable [Sparse] [MosaicOK] [Tie] [TieFormula]

lemma whole_duet {x y : Hy RunField} {a b : Hy ℝ} (hx : Author i x a) (hy : Author i y b) :
    Whole i must (tie (injectPair x) (injectPair y)) (ceiling(i) * (a*b)) := by
  refine Reduces.cong ?_ (script.mono fun h => (h x y).symm)
  unfold concert
  refine Reduces.total allBands_card fun _ hk =>
    Reduces.total (roster_card hk) fun e he =>
      Reduces.total allBands_card fun p _ => Reduces.total allBands_card fun q _ => ?_
  refine Reduces.cong (Reduces.real (.self ⟨_, ?_, Voice.duet p q hx hy (venue_roster hk he)⟩)
    ceiling(i)) ?_
  · exact recovery _ _ _ _ _ _
  · exact ⟨rfl, trivial⟩
end

namespace Voice
variable {i : HPane} {r : Part} {x : Hy RawField} {a : Hy ℝ}

lemma low [Sparse] (h : Voice i r @x @a) : dust ^ 2 ≲[faint] a := by
  cases h with
  | single hx => price [hx.low]
  | duet _ _ hx hy => price [hx.low, hy.low]

lemma rich (h : Voice i r @x @a) (t : r.tied = true) : r.rich := by
  cases h <;> trivial

lemma full (h : Voice i r @x @a) (t : ¬ r.rich) : 1 ≲[faint] a := by
  cases h with
  | single hx => exact hx.full t
  | duet => exact False.elim (t trivial)

lemma band (h : Voice i r @x @a) : Ev (r.freq ∈ allBands) := by
  cases h with
  | single _ hp => exact hp
  | duet _ _ _ _ he => exact he.band

lemma reflect [CutAPI] [MirrorOK] [RunAPI] (h : Voice i r @x @a) :
    ∃ y : Hy RawField, Voice i r y a ∧ Ev (reflectState .wall x = y) := by
  cases h with
  | single hx hp =>
    refine ⟨_, .single hx hp, ?_⟩
    filter_upwards [band_reflect hx.motif.conorm (hp.mono fun h => (allBands_size h).1),
      hx.mirror] with _ h g
    rw [← h, g]
  | duet p q hx hy he =>
    rename_i e
    refine ⟨_, .duet (e := opp e) p q hx hy he.opposite, ?_⟩
    filter_upwards [token_reflect hx.motif.conorm hy.motif.conorm e ceiling(i) p q,
      hx.mirror, hy.mirror] with _ h g j
    rw [← h, g, j]

end Voice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root
