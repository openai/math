import OAI.Geometry.ExoticSphere.Western.AngularMotion

/-!
Disjoint crossing boxes isolate the two colors and control the number of strands after smoothing.
-/

/-!
## Positive slope affine grids

Local charts in through-angle coordinates, independent of easing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Checkerboard
open Skein.FramedCurve
open Set Filter Function
open scoped _root_.Topology ContDiff

variable {n : ℕ}

/-- A crossing site in phase-angle coordinates. -/
structure CrossingPoint where
  time : ℝ
  center : ℝ
  meanVelocity : ℝ
  halfVelocityGap : ℝ

namespace CrossingPoint
variable (p : CrossingPoint)

def angle (t y : ℝ) := spin (p.center + p.meanVelocity * (t-p.time) - p.halfVelocityGap * y)

def coordinates (x : ℝ × ℝ) : Circle × ℝ :=
  (p.angle (x.1+p.time) x.2, x.1+p.time)

lemma angle_mid : p.angle p.time 0 = spin p.center := by simp [angle]

lemma pair_angle (t y) :
    p.angle t y * p.angle t (-y) = p.angle t 0 * p.angle t 0 := by
  unfold angle; rw [← spin_add, ← spin_add]; congr 1; ring

lemma spin_continuous : Continuous spin := by
  unfold spin
  fun_prop

lemma angle_continuous : Continuous (Function.uncurry p.angle) :=
  spin_continuous.comp (by fun_prop : Continuous
    (fun z : ℝ × ℝ => p.center + p.meanVelocity * (z.1-p.time) - p.halfVelocityGap * z.2))

lemma continuous_coordinates : Continuous p.coordinates := by
  unfold coordinates angle
  apply Continuous.prodMk _ (by fun_prop)
  exact spin_continuous.comp (by fun_prop : Continuous (fun z : ℝ × ℝ =>
    p.center + p.meanVelocity * (z.1+p.time-p.time) - p.halfVelocityGap * z.2))

/-- Closed box fiber. -/
def box (r t : ℝ) : Set Circle :=
  {θ | |t-p.time| ≤ r ∧ ∃ y, |y| ≤ r ∧ p.angle t y = θ}

lemma box_mono {r r' : ℝ} (le : r ≤ r') (t) : p.box r t ⊆ p.box r' t := by
  rintro _ ⟨hx, y, hy, e⟩
  exact ⟨hx.trans le, y, hy.trans le, e⟩

lemma box_eq (r : ℝ) :
    {z : Circle × ℝ | z.1 ∈ p.box r z.2} =
      p.coordinates '' (Icc (-r) r ×ˢ Icc (-r) r) := by
  ext ⟨θ, t⟩
  constructor
  · rintro ⟨hx, y, hy, e⟩
    refine ⟨(t-p.time, y), ⟨abs_le.mp hx, abs_le.mp hy⟩, ?_⟩
    simp [coordinates, e]
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨by simpa using abs_le.mpr hx, y, abs_le.mpr hy, rfl⟩

lemma box_closed (r) :
    IsClosed {z : Circle × ℝ | z.1 ∈ p.box r z.2} := by
  rw [p.box_eq]
  exact ((isCompact_Icc.prod isCompact_Icc).image p.continuous_coordinates).isClosed

end CrossingPoint

variable {red : AngularMotion 2} {blue : AngularMotion n} {p : CrossingPoint}

/-- A transverse affine crossing. -/
structure TransverseCrossing (red : AngularMotion 2) (blue : AngularMotion n) (p : CrossingPoint) :
    Prop where
  interior : p.time ∈ Ioo (0 : ℝ) 1
  positive : 0 < p.halfVelocityGap
  redTrack : ∃ i, ∀ t, p.angle t (-(t-p.time)) = red.track i t
  blueTrack : ∃ j, ∀ t, p.angle t (t-p.time) = blue.track j t

lemma exists_transverseCrossing {i j} {τ} (t : τ ∈ Ioo (0 : ℝ) 1)
    (eq : red.track i τ = blue.track j τ) (speed : blue.velocity j < red.velocity i) :
    ∃ p, TransverseCrossing red blue p ∧ p.time = τ ∧ spin p.center = red.track i τ := by
  let p : CrossingPoint :=
    ⟨τ, red.atTime τ i, (red.velocity i+blue.velocity j)/2, (red.velocity i-blue.velocity j)/2⟩
  refine ⟨p, ⟨t, ?_, ⟨i, ?_⟩, ⟨j, ?_⟩⟩, rfl, rfl⟩
  · dsimp [p]; linarith
  · intro t
    simp only [p, CrossingPoint.angle, AngularMotion.track, AngularMotion.atTime]
    congr 1; ring
  · intro t
    calc
      _ = red.track i τ * spin (blue.velocity j * (t-τ)) := by
        simp only [p, CrossingPoint.angle, AngularMotion.track]
        rw [← spin_add]; congr 1; ring
      _ = _ := by rw [eq,← blue.unfold_at]; congr 1; ring

structure CrossingFamily {ι : Type} (red : AngularMotion 2) (blue : AngularMotion n)
    (site : ι → CrossingPoint) :
    Prop where
  transverseCrossing : ∀ i, TransverseCrossing red blue (site i)
  all : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ red.angles t ∩ blue.angles t,
    ∃ i, (site i).time = t ∧ spin (site i).center = θ
  distinct : ∀ i j, (site i).time = (site j).time →
    spin (site i).center = spin (site j).center → i = j

structure Isolates (red : AngularMotion 2) (blue : AngularMotion n) (p : CrossingPoint)
    (r : ℝ) (t : ℝ) : Prop where
  middle : t ∈ Ioo (0 : ℝ) 1
  inj : ∀ y, |y| ≤ r → ∀ z, |z| ≤ r → p.angle t y = p.angle t z → y = z
  redAxis : ∀ y, |y| ≤ r → (p.angle t y ∈ red.angles t ↔ y = -(t-p.time))
  blueAxis : ∀ y, |y| ≤ r → (p.angle t y ∈ blue.angles t ↔ y = t-p.time)

structure CrossingBoxes {ι : Type} (red : AngularMotion 2) (blue : AngularMotion n)
    (site : ι → CrossingPoint)
    (r : ℝ) : Prop extends CrossingFamily red blue site where
  pos : 0 < r
  isolates : ∀ i t, |t-(site i).time| ≤ r → Isolates red blue (site i) r t
  disj : ∀ t, Pairwise (Disjoint on (fun i => (site i).box r t))
  positiveAngleGap : ∀ i j, |(site i).time - (site j).time| ≤ r → (site i).time = (site j).time

lemma eventually_on_square {τ : ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (τ, (0 : ℝ)), P z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, |t-τ| ≤ r → ∀ y, |y| ≤ r → P (t,y) := by
  obtain ⟨ε, e, g⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e)] with r _ (l : r < ε)
  intro t t0 y y0
  apply g
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  exact ⟨t0.trans_lt l, y0.trans_lt l⟩

private lemma angle_inj (p : CrossingPoint) (g : 0 < p.halfVelocityGap) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t y, |y| ≤ r → ∀ z, |z| ≤ r →
      p.angle t y = p.angle t z → y = z := by
  have ct : Continuous (fun r => p.halfVelocityGap*r) := continuous_const.mul continuous_id
  have sm : ∀ᶠ r : ℝ in 𝓝[>] 0, p.halfVelocityGap*r < 1/2 :=
    (ct.continuousAt.eventually_lt continuousAt_const (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [sm] with r h
  intro t y hy z hz e
  have y' : |p.halfVelocityGap*y| < 1/2 := by
    rw [abs_mul, abs_of_pos g]
    exact (mul_le_mul_of_nonneg_left hy g.le).trans_lt h
  have z' : |p.halfVelocityGap*z| < 1/2 := by
    rw [abs_mul, abs_of_pos g]
    exact (mul_le_mul_of_nonneg_left hz g.le).trans_lt h
  rw [abs_lt] at y' z'
  unfold CrossingPoint.angle at e
  apply mul_left_cancel₀ g.ne'
  linarith [spins_eq e (by linarith) (by linarith)]

lemma AngularMotion.track_continuous (f : AngularMotion n) (i) : Continuous (f.track i) :=
  CrossingPoint.spin_continuous.comp (by fun_prop : Continuous (fun t => f.start i + f.velocity i * t))

private lemma angle_axis (p : CrossingPoint) (g : 0 < p.halfVelocityGap)
    (m : p.time ∈ Ioo (0 : ℝ) 1)
    (f : AngularMotion n) (i) (line : ℝ → ℝ) (norm : ∀ t, |line t| ≤ |t-p.time|)
    (lands : ∀ t, p.angle t (line t) = f.track i t) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, |t-p.time| ≤ r → ∀ y, |y| ≤ r →
      (p.angle t y ∈ f.angles t ↔ y = line t) := by
  have zero : line p.time = 0 := by simpa using norm p.time
  have avoid : ∀ᶠ z : ℝ × ℝ in 𝓝 (p.time, (0 : ℝ)), ∀ j,
      i ≠ j → p.angle z.1 z.2 ≠ f.track j z.1 := by
    simp only [eventually_all]
    intro j d
    have open_ : IsOpen {z : ℝ × ℝ | p.angle z.1 z.2 ≠ f.track j z.1} :=
      (isClosed_eq p.angle_continuous ((f.track_continuous j).comp continuous_fst)).isOpen_compl
    apply open_.mem_nhds
    change p.angle p.time 0 ≠ f.track j p.time
    rw [← zero, lands]
    exact ((f.orderedLifts ⟨m.1.le, m.2.le⟩).inj.ne d)
  filter_upwards [angle_inj p g, eventually_on_square avoid] with r inj apart
  intro t ht y hy
  constructor
  · rintro ⟨j, h⟩
    have ej : i = j := by
      by_contra d
      exact apart t ht y hy j d h.symm
    subst j
    exact inj t _ hy _ ((norm t).trans ht) (h.symm.trans (lands t).symm)
  · rintro rfl
    exact (lands t).symm ▸ f.mem i t

lemma TransverseCrossing.eventually_isolates (d : TransverseCrossing red blue p) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t, |t-p.time| ≤ r → Isolates red blue p r t := by
  have mid : ∀ᶠ z : ℝ × ℝ in 𝓝 (p.time, (0 : ℝ)), z.1 ∈ Ioo (0 : ℝ) 1 :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds d.interior)
  obtain ⟨i, ri⟩ := d.redTrack
  obtain ⟨j, bj⟩ := d.blueTrack
  filter_upwards [eventually_on_square mid, angle_inj p d.positive,
    angle_axis p d.positive d.interior red i (fun t => -(t-p.time)) (fun _ => (abs_neg _).le) ri,
    angle_axis p d.positive d.interior blue j (fun t => t-p.time) (by simp) bj]
    with r m inj rLine bLine
  exact fun t ht => ⟨m t ht (t-p.time) ht, inj t, rLine t ht, bLine t ht⟩

lemma eventually_box_subset (p : CrossingPoint) {U : Set (Circle × ℝ)}
    (h : U ∈ 𝓝 (spin p.center, p.time)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t θ, θ ∈ p.box r t → (θ, t) ∈ U := by
  have near : ∀ᶠ z in 𝓝 (p.time, (0 : ℝ)), (p.angle z.1 z.2, z.1) ∈ U := by
    apply (p.angle_continuous.prodMk continuous_fst).continuousAt
    simpa [uncurry, p.angle_mid] using h
  filter_upwards [eventually_on_square near] with r ok
  rintro t θ ⟨ht, y, hy, rfl⟩
  exact ok t ht y hy

variable {ι : Type} [Finite ι] {site : ι → CrossingPoint}

lemma CrossingFamily.eventually_crossingBoxes (c : CrossingFamily red blue site) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, CrossingBoxes red blue site r := by
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : ι, i ≠ j → ∀ t,
      Disjoint ((site i).box r t) ((site j).box r t) := by
    simp only [eventually_all]
    intro i j d
    have ne : (spin (site i).center, (site i).time) ≠ (spin (site j).center, (site j).time) :=
      fun e => d (c.distinct i j (congrArg Prod.snd e) (congrArg Prod.fst e))
    obtain ⟨U, V, u, v, m, n, k⟩ := t2_separation ne
    filter_upwards [eventually_box_subset (site i) (u.mem_nhds m), eventually_box_subset (site j)
        (v.mem_nhds n)]
      with r hu hv
    intro t
    exact disjoint_left.mpr fun θ a b => disjoint_left.mp k (hu t θ a) (hv t θ b)
  have gap : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j : ι,
      |(site i).time - (site j).time| ≤ r → (site i).time = (site j).time := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : (site i).time = (site j).time
    · exact Eventually.of_forall fun _ _ => e
    have pos := abs_pos.mpr (sub_ne_zero.mpr e)
    have sm : ∀ᶠ r : ℝ in 𝓝[>] 0, r < |(site i).time - (site j).time| :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pos)
    exact sm.mono fun _ h l => (h.not_ge l).elim
  filter_upwards [sep, gap, self_mem_nhdsWithin,
    eventually_all.mpr (fun i => (c.transverseCrossing i).eventually_isolates)] with r se g rp iso
  exact ⟨c, rp, iso, fun t i j d => se i j d t, g⟩

lemma CrossingFamily.count_le_card (c : CrossingFamily red blue site) (i j) (k : ℕ)
    (excess : k < red.velocity i - blue.velocity j) :
    k ≤ Nat.card ι := by
  obtain ⟨t, inj, spec⟩ := lower_bound_crossings red blue i j k excess
  have key (h) : ∃ a, (site a).time = t h := by
    obtain ⟨⟨l, u⟩, eq⟩ := spec h
    have both : red.track i (t h) ∈ red.angles (t h) ∩ blue.angles (t h) :=
      ⟨red.mem _ _, by rw [eq]; apply blue.mem⟩
    obtain ⟨a, e, -⟩ := c.all _ ⟨l.le, u.le⟩ _ both
    exact ⟨a, e⟩
  choose f h using key
  have fi : Injective f := fun x y e => inj (by rw [← h, ← h, e])
  simpa using Nat.card_le_card_of_injective f fi

/-! ## Eased through coordinate -/

/-- Easing in the central part of the collar. -/
structure SmoothRamp (time : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ time
  left : ∀ s, s ≤ - (1/2) → time s = 0
  right : ∀ s, 1/2 ≤ s → time s = 1
  rising : ∀ s ∈ Ioo (- (1/2)) (1/2), 0 < deriv time s

namespace SmoothRamp
variable {time : ℝ → ℝ} (e : SmoothRamp time)
include e

lemma interval : StrictMonoOn time (Icc (- (1/2)) (1/2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) e.smooth.continuous.continuousOn
    (by rw [interior_Icc]; exact e.rising)

lemma bounded (s : ℝ) : time s ∈ Icc (0 : ℝ) 1 := by
  rcases le_total s (- (1/2)) with h|h
  · rw [e.left _ h]; exact ⟨le_rfl, by norm_num⟩
  rcases le_total (1/2) s with k|k
  · rw [e.right _ k]; exact ⟨by norm_num, le_rfl⟩
  have b : - ((1:ℝ)/2) ≤ 1/2 := by norm_num
  have l := e.interval.monotoneOn ⟨le_rfl, b⟩ ⟨h, k⟩ h
  have u := e.interval.monotoneOn ⟨h, k⟩ ⟨b, le_rfl⟩ k
  rw [e.left _ le_rfl] at l
  rw [e.right _ le_rfl] at u
  exact ⟨l, u⟩

lemma central {s : ℝ} (h : time s ∈ Ioo (0 : ℝ) 1) :
    s ∈ Ioo (- (1/2)) (1/2) := by
  constructor
  · by_contra! h'
    exact h.1.ne' (e.left _ h')
  · by_contra! h'
    exact h.2.ne (e.right _ h')

lemma right_inv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : time (invFun time t) = t := by
  have w := intermediate_value_Icc (by norm_num : - ((1 : ℝ)/2) ≤ 1/2)
    e.smooth.continuous.continuousOn
  rw [e.left _ le_rfl, e.right _ le_rfl] at w
  exact invFun_eq (image_subset_range _ _ (w ht))

lemma left_inv {s : ℝ} (h : time s ∈ Ioo (0 : ℝ) 1) : invFun time (time s) = s := by
  have eq := e.right_inv (e.bounded s)
  exact e.interval.injOn
    (Ioo_subset_Icc_self (e.central (by simpa [eq] using h)))
    (Ioo_subset_Icc_self (e.central h)) eq

end SmoothRamp

/-! ## Counting through square smoothings -/

structure LocalSmoothing (red : AngularMotion 2) (blue : AngularMotion n) (site : ι → CrossingPoint)
    (r : ℝ) (time : ℝ → ℝ) (lost : ι → Prop) (cloud : ℝ → Set Circle) : Prop where
  away : ∀ s θ, (∀ i, θ ∉ (site i).box (r/2) (time s)) →
    (θ ∈ cloud s ↔ θ ∈ red.angles (time s) ∪ blue.angles (time s))
  through : ∀ i, ¬ lost i → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    ∀ s, |time s-(site i).time| ≤ r →
      0 < g s ∧ g s ≤ r ∧ ∀ y, |y| ≤ r →
        ((site i).angle (time s) y ∈ cloud s ↔ y = g s ∨ y = -g s)
  caps : ∀ i, lost i → ∀ s, time s = (site i).time →
    Disjoint (cloud s) ((site i).box r (time s))

private structure SmoothedCount (R B C : Set Circle) (loss : Prop) : Prop where
  finite : C.Finite
  lt_of_loss : loss → C.ncard < R.ncard + B.ncard
  eq_of_preserved : ¬ loss → C.ncard = R.ncard + B.ncard ∧ angleProduct C = angleProduct R * angleProduct B

private lemma SmoothedCount.bound {R B C : Set Circle} {l} (t : SmoothedCount R B C l) :
    C.ncard ≤ R.ncard + B.ncard := by
  by_cases h : l
  · exact (t.lt_of_loss h).le
  · exact (t.eq_of_preserved h).1.le

private lemma add_disjointCounts {R B C : Set Circle} (fr : R.Finite) (fb : B.Finite)
    {X Y} (d : Disjoint X Y) {lx ly}
    (x : SmoothedCount (R ∩ X) (B ∩ X) (C ∩ X) lx)
    (y : SmoothedCount (R ∩ Y) (B ∩ Y) (C ∩ Y) ly) :
    SmoothedCount (R ∩ (X ∪ Y)) (B ∩ (X ∪ Y)) (C ∩ (X ∪ Y)) (lx ∨ ly) := by
  simp only [inter_union_distrib_left]
  have disj (S) : Disjoint (S ∩ X) (S ∩ Y) := d.mono inter_subset_right inter_subset_right
  refine ⟨x.finite.union y.finite, ?_, ?_⟩
  · rw [ncard_union_eq (disj C) x.finite y.finite,
      ncard_union_eq (disj R) (fr.inter_of_left _) (fr.inter_of_left _),
      ncard_union_eq (disj B) (fb.inter_of_left _) (fb.inter_of_left _)]
    rintro (l|l)
    · have := x.lt_of_loss l; have := y.bound; omega
    · have := y.lt_of_loss l; have := x.bound; omega
  · intro none
    obtain ⟨a, b⟩ := x.eq_of_preserved (fun l => none (.inl l))
    obtain ⟨a', b'⟩ := y.eq_of_preserved (fun l => none (.inr l))
    constructor
    · rw [ncard_union_eq (disj C) x.finite y.finite,
        ncard_union_eq (disj R) (fr.inter_of_left _) (fr.inter_of_left _),
        ncard_union_eq (disj B) (fb.inter_of_left _) (fb.inter_of_left _)]
      omega
    · rw [angleProduct_union (disj C) x.finite y.finite,
        angleProduct_union (disj R) (fr.inter_of_left _) (fr.inter_of_left _),
        angleProduct_union (disj B) (fb.inter_of_left _) (fb.inter_of_left _), b, b']
      ac_rfl

private lemma sum_smoothedCounts {R B C : Set Circle} (fr : R.Finite) (fb : B.Finite)
    (X : ι → Set Circle) (d : Pairwise (Disjoint on X))
    (lost : ι → Prop)
    (patch : ∀ i, SmoothedCount (R ∩ X i) (B ∩ X i) (C ∩ X i) (lost i))
    (off : ∀ θ, θ ∉ ⋃ i, X i →
      (θ ∈ C ↔ θ ∈ R ∪ B) ∧ θ ∉ R ∩ B) :
    SmoothedCount R B C (∃ i, lost i) := by
  classical
  let H := (⋃ i, X i)ᶜ
  have base : SmoothedCount (R ∩ H) (B ∩ H) (C ∩ H) False := by
    have agree : C ∩ H = (R ∪ B) ∩ H := by
      ext θ
      exact and_congr_left (fun h => (off θ h).1)
    have sep : Disjoint (R ∩ H) (B ∩ H) :=
      disjoint_left.mpr fun θ a b => (off θ a.2).2 ⟨a.1, b.1⟩
    rw [agree, union_inter_distrib_right]
    exact ⟨(fr.inter_of_left _).union (fb.inter_of_left _), False.elim, fun _ =>
      ⟨ncard_union_eq sep (fr.inter_of_left _) (fb.inter_of_left _),
        angleProduct_union sep (fr.inter_of_left _) (fb.inter_of_left _)⟩⟩
  let bag (s : Finset ι) := H ∪ ⋃ i ∈ s, X i
  have ind (s : Finset ι) :
      SmoothedCount (R ∩ bag s) (B ∩ bag s) (C ∩ bag s) (∃ i ∈ s, lost i) := by
    induction s using Finset.induction_on with
    | empty => simpa [bag] using base
    | insert i s notin ih =>
      have sep : Disjoint (X i) (bag s) := by
        apply disjoint_left.mpr
        rintro θ hi (away|rest)
        · exact away (mem_iUnion_of_mem i hi)
        obtain ⟨j, m, z⟩ := mem_iUnion₂.mp rest
        exact disjoint_left.mp (d (by rintro rfl; exact notin m)) hi z
      have sets : bag (insert i s) = X i ∪ bag s := by
        unfold bag
        rw [Finset.set_biUnion_insert]; ac_rfl
      rw [sets, show (∃ j ∈ insert i s, lost j) = (lost i ∨ ∃ j ∈ s, lost j) by simp]
      exact add_disjointCounts fr fb sep (patch i) ih
  let := Fintype.ofFinite ι
  simpa [bag, H, -compl_iUnion] using ind Finset.univ

private lemma fiber_one (p : CrossingPoint) (C : Set Circle) (r t : ℝ)
    (hit : |t-p.time| ≤ r) (b : ℝ) (hr : |b| ≤ r)
    (spec : ∀ y, |y| ≤ r → (p.angle t y ∈ C ↔ y = b)) :
    C ∩ p.box r t = {p.angle t b} := by
  apply Subset.antisymm
  · rintro θ ⟨h, _, y, hy, rfl⟩
    rw [(spec y hy).mp h]; exact mem_singleton _
  · exact singleton_subset_iff.mpr ⟨(spec b hr).mpr rfl, hit, b, hr, rfl⟩

private lemma fiber_two (p : CrossingPoint) (C : Set Circle) (r t : ℝ)
    (hit : |t-p.time| ≤ r) (b : ℝ) (hr : |b| ≤ r)
    (spec : ∀ y, |y| ≤ r → (p.angle t y ∈ C ↔ y = b ∨ y = -b)) :
    C ∩ p.box r t = {p.angle t b, p.angle t (-b)} := by
  apply Subset.antisymm
  · rintro θ ⟨h, _, y, hy, rfl⟩
    rcases (spec y hy).mp h with rfl|rfl <;> simp
  · have h' : |-b| ≤ r := by simpa using hr
    exact insert_subset ⟨(spec b hr).mpr (.inl rfl), hit, b, hr, rfl⟩
      (singleton_subset_iff.mpr ⟨(spec (-b) h').mpr (.inr rfl), hit, -b, h', rfl⟩)

namespace LocalSmoothing

variable {r : ℝ} {time : ℝ → ℝ} {lost : ι → Prop} {C : ℝ → Set Circle}

private lemma smoothedCount (e : LocalSmoothing red blue site r time lost C)
    (g : CrossingBoxes red blue site r) (s : ℝ) (u : time s ∈ Icc (0 : ℝ) 1)
    (clear : ∀ i, lost i → |time s-(site i).time| ≤ r → time s = (site i).time) :
    SmoothedCount (red.angles (time s)) (blue.angles (time s)) (C s)
      (∃ i, lost i ∧ |time s-(site i).time| ≤ r) := by
  have rpos := g.pos
  let t := time s
  apply sum_smoothedCounts (red.finite _) (blue.finite _) _ (g.disj t)
  · intro i
    by_cases hit : |time s-(site i).time| ≤ r
    · have isol := g.isolates i t hit
      rw [fiber_one _ _ _ _ hit _ (by simpa only [abs_neg] using hit :
          |- (time s - (site i).time)| ≤ r) isol.redAxis,
        fiber_one _ _ _ _ hit _ hit isol.blueAxis]
      by_cases y : lost i
      · have eq := clear i y hit
        have disj := e.caps i y s eq
        rw [disjoint_iff_inter_eq_empty.mp disj]
        exact ⟨finite_empty, by simp, fun n => (n ⟨y, hit⟩).elim⟩
      obtain ⟨f, -, spec⟩ := e.through i y
      obtain ⟨pos, w, shape⟩ := spec s hit
      have b : |f s| ≤ r := by rwa [abs_of_pos pos]
      rw [fiber_two _ _ _ _ hit _ b shape]
      have diff : (site i).angle t (f s) ≠ (site i).angle t (-f s) :=
        fun eq => by linarith [isol.inj _ b _ (by simpa using b) eq]
      refine ⟨(finite_singleton _).insert _, fun h => (y h.1).elim, fun _ => ⟨?_, ?_⟩⟩
      · simp [ncard_pair diff, t]
      unfold angleProduct
      rw [finprod_mem_insert _ (a := (site i).angle t (f s))
        (s := {(site i).angle t (-f s)}) (fun m => diff (mem_singleton_iff.mp m)) (finite_singleton _)]
      simp only [finprod_mem_singleton]
      rw [CrossingPoint.pair_angle, mul_comm ((site i).angle t (-(t-(site i).time))),
          CrossingPoint.pair_angle]
    have empty : (site i).box r t = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h => hit h.1
    rw [empty, inter_empty, inter_empty, inter_empty]
    exact ⟨finite_empty, fun h => (hit h.2).elim, fun _ => by simp [angleProduct]⟩
  · intro θ off
    constructor
    · apply e.away
      exact fun i h => off (mem_iUnion.mpr ⟨i, (site i).box_mono (by linarith) _ h⟩)
    · intro both
      obtain ⟨i, a, b⟩ := g.all _ u θ both
      have h : θ ∈ (site i).box r (time s) := by
        rw [← a, ← b]
        exact ⟨by simpa using rpos.le, 0, by simpa using rpos.le, (site i).angle_mid⟩
      exact off (mem_iUnion.mpr ⟨i, h⟩)

private lemma germ (e : LocalSmoothing red blue site r time lost C)
    (g : CrossingBoxes red blue site r) (smooth : ContDiff ℝ ∞ time)
    (s : ℝ) (clear : ∀ i, lost i → |time s-(site i).time| ≤ r → time s = (site i).time)
    (θ : Circle) (hθ : θ ∈ C s) :
    ∃ lift : ℝ → ℝ, ContDiff ℝ ∞ lift ∧ spin (lift s) = θ ∧
      ∀ᶠ s' in 𝓝 s, spin (lift s') ∈ C s' := by
  have rp := g.pos
  by_cases away : ∀ i, θ ∉ (site i).box (r/2) (time s)
  · have h : ∃ lift : ℝ → ℝ, ContDiff ℝ ∞ lift ∧ spin (lift s) = θ ∧
        ∀ s', spin (lift s') ∈ red.angles (time s') ∪ blue.angles (time s') := by
      rcases (e.away s θ away).mp hθ with ⟨i,hi⟩|⟨i,hi⟩
      · exact ⟨_, contDiff_const.add (contDiff_const.mul smooth), hi, fun s' => .inl (red.mem _ _)⟩
      · exact ⟨_, contDiff_const.add (contDiff_const.mul smooth), hi, fun s' => .inr (blue.mem _ _)⟩
    obtain ⟨lift, sm, rfl, mem⟩ := h
    refine ⟨lift, sm, rfl, ?_⟩
    have stays : ∀ᶠ s' in 𝓝 s, ∀ i, spin (lift s') ∉ (site i).box (r/2) (time s') := by
      rw [eventually_all]
      intro i
      exact (((site i).box_closed (r/2)).preimage
        ((CrossingPoint.spin_continuous.comp sm.continuous).prodMk smooth.continuous)).isOpen_compl.mem_nhds
        (away i)
    filter_upwards [stays] with s' stay
    exact (e.away _ _ stay).mpr (mem s')
  push Not at away
  obtain ⟨i, h⟩ := away
  have hit := h.1
  replace h := (site i).box_mono (by linarith : r/2 ≤ r) _ h
  have alive : ¬ lost i := fun l =>
    disjoint_left.mp (e.caps i l s (clear i l h.1)) hθ h
  obtain ⟨f, cf, spec⟩ := e.through i alive
  obtain ⟨he, y, hy, rfl⟩ := h
  have pair := (spec s he).2.2 _ hy |>.mp hθ
  have strand : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u s = y ∧
      ∀ a, u a = f a ∨ u a = -f a := by
    rcases pair with p|p
    · exact ⟨_, cf, p.symm, fun _ => .inl rfl⟩
    · exact ⟨_, cf.neg, p.symm, fun _ => .inr rfl⟩
  obtain ⟨u, cu, eq, one⟩ := strand
  refine ⟨fun a => (site i).center + (site i).meanVelocity*(time a-(site i).time) -
      (site i).halfVelocityGap * u a,
    by fun_prop, by dsimp only; rw [eq]; rfl, ?_⟩
  have near : ∀ᶠ a in 𝓝 s, |time a-(site i).time| < r :=
    (smooth.continuous.sub continuous_const).abs.continuousAt
      (Iio_mem_nhds (hit.trans_lt (by linarith)))
  filter_upwards [near] with a ha
  obtain ⟨p, b, z⟩ := spec a ha.le
  have ur : |u a| ≤ r := by
    rcases one a with e'|e'
    · rwa [e', abs_of_pos p]
    · rwa [e', abs_neg, abs_of_pos p]
  exact (z _ ur).mpr (one a)

/-- At a cap center, transverse width drops even for simultaneous crossings. -/
lemma narrower (e : LocalSmoothing red blue site r time lost C)
    (g : CrossingBoxes red blue site r) (clock : SmoothRamp time) (any : ∃ i, lost i) :
    ∃ s ∈ Ioo (- (1/2)) (1/2),
      (C s).Finite ∧ (C s).ncard < 2+n ∧
      ∀ θ ∈ C s, ∃ lift : ℝ → ℝ, ContDiff ℝ ∞ lift ∧ spin (lift s) = θ ∧
        ∀ᶠ s' in 𝓝 s, spin (lift s') ∈ C s' := by
  obtain ⟨j, l⟩ := any
  let s := invFun time (site j).time
  have phase := (g.transverseCrossing j).interior
  have eq : time s = (site j).time := clock.right_inv (Ioo_subset_Icc_self phase)
  have clear : ∀ i, lost i → |time s-(site i).time| ≤ r → time s = (site i).time := by
    rw [eq]
    exact fun i _ => g.positiveAngleGap j i
  have y := e.smoothedCount g s (clock.bounded _) clear
  refine ⟨s, clock.central (by rwa [eq]), y.finite, ?_, e.germ g clock.smooth s clear⟩
  simpa only [red.ncard (clock.bounded s), blue.ncard (clock.bounded s)] using
    y.lt_of_loss ⟨j, l, by simpa only [eq, sub_self, abs_zero] using g.pos.le⟩

variable {L P Q : Set Circle}

omit [Finite ι] in
lemma ends (e : LocalSmoothing red blue site r time lost C)
    (g : CrossingBoxes red blue site r)
    (p : Pairing L P Q red blue)
    {s : ℝ} (tip : time s = 0 ∨ time s = 1) :
    C s = L := by
  have tiny : r/2 ≤ r := by linarith [g.pos]
  have asIs : C s = red.angles (time s) ∪ blue.angles (time s) := by
    ext θ
    apply e.away
    intro i h
    have m := (g.isolates i _ (h.1.trans tiny)).middle
    rcases tip with v|v
    · exact m.1.ne' v
    · exact m.2.ne v
  rcases tip with v|v
  · rw [asIs, v, p.inlet_union]
  · rw [asIs, v, p.outlet_union]

lemma preserve (e : LocalSmoothing red blue site r time lost C)
    (g : CrossingBoxes red blue site r) (clock : SmoothRamp time)
    (p : Pairing L P Q red blue) (safe : ∀ i, ¬ lost i) (s : ℝ) :
    (C s).ncard = 2+n ∧
      angleProduct (C s) = angleProduct L * spin ((red.displacement + blue.displacement)*time s) ∧
      ∀ θ ∈ C s, ∃ lift : ℝ → ℝ, ContDiff ℝ ∞ lift ∧ spin (lift s) = θ ∧
        ∀ᶠ s' in 𝓝 s, spin (lift s') ∈ C s' := by
  have clear : ∀ i, lost i → |time s-(site i).time| ≤ r → time s = (site i).time :=
    fun i l => (safe i l).elim
  obtain ⟨num, cog⟩ := (e.smoothedCount g s (clock.bounded s) clear).eq_of_preserved (by
    rintro ⟨i, l, -⟩; exact safe i l)
  rw [red.ncard (clock.bounded s), blue.ncard (clock.bounded s)] at num
  exact ⟨num, cog.trans (p.totalAngleProduct (clock.bounded s)), e.germ g clock.smooth s clear⟩

end LocalSmoothing

end Western.Checkerboard

end

end OAI.Geometry.ExoticSphere
