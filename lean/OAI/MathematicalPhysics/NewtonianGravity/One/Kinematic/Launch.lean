module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Sites
import OAI.MathematicalPhysics.NewtonianGravity.SiteDynamics
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Kinematic

/-!
## Proxy coordinates

Kinematic ingredient. Given masses, a family of particles `G`, an index `i ∈ G`, a unit
projection `n` and a separation cutoff `δ`, construct a moving proxy
for the projected position of `i`. Error: `O(δ)` uniformly. Slope (from left): that of the
projected center of **some** cluster in `G` separated at `δ`. Thus slope bounds for
separated clusters control individual displacements (up to that error).

Technique: maximize the position of a cluster with a bonus proportional to mass. Comparing
the winner with addition/removal of a cluster forces a positional gap; the same trick will
be used with velocities. See `proxy_near`, `deriv_proxy`, `move_real`.
-/

section Proxy

open Filter Finset
open scoped Topology RealInnerProductSpace

open Classical

/-! ### Left derivatives of finite maxima -/

section
variable {α : Type} [Finite α]

lemma le_max (f : α → ℝ) (i : α) : f i ≤ ⨆ i, f i :=
  le_ciSup (Set.finite_range f).bddAbove i

variable [Nonempty α]

lemma attained (f : α → ℝ) : ∃ i, f i = ⨆ i, f i :=
  exists_eq_ciSup_of_finite

lemma continuous_max {X : Type} [TopologicalSpace X] {x : X}
    (f : α → X → ℝ) (h : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ⨆ i, f i y) x := by
  let := Fintype.ofFinite α
  simpa only [sup'_univ_eq_ciSup] using
    ContinuousAt.finset_sup'_apply univ_nonempty (fun i _ => h i)

/-- At a finite maximum the lowest active left derivative is the left derivative. -/
lemma deriv_max {x : ℝ} (f : α → ℝ → ℝ) (d : α → ℝ)
    (hf : ∀ i, HasDerivWithinAt (f i) (d i) (Set.Iio x) x) :
    ∃ i, f i x = (⨆ j, f j x) ∧
      HasDerivWithinAt (fun y => ⨆ j, f j y) (d i) (Set.Iio x) x := by
  let g (y) := ⨆ j, f j y
  have hg (j y) : f j y ≤ g y := le_max (fun j => f j y) j
  have : Nonempty {i // f i x = g x} :=
    let ⟨i, hi⟩ := attained (fun i => f i x)
    ⟨⟨i, hi⟩⟩
  obtain ⟨⟨i, hi⟩, hmin⟩ := Finite.exists_min fun j : {i // f i x = g x} => d j
  refine ⟨i, hi, ?_⟩
  change HasDerivWithinAt g _ _ _
  have hx : x ∉ Set.Iio x := lt_irrefl x
  rw [hasDerivWithinAt_iff_tendsto_slope' hx, tendsto_order]
  constructor
  · intro a ha
    have : ∀ᶠ y in 𝓝[<] x, ∀ j, f j y = g y → a < slope g x y := by
      refine eventually_all.mpr fun j => ?_
      rcases (hg j x).eq_or_lt with hj | hj
      · have hd := (hasDerivWithinAt_iff_tendsto_slope' hx).mp (hf j)
        filter_upwards [tendsto_const_nhds.eventually_lt hd
          (ha.trans_le (hmin ⟨j, hj⟩))] with y hy he
        rw [slope_def_field, he, hj] at hy
        rwa [slope_def_field]
      · have hc (k) := (hf k).continuousWithinAt.tendsto
        filter_upwards [(hc j).eventually_lt (hc i) (hi ▸ hj)] with y hy he
        exact ((hy.trans_le (hg i y)).ne he).elim
    filter_upwards [this] with y hy
    obtain ⟨j, hj⟩ := attained (fun j => f j y)
    exact hy j hj
  · intro b hb
    filter_upwards [(hf i).limsup_slope_le' hx hb, self_mem_nhdsWithin] with y hy hyx
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hyx), hi] at hy
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hyx)]
    exact hy.trans_le (sub_le_sub_right (hg i y) _)
end

variable {ι : Type} {d : ℕ} {m : Mass ι}
variable {n : V d} {q : Config ι d} {b p δ : ℝ}
variable {G s t : Finset ι}

/-! ### Mass-bonus winners -/

/-- Center projection plus mass bonus (for either positions or velocities). -/
def pick (m : Mass ι) (n : V d) (q : Config ι d) (b : ℝ) (s : Finset ι) : ℝ :=
  ⟪n, m.center s q⟫ + b * m.weight s

/-- Total excess over a price. It has a simple formula under disjoint union. -/
def gain (m : Mass ι) (n : V d) (q : Config ι d) (b p : ℝ) (s : Finset ι) : ℝ :=
  m.weight s * (pick m n q b s - p)

lemma proj_sum (hm : m.Pos) :
    m.weight s * ⟪n, m.center s q⟫ = ∑ i ∈ s, m i * ⟪n, q i⟫ := by
  rw [← real_inner_smul_right, hm.smul_center, inner_sum]
  simp only [real_inner_smul_right]

lemma gain_diff [DecidableEq ι] (hm : m.Pos) (h : Disjoint s t) :
    gain m n q b p (s ∪ t) - gain m n q b p s =
    m.weight t * (⟪n, m.center t q⟫ - p + b * (2 * m.weight s + m.weight t)) := by
  simp only [gain, pick, mul_sub, mul_add, proj_sum hm, sum_union h]
  rw [m.weight_union h]
  est -enrich

variable [Fintype ι]

lemma min_le_mass (hm : m.Pos) (hs : s.Nonempty) : m.minMass ≤ m.weight s :=
  let ⟨i, hi⟩ := hs
  (m.minMass_le i).trans (hm.le_weight hi)

variable [Nonempty ι]

lemma cancel {x b r w : ℝ} (hb : 0 < b) (hr : 0 < r) (hw : r ≤ w)
    (h : w * x ≤ b * r ^ 2 / 2) : x ≤ b * r / 2 := by
  apply le_of_mul_le_mul_left _ (hr.trans_le hw)
  est [h, hb, hr, hw]

/-- A near-maximizer beats an addition and a removal. The inside projection is higher. -/
lemma gap [DecidableEq ι] {u : Finset ι}
    (hm : m.Pos) (hb : 0 < b)
    (ht : t.Nonempty) (hu : u.Nonempty) (hts : t ⊆ s) (hsu : Disjoint s u)
    (hr : gain m n q b p (s \ t) - gain m n q b p s ≤ b * m.minMass ^ 2 / 2)
    (ha : gain m n q b p (s ∪ u) - gain m n q b p s ≤ b * m.minMass ^ 2 / 2) :
    b * m.minMass ≤ ⟪n, m.center t q⟫ - ⟪n, m.center u q⟫ := by
  have hd : Disjoint (s \ t) t := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have e := m.weight_union hd
  rw [sdiff_union_of_subset hts] at e
  rw [gain_diff hm hsu] at ha
  have he := gain_diff (n := n) (q := q) (b := b) (p := p) hm hd
  rw [sdiff_union_of_subset hts] at he
  rw [← neg_sub, he, ← mul_neg] at hr
  have h1 := min_le_mass hm ht
  have h2 := min_le_mass hm hu
  est -enrich [cancel hb hm.minMass_pos h1 hr, cancel hb hm.minMass_pos h2 ha,
    e, h1, h2, hb]

/-! ### Two layers of optimization

`top(A)` is the largest pick in A. It is the projected position (plus a bonus) of some
separated cluster within A.

To make a proxy for i, minimize `top(A) - Cδ mass(A)` over sets containing i. The new
bonus makes A itself separated in G, and this value stays close to i's projection.
-/

section
variable (m n q δ)

abbrev Small (s : Finset ι) := {t : Finset ι // t ⊆ s ∧ t.Nonempty}

abbrev Big (G : Finset ι) (i : ι) := {s : Finset ι // s ⊆ G ∧ i ∈ s}

def top (s : Finset ι) : ℝ :=
  ⨆ t : Small s, pick m n q (δ / m.minMass) t

def penalty (m : Mass ι) : ℝ :=
  (2 + m.total / m.minMass) / m.minMass

def cost (s : Finset ι) : ℝ :=
  top m n q δ s - penalty m * δ * m.weight s

/-- Proxy by minimizing the cost over sets containing i. -/
def proxy (G : Finset ι) (i : ι) : ℝ :=
  -⨆ s : Big G i, -cost m n q δ s

end

variable {i : ι}

omit [Nonempty ι] in
lemma pick_le (ht : t.Nonempty) (hts : t ⊆ s) :
    pick m n q (δ / m.minMass) t ≤ top m n q δ s :=
  le_max (fun t : Small s => pick m n q (δ / m.minMass) t) ⟨t, hts, ht⟩

omit [Nonempty ι] in
lemma proxy_le (h : s ⊆ G) (hi : i ∈ s) :
    proxy m n q δ G i ≤ cost m n q δ s :=
  neg_le.mp (le_max (fun s : Big G i => -cost m n q δ s) ⟨s, h, hi⟩)

lemma proj_le (hm : m.Pos) (hδ : 0 < δ) (hi : i ∈ s) :
    ⟪n, q i⟫ ≤ top m n q δ s := by
  apply le_trans _ (pick_le (singleton_nonempty i) (singleton_subset_iff.mpr hi))
  rw [pick, hm.center_singleton, m.weight_singleton]
  exact le_add_of_nonneg_right (mul_pos (div_pos hδ hm.minMass_pos) (hm i)).le

lemma top_le (hm : m.Pos) (hδ : 0 < δ) (hs : s.Nonempty)
    {x : ℝ} (h : ∀ i ∈ s, ⟪n, q i⟫ ≤ x) :
    top m n q δ s ≤ x + δ / m.minMass * m.total := by
  have : Nonempty (Small s) := ⟨⟨s, Subset.rfl, hs⟩⟩
  apply ciSup_le
  rintro ⟨t, hts, ht⟩
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hm.weight_le_total t)
    (div_pos hδ hm.minMass_pos).le)
  apply le_of_mul_le_mul_left _ (hm.weight_pos ht)
  rw [proj_sum hm, Mass.weight, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (hts hi)) (hm i).le

lemma penalty_pos (hm : m.Pos) : 0 < penalty m :=
  div_pos (add_pos zero_lt_two (div_pos hm.total_pos hm.minMass_pos)) hm.minMass_pos

/-- Constant for the proxy approximation bound. -/
def proxyConst (m : Mass ι) : ℝ :=
  penalty m * m.total + m.total / m.minMass

lemma proxy_near (hm : m.Pos) (hδ : 0 < δ) (hi : i ∈ G) :
    |proxy m n q δ G i - ⟪n, q i⟫| ≤ proxyConst m * δ := by
  have single := singleton_subset_iff.mpr hi
  have lower : ⟪n, q i⟫ - penalty m * δ * m.total ≤ proxy m n q δ G i := by
    have : Nonempty (Big G i) := ⟨⟨G, Subset.rfl, hi⟩⟩
    rw [proxy, le_neg]
    apply ciSup_le
    rintro ⟨s, _, hi⟩
    exact neg_le_neg (sub_le_sub (proj_le hm hδ hi) (mul_le_mul_of_nonneg_left
      (hm.weight_le_total s) (mul_pos (penalty_pos hm) hδ).le))
  have upper : proxy m n q δ G i ≤ ⟪n, q i⟫ + δ / m.minMass * m.total := by
    apply (proxy_le single (mem_singleton_self i)).trans
    apply (sub_le_self _ (mul_nonneg (mul_pos (penalty_pos hm) hδ).le
      (hm.weight_nonneg {i}))).trans
    exact top_le hm hδ (singleton_nonempty i) fun j hj => (mem_singleton.mp hj) ▸ le_rfl
  unfold proxyConst
  est -enrich [hm.total_pos, hm.minMass_pos, penalty_pos hm, hδ, lower, upper]

lemma proj_gap_bound (hn : ‖n‖ ≤ 1) (a b : V d) :
    |⟪n, a⟫ - ⟪n, b⟫| ≤ ‖a - b‖ := by
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

lemma outer_sep (hm : m.Pos) (hδ : 0 < δ) (hn : ‖n‖ ≤ 1)
    (hs : s ⊆ G) (hi : i ∈ s) (eq : proxy m n q δ G i = cost m n q δ s) :
    SepIn q δ G s := by
  refine ⟨⟨i, hi⟩, hs, fun j hj k hk hks => ?_⟩
  by_contra! h
  have htop : top m n q δ (insert k s) ≤ top m n q δ s + δ + δ / m.minMass * m.total := by
    apply top_le hm hδ (insert_nonempty k s)
    intro l hl
    rcases mem_insert.mp hl with rfl | hl'
    · have htt : ⟪n, q j⟫ ≤ top m n q δ s := proj_le hm hδ hj
      est -enrich [htt, proj_gap_bound hn (q j) (q l), h]
    · exact (proj_le hm hδ hl').trans (le_add_of_nonneg_right hδ.le)
  have hc : cost m n q δ s ≤ cost m n q δ (insert k s) := eq ▸
    proxy_le (insert_subset hk hs) (mem_insert_of_mem hi)
  rw [cost, cost, m.weight_insert hks] at hc
  have pe : penalty m * m.minMass = 2 + m.total / m.minMass :=
    div_mul_cancel₀ _ hm.minMass_pos.ne'
  change False
  est [htop, hc, m.minMass_le k, penalty_pos hm, hδ, pe]

lemma inner_sep (hm : m.Pos) (hδ : 0 < δ) (hn : ‖n‖ ≤ 1)
    (ht : t.Nonempty) (hts : t ⊆ s)
    (eq : top m n q δ s = pick m n q (δ / m.minMass) t) :
    SepIn q δ s t := by
  have hb := div_pos hδ hm.minMass_pos
  let g := gain m n q (δ / m.minMass) (top m n q δ s)
  have high : g t = 0 := by unfold g gain; rw [eq, sub_self, mul_zero]
  have diff {u} (hu : u ⊆ s) :
      g u - g t ≤ δ / m.minMass * m.minMass ^ 2 / 2 := by
    rw [high, sub_zero]
    refine le_trans ?_ (div_nonneg (mul_nonneg hb.le (sq_nonneg _)) zero_le_two)
    rcases u.eq_empty_or_nonempty with rfl | hne
    · unfold g gain
      rw [m.weight_empty, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hm.weight_nonneg _) (sub_nonpos.mpr (pick_le hne hu))
  refine ⟨ht, hts, fun j hj k hk hkt => ?_⟩
  have e := gap hm hb (singleton_nonempty j) (singleton_nonempty k)
    (singleton_subset_iff.mpr hj) (disjoint_singleton_right.mpr hkt)
    (diff (sdiff_subset.trans hts)) (diff (union_subset hts (singleton_subset_iff.mpr hk)))
  rw [div_mul_cancel₀ _ hm.minMass_pos.ne', hm.center_singleton, hm.center_singleton] at e
  exact e.trans ((le_abs_self _).trans (proj_gap_bound hn _ _))

/-! ### Continuity and slope -/

omit [Nonempty ι] [Fintype ι] in
lemma continuous_pick {X : Type} [TopologicalSpace X] {x : X}
    {q : X → Config ι d} {n : X → V d}
    (hn : ContinuousAt n x) (hq : ContinuousAt q x) :
    ContinuousAt (fun y => pick m (n y) (q y) b s) x :=
  (hn.inner ((m.center s).continuous.continuousAt.comp hq)).add continuousAt_const

omit [Nonempty ι] in
lemma continuous_proxy {X : Type} [TopologicalSpace X] {x : X}
    {q : X → Config ι d} {n : X → V d}
    (hn : ContinuousAt n x) (hq : ContinuousAt q x) (hi : i ∈ G) :
    ContinuousAt (fun y => proxy m (n y) (q y) δ G i) x := by
  have : Nonempty (Big G i) := ⟨⟨G, Subset.rfl, hi⟩⟩
  refine (continuous_max (fun s : Big G i => fun y => -cost m (n y) (q y) δ s) ?_).neg
  rintro ⟨s, _, hi⟩
  have : Nonempty (Small s) := ⟨⟨s, Subset.rfl, i, hi⟩⟩
  exact ((continuous_max (fun t : Small s => fun y => pick m (n y) (q y) _ t)
    (fun _ => continuous_pick hn hq)).sub continuousAt_const).neg

omit [Nonempty ι] in
lemma deriv_pick {x : ℝ} {q : ℝ → Config ι d} {v : Config ι d}
    (hq : HasDerivAt q v x) :
    HasDerivAt (fun y => pick m n (q y) b s) ⟪n, m.center s v⟫ x :=
  (((innerSL ℝ n).comp (m.center s)).hasFDerivAt.comp_hasDerivAt x hq).add_const _

lemma deriv_proxy (hm : m.Pos) (hδ : 0 < δ) (hn : ‖n‖ ≤ 1)
    (hi : i ∈ G) {x : ℝ} {q : ℝ → Config ι d} {v : Config ι d}
    (hq : HasDerivAt q v x) :
    ∃ s, SepIn (q x) δ G s ∧
      HasDerivWithinAt (fun y => proxy m n (q y) δ G i)
        ⟪n, m.center s v⟫ (Set.Iio x) x := by
  have h (s : Big G i) : ∃ t, SepIn (q x) δ s.val t ∧
      HasDerivWithinAt (fun y => cost m n (q y) δ s)
        ⟪n, m.center t v⟫ (Set.Iio x) x := by
    have : Nonempty (Small s.val) := ⟨⟨s, Subset.rfl, i, s.property.2⟩⟩
    obtain ⟨⟨t, hts, ht⟩, eq, hd⟩ :=
      deriv_max (fun t : Small s.val => fun y => pick m n (q y) (δ / m.minMass) t)
        (fun t => ⟪n, m.center t v⟫) (fun _ => (deriv_pick hq).hasDerivWithinAt)
    exact ⟨t, inner_sep hm hδ hn ht hts eq.symm, hd.sub_const _⟩
  choose t ht hd using h
  have : Nonempty (Big G i) := ⟨⟨G, Subset.rfl, hi⟩⟩
  obtain ⟨s, eq, hx⟩ := deriv_max (fun s : Big G i => fun y => -cost m n (q y) δ s)
    (fun s => -⟪n, m.center (t s) v⟫) (fun s => (hd s).neg)
  have hs := outer_sep hm hδ hn s.property.1 s.property.2 (neg_eq_iff_eq_neg.mpr eq.symm)
  refine ⟨t s, ?_, ?_⟩
  · refine ⟨(ht s).1, (ht s).2.1.trans hs.2.1, fun j hj k hk hkt => ?_⟩
    by_cases hks : k ∈ s.val
    · exact (ht s).2.2 j hj k hks hkt
    · exact hs.2.2 j ((ht s).2.1 hj) k hk hks
  · have := hx.neg
    rw [neg_neg] at this
    exact this

/-! ### Kinematic displacement bound -/

lemma direction (v : V d) : ∃ n : V d, ‖n‖ ≤ 1 ∧ ⟪n, v⟫ = ‖v‖ := by
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    est
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    est

lemma left_gt {f : ℝ → ℝ} {x d : ℝ}
    (hf : HasDerivWithinAt f d (Set.Iio x) x) (hd : d < 0) :
    ∀ᶠ y in 𝓝[<] x, f x < f y := by
  filter_upwards [hf.limsup_slope_le' (lt_irrefl x) hd, self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hyx), zero_mul] at hy
  exact sub_pos.mp hy

lemma mean {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, ∀ d, HasDerivWithinAt f d (Set.Iio x) x →
      f b - f a ≤ (b - a) * d := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, fun _ _ => by rw [sub_self, sub_self, zero_mul]⟩
  let g (x) := (b - a) * f x - x * (f b - f a)
  have gc : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_const.mul hc).sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨x, hax, hxb, hx⟩ : ∃ x, a < x ∧ x ≤ b ∧ IsMaxOn g (Set.Icc a b) x := by
    obtain ⟨x, ⟨hl, hr⟩, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ gc
    rcases hl.eq_or_lt with he | hl'
    · have e : g a = g b := by unfold g; est
      rw [← he] at hx
      exact ⟨b, hab', le_rfl, fun y hy => (hx hy).trans_eq e⟩
    · exact ⟨x, hl', hr, hx⟩
  refine ⟨x, ⟨hax.le, hxb⟩, fun d hd => ?_⟩
  have gd : HasDerivWithinAt g ((b - a) * d - 1 * (f b - f a)) (Set.Iio x) x :=
    (hd.const_mul _).sub (((hasDerivAt_id x).mul_const _).hasDerivWithinAt)
  rw [one_mul] at gd
  by_contra! hn
  obtain ⟨y, hy, hlo, hhi⟩ := ((left_gt gd (sub_neg.mpr hn)).and (Ioo_mem_nhdsLT hax)).exists
  exact hy.not_ge (hx ⟨hlo.le, hhi.le.trans hxb⟩)

omit [Nonempty ι] in
/-- Displacement relative to any moving frame. -/
lemma move_real (hm : m.Pos) {a b : ℝ} (hab : a ≤ b)
    {q v : ℝ → Config ι d} (hd : ∀ t ∈ Set.Icc a b, HasDerivAt q (v t) t)
    (hδ : 0 < δ) (hi : i ∈ G) (w : V d) :
    ∃ t ∈ Set.Icc a b, ∃ s, SepIn (q t) δ G s ∧
      ‖q b i - q a i - (b - a) • w‖ ≤
        2 * (proxyConst m * δ) + (b - a) * ‖m.center s (v t) - w‖ := by
  let : Nonempty ι := ⟨i⟩
  obtain ⟨n, hn, e⟩ := direction (q b i - q a i - (b - a) • w)
  obtain ⟨t, ht, h⟩ := mean hab (f := fun t => proxy m n (q t) δ G i)
    fun t ht => (continuous_proxy continuousAt_const (hd t ht).continuousAt hi).continuousWithinAt
  obtain ⟨s, hs, hd⟩ := deriv_proxy hm hδ hn hi (hd t ht)
  refine ⟨t, ht, s, hs, ?_⟩
  rw [← e, inner_sub_right, inner_sub_right, real_inner_smul_right]
  have near (x) := proxy_near (n := n) (q := q x) hm hδ hi
  est -enrich [near a, near b, h _ hd, proj_gap_bound hn (m.center s (v t)) w, hab]

end Proxy

section Move
open Ul
open scoped Gauge

/-- `move_real` on an internal trajectory. -/
public lemma moveIn [World] {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}
    (A : UArc m d) {a b} (ha : a ∈ A.I) (hb : b ∈ A.I) (hab : a ≤ b)
    {δ : Ul ℝ} (hδ : 0 < δ) {G : Finset ι} {i} (hi : i ∈ G) (v : Ul (V d)) :
    ∃ t ∈ Set.Icc a b, ∃ S, USepIn (A.q t) δ G S ∧
      un ((A.q b).at i - (A.q a).at i - (b - a) • v) ≼₀ δ + (b - a) * un (m.uc S (A.v t) - v) := by
  suffices ∃ t ∈ Set.Icc a b, ∃ S, USepIn (A.q t) δ G S ∧
      un ((A.q b).at i - (A.q a).at i - (b - a) • v) ≤
        2 * (std (proxyConst m) * δ) + (b - a) * un (m.uc S (A.v t) - v) by
    obtain ⟨t, ht, S, hs, e⟩ := this
    exact ⟨t, ht, S, hs, by trop [e, hδ, sub_nonneg.mpr hab]⟩
  have hd := fun t (ht : t ∈ Set.Icc a b) => A.derivAt (Set.Icc_subset_Icc ha.1 hb.2 ht)
  transfer [hab, hd, hδ]
  exact fun ha hd hδ => move_real A.pos ha (fun t ht => (hd t ht).fst) hδ hi _

/-- Displacement controlled by some separated-cluster speed. -/
public theorem move [World] {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ} {m : Mass ι}
    (A : UArc m d) {a b} (ha : a ∈ A.I) (hb : b ∈ A.I) (hab : a ≤ b)
    {δ : Ul ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Icc a b, ∃ S, USep (A.q t) δ S ∧
      un (A.q b - A.q a) ≼₀ δ + (b-a) * un (m.uc S (A.v t)) := by
  obtain ⟨i, hi⟩ := Ul.exists_un_at (A.q b - A.q a)
  rw [hi, sub_at]
  obtain ⟨t, ht, S, hs, h⟩ := moveIn A ha hb hab hδ (Finset.mem_univ i) 0
  rw [smul_zero, sub_zero, sub_zero] at h
  exact ⟨t, ht, S, ⟨hs.1, fun j hj k => hs.2.2 j hj k (Finset.mem_univ _)⟩, h⟩

end Move

/-!
## First fast split by a cluster score

A real-variables extraction argument. We control cluster velocities by maximizing a
score over clusters at each time. The contenders have to be adequately separated, so
their acceleration is small. Moreover there is a projected velocity gap
between separated subclusters inside and outside the winner.
This makes a small arctan correction to the score have negative left derivative, beating the
gain from accelerations! The correction uses proxies, so this calculation
is oblivious to internal activity and fast switching.

Consequently, at the first high score the winner had to *just now* enter contention. We
get a pair of particles at a controlled gap. Further, if they are part of a nice site layout
(clear neighborhoods around both, and spectators far away), their sites are separating
with a velocity gap. See `first_fast`. In the last part of the file we'll combine this with
energy and the exclusion of a third short mode.
-/

section Score

open Filter Finset
open scoped Topology RealInnerProductSpace

open Classical

variable {ι : Type} {d : ℕ}

def Collar (δ : ℝ) (q : Config ι d) (i : ι) (t : Finset ι) : Prop :=
  i ∈ t ∧ (∀ k ∈ t, ‖q i - q k‖ < δ/16) ∧ (∀ k ∉ t, δ/16 < ‖q i - q k‖)

def Patch (δ : ℝ) (q : Config ι d) (i : ι) (t u : Finset ι) : Prop :=
  Collar δ q i t ∧ ∀ k ∈ t, ∀ l ∉ t, l ∉ u → δ ≤ ‖q k - q l‖

/-! ### The separation rule

At distance δ or greater we always allow the split. At distances <3δ/8 we never do.
In between, we impose an extra requirement where the neighborhoods (`Collar`) of both
particles are well-defined: we want their **centers** at distance at least δ/2. This is
closed, but also local: given such neighborhoods at the split, we'll know it's a crossing
(center distance approaching δ/2 from below, possibly tangentially).
-/

def Ok (m : Mass ι) (δ : ℝ) (q : Config ι d) (i j : ι) : Prop :=
  3 * δ / 8 ≤ ‖q j - q i‖ ∧ ∀ t u, Collar δ q i t → Collar δ q j u →
    δ/2 ≤ ‖m.center u q - m.center t q‖

def Allows (m : Mass ι) (δ : ℝ) (q : Config ι d) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, Ok m δ q i j

variable {m : Mass ι} {δ : ℝ} {i j : ι} {s t u : Finset ι}

section
variable {q : Config ι d}

lemma Collar.unique (ht : Collar δ q i t) (hu : Collar δ q i u) : t = u :=
  Finset.ext fun k => ⟨
    fun h => by_contra fun hn => (ht.2.1 k h).not_gt (hu.2.2 k hn),
    fun h => by_contra fun hn => (hu.2.1 k h).not_gt (ht.2.2 k hn)⟩

lemma Collar.close (hm : m.Pos) (ht : Collar δ q i t) :
    ‖q i - m.center t q‖ ≤ δ/16 :=
  hm.norm_sub_center_le ⟨i, ht.1⟩ fun k hk => (ht.2.1 k hk).le

lemma err (hm : m.Pos) (hi : Collar δ q i t) (hj : Collar δ q j u) :
    |‖q j - q i‖ - ‖m.center u q - m.center t q‖| ≤ δ/8 := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  est -enrich [hi.close hm, hj.close hm]

lemma ok_far (hm : m.Pos) (hδ : 0 < δ) (h : 5 * δ / 8 ≤ ‖q j - q i‖) :
    Ok m δ q i j :=
  ⟨by est -enrich [hδ, h], fun _ _ hi hj => by est -enrich [err hm hi hj, h]⟩

lemma ok_collar (hm : m.Pos) (hi : Collar δ q i t) (hj : Collar δ q j u)
    (h : δ/2 ≤ ‖m.center u q - m.center t q‖) : Ok m δ q i j := by
  refine ⟨by est -enrich [err hm hi hj, h], fun t' u' hi' hj' => ?_⟩
  rwa [hi'.unique hi, hj'.unique hj]

lemma Allows.remove [DecidableEq ι] (hs : Allows m δ q s)
    (hm : m.Pos) (hδ : 0 < δ) (ht : SepIn q δ s t) :
    Allows m δ q (s \ t) := by
  intro i hi j hj
  obtain ⟨his, hit⟩ := mem_sdiff.mp hi
  by_cases hjt : j ∈ t
  · exact ok_far hm hδ (le_trans (by est [hδ]) (ht.2.2 j hjt i his hit))
  · exact hs i his j fun h => hj (mem_sdiff.mpr ⟨h, hjt⟩)

lemma Allows.add [Fintype ι] [DecidableEq ι] (hs : Allows m δ q s)
    (hm : m.Pos) (hδ : 0 < δ) (hu : SepIn q δ sᶜ u) :
    Allows m δ q (s ∪ u) := by
  intro i hi j hj
  have hjs : j ∉ s := fun h => hj (mem_union_left _ h)
  have hju : j ∉ u := fun h => hj (mem_union_right _ h)
  rcases mem_union.mp hi with his | hiu
  · exact hs i his j hjs
  · apply ok_far hm hδ
    rw [norm_sub_rev]
    exact le_trans (by est [hδ]) (hu.2.2 i hiu j (mem_compl.mpr hjs) hju)

end

variable [Fintype ι]

section
variable {X : Type} {l : Filter X} {Q : X → Config ι d} {q : Config ι d}

omit [Fintype ι] in
lemma tendsto_dist (hq : Tendsto Q l (𝓝 q)) (i j) :
    Tendsto (fun y => ‖Q y i - Q y j‖) l (𝓝 ‖q i - q j‖) :=
  ((tendsto_pi_nhds.mp hq i).sub (tendsto_pi_nhds.mp hq j)).norm

lemma Collar.persist (hc : Collar δ q i t) (hq : Tendsto Q l (𝓝 q)) :
    ∀ᶠ y in l, Collar δ (Q y) i t := by
  refine Eventually.and (Eventually.of_forall fun _ => hc.1) (Eventually.and ?_ ?_)
  · exact eventually_all.mpr fun k => eventually_all.mpr fun hk =>
      (tendsto_dist hq i k).eventually_lt tendsto_const_nhds (hc.2.1 k hk)
  · exact eventually_all.mpr fun k => eventually_all.mpr fun hk =>
      tendsto_const_nhds.eventually_lt (tendsto_dist hq i k) (hc.2.2 k hk)

lemma allows_limit (hq : Tendsto Q l (𝓝 q))
    (h : ∃ᶠ y in l, Allows m δ (Q y) s) : Allows m δ q s := by
  intro i hi j hj
  refine ⟨ge_of_tendsto_of_frequently (tendsto_dist hq j i)
    (h.mono fun _ hy => (hy i hi j hj).1), fun t u ht hu => ?_⟩
  have cv (s) : Tendsto (fun y => m.center s (Q y)) l (𝓝 (m.center s q)) :=
    ((m.center s).continuous.tendsto q).comp hq
  refine ge_of_tendsto_of_frequently ((cv u).sub (cv t)).norm (h.mp ?_)
  filter_upwards [ht.persist hq, hu.persist hq] with y hyt hyu hy
  exact (hy i hi j hj).2 t u hyt hyu

lemma allows_near (hm : m.Pos) (hδ : 0 < δ)
    (hq : Tendsto Q l (𝓝 q)) (hs : Sep q δ s) :
    ∀ᶠ y in l, Allows m δ (Q y) s := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun hi =>
    eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
  have h : 5 * δ / 8 < ‖q j - q i‖ := by
    rw [norm_sub_rev]
    exact lt_of_lt_of_le (by est [hδ]) (hs.2 i hi j hj)
  exact (tendsto_const_nhds.eventually_lt (tendsto_dist hq j i) h).mono
    fun _ hy => ok_far hm hδ hy.le

end

/-! ### Score estimates

With threshold speed v we use mass bonus v/4 and price v/2 in `gain`. Subtract a small
positive penalty (using arctans) to define `score`. Look for nonnegative score.

We work given `Strong`: a scalar inequality that is easy at hyperbolic speeds (δv²
large given the masses).
-/

def coeff (m : Mass ι) (v : ℝ) := v * m.minMass ^ 2 / 100

def Strong (m : Mass ι) (δ v : ℝ) : Prop :=
  ∀ r x g : ℝ, 3 * δ / 8 ≤ r → |x| ≤ r + 2 * (proxyConst m * δ) →
    v/4 * m.minMass ≤ g →
    (r ^ 2)⁻¹ ≤ coeff m v * (1 / (1 + (x/δ)^2) * (g/δ))

structure Setup (m : Mass ι) (δ v : ℝ) : Prop where
  pos : m.Pos
  total : m.total = 1
  dist : 0 < δ
  speed : 0 < v
  strong : Strong m δ v

section
variable (m : Mass ι) (D v : ℝ)

def fee (x : ℝ) := coeff m v * (Real.arctan x + 2)

def bill (s : Finset ι) (n : V d) (q : Config ι d) :=
  ∑ i ∈ s, ∑ j ∈ sᶜ, (m i * m j) * fee m v
    ((proxy m n q D s i - proxy m n q D sᶜ j) / D)

/-- Velocity gain with two corrections. The last (pure time) term is for strictness. -/
def score (s : Finset ι) (n : V d) (z : Phase ι d) (a : ℝ) :=
  gain m n z.2 (v/4) (v/2) s - bill m D v s n z.1 - fee m v a

end

variable {v a : ℝ} {n : V d} {z : Phase ι d}

lemma score_cont {X : Type} [TopologicalSpace X] {x : X}
    {N : X → V d} {Z : X → Phase ι d} {T : X → ℝ}
    (hn : ContinuousAt N x) (hz : ContinuousAt Z x) (ht : ContinuousAt T x) :
    ContinuousAt (fun y => score m δ v s (N y) (Z y) (T y)) x := by
  have cf : Continuous (fee m v) :=
    continuous_const.mul (Real.continuous_arctan.add continuous_const)
  unfold score gain
  refine ((continuousAt_const.mul ((continuous_pick hn hz.snd).sub
    continuousAt_const)).sub ?_).sub (cf.continuousAt.comp ht)
  unfold bill ContinuousAt
  refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
  exact tendsto_const_nhds.mul ((cf.tendsto _).comp
    (((continuous_proxy hn hz.fst hi).sub (continuous_proxy hn hz.fst hj)).div_const δ))

variable [Nonempty ι]

namespace Setup
variable (h : Setup m δ v)
include h

lemma coeff_pos : 0 < coeff m v := by
  unfold coeff
  est [h.speed, h.pos.minMass_pos]

lemma fee_mem (x) : fee m v x ∈ Set.Ioo 0 (4 * coeff m v) := by
  unfold fee
  constructor
  · est [Real.pi_le_four, Real.neg_pi_div_two_lt_arctan x, h.coeff_pos]
  · est [Real.pi_le_four, Real.arctan_lt_pi_div_two x, h.coeff_pos]

omit [Nonempty ι] in
lemma weight_le (s : Finset ι) : m.weight s ≤ 1 :=
  (h.pos.weight_le_total s).trans_eq h.total

lemma bill_mem (s : Finset ι) (n : V d) (q : Config ι d) :
    bill m δ v s n q ∈ Set.Icc 0 (4 * coeff m v) := by
  have pos (i j) : 0 ≤ m i * m j := (mul_pos (h.pos i) (h.pos j)).le
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (pos i j) (h.fee_mem _).1.le
  · calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, (m i * m j) * (4 * coeff m v) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h.fee_mem _).2.le (pos i j)
      _ = m.weight s * m.weight sᶜ * (4 * coeff m v) := by
        simp only [← sum_mul, ← mul_sum, Mass.weight]
      _ ≤ _ := mul_le_of_le_one_left (by est [h.coeff_pos])
        ((mul_le_of_le_one_left (h.pos.weight_nonneg _) (h.weight_le _)).trans (h.weight_le _))

lemma compare (s : Finset ι) (n : V d) (z : Phase ι d) (a : ℝ) :
    gain m n z.2 (v/4) (v/2) s - score m δ v s n z a ∈
      Set.Ioo 0 (v/4 * m.minMass ^ 2 / 2) := by
  obtain ⟨h1, h2⟩ := h.bill_mem s n z.1
  obtain ⟨h3, h4⟩ := h.fee_mem a
  have cp := h.coeff_pos
  unfold score
  constructor
  · est [h1, h3]
  · unfold coeff at h2 h4 cp
    est [h2, h4, cp]

lemma fast (hn : ‖n‖ ≤ 1) (hs : 0 ≤ score m δ v s n z a) :
    v/4 < ‖z.2‖ := by
  have e := hs.trans_lt (sub_pos.mp (h.compare s n z a).1)
  unfold gain pick at e
  have high := pos_of_mul_pos_right e (h.pos.weight_nonneg _)
  have pr : ⟪n, m.center s z.2⟫ ≤ ‖z.2‖ :=
    (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (h.pos.norm_center_le_norm _ _))
  est -enrich [high, pr, h.weight_le s, h.speed]

lemma high (hs : s.Nonempty) (hfast : v ≤ ‖m.center s z.2‖) (a : ℝ) :
    ∃ n : V d, ‖n‖ ≤ 1 ∧ 0 < score m δ v s n z a := by
  obtain ⟨n, hn, e⟩ := direction (m.center s z.2)
  refine ⟨n, hn, sub_lt_self_iff _ |>.mp ((h.compare s n z a).2.trans_le ?_)⟩
  unfold gain pick
  est -enrich [e, hfast, min_le_mass h.pos hs, h.pos.minMass_pos, h.weight_le s, h.speed]

end Setup

structure Winner (m : Mass ι) (δ v : ℝ) (s : Finset ι) (n : V d) (z : Phase ι d) (a : ℝ) :
    Prop extends Setup m δ v where
  unit : ‖n‖ ≤ 1
  allow : Allows m δ z.1 s
  wins : ∀ t, Allows m δ z.1 t → score m δ v t n z a ≤ score m δ v s n z a
  high : 0 ≤ score m δ v s n z a

lemma Winner.faster (w : Winner m δ v s n z a)
    (ht : SepIn z.1 δ s t) (hu : SepIn z.1 δ sᶜ u) :
    v/4 * m.minMass ≤ ⟪n, m.center t z.2⟫ - ⟪n, m.center u z.2⟫ := by
  have diff {r} (hr : Allows m δ z.1 r) :
      gain m n z.2 (v/4) (v/2) r - gain m n z.2 (v/4) (v/2) s ≤
        v/4 * m.minMass ^ 2 / 2 := by
    apply le_trans _ (w.compare r n z a).2.le
    exact sub_le_sub_left ((w.wins r hr).trans (sub_pos.mp (w.compare s n z a).1).le) _
  have hd : Disjoint s u := disjoint_right.mpr fun _ h => mem_compl.mp (hu.2.1 h)
  exact gap w.pos (by est [w.speed]) ht.1 hu.1 ht.2.1 hd
    (diff (w.allow.remove w.pos w.dist ht)) (diff (w.allow.add w.pos w.dist hu))

/-! ### Slope

The velocity gap forces the corrected score of the winner to have strictly negative
left derivative. `Pays` packages lower bounds for derivatives of corrections.
-/

def Pays (x : ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ d, HasDerivWithinAt f d (Set.Iio x) x ∧ c ≤ d

lemma Pays.sum {α : Type} {x : ℝ} {s : Finset α} {f : α → ℝ → ℝ} {c : α → ℝ}
    (h : ∀ i ∈ s, Pays x (f i) (c i)) :
    Pays x (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, c i) := by
  unfold Pays at *
  choose! d hd he using h
  exact ⟨_, HasDerivWithinAt.fun_sum hd, sum_le_sum he⟩

lemma Pays.mul {x c w : ℝ} {f : ℝ → ℝ} (h : Pays x f c) (hw : 0 ≤ w) :
    Pays x (fun y => w * f y) (w * c) :=
  let ⟨_, hd, he⟩ := h
  ⟨_, hd.const_mul _, mul_le_mul_of_nonneg_left he hw⟩

def ODE (m : Mass ι) (Z : ℝ → Phase ι d) (a : ℝ) : Prop :=
  HasDerivAt Z ((m.vf d).vec (Z a)) a

variable {Z : ℝ → Phase ι d}

namespace Winner
variable (w : Winner m δ v s n (Z a) a)
include w

lemma pair_pays (hd : ODE m Z a) (hi : i ∈ s) (hj : j ∈ sᶜ) :
    Pays a (fun y => fee m v
      ((proxy m n (Z y).1 δ s i - proxy m n (Z y).1 δ sᶜ j) / δ))
      ⟪n, grav ((Z a).1 j - (Z a).1 i)⟫ := by
  have dq : HasDerivAt (fun y => (Z y).1) (Z a).2 a := hd.fst
  obtain ⟨t, ht, dt⟩ := deriv_proxy w.pos w.dist w.unit hi dq
  obtain ⟨u, hu, du⟩ := deriv_proxy w.pos w.dist w.unit hj dq
  have r := (w.allow i hi j (mem_compl.mp hj)).1
  refine ⟨_, (((dt.sub du).div_const δ).arctan.add_const 2).const_mul _, ?_⟩
  apply le_trans _ (w.strong _ _ _ r _ (w.faster ht hu))
  · rw [← norm_grav]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) w.unit)
  · simp only [Pi.sub_apply]
    est -enrich [
      proj_gap_bound w.unit ((Z a).1 j) ((Z a).1 i),
      proxy_near (n := n) (q := (Z a).1) w.pos w.dist hi,
      proxy_near (n := n) (q := (Z a).1) w.pos w.dist hj]

lemma bill_pays (hd : ODE m Z a) :
    Pays a (fun y => bill m δ v s n (Z y).1)
      (m.weight s * ⟪n, m.center s (m.accel (Z a).1)⟫) := by
  rw [← real_inner_smul_right, w.pos.smul_center_accel]
  simp only [Mass.cForce, inner_sum, real_inner_smul_right]
  unfold bill
  exact Pays.sum fun i hi => Pays.sum fun j hj =>
    (w.pair_pays hd hi hj).mul (mul_pos (w.pos i) (w.pos j)).le

lemma left (hd : ODE m Z a) :
    ∀ᶠ y in 𝓝[<] a, 0 < score m δ v s n (Z y) y := by
  obtain ⟨_, dbill, hb⟩ := w.bill_pays hd
  have dv : HasDerivAt (fun y => (Z y).2) (m.accel (Z a).1) a := hd.snd
  have dg : HasDerivAt (fun y => gain m n (Z y).2 (v/4) (v/2) s)
      (m.weight s * ⟪n, m.center s (m.accel (Z a).1)⟫) a :=
    ((deriv_pick dv).sub_const _).const_mul _
  obtain ⟨d, hd, hp⟩ : ∃ d, HasDerivAt (fee m v) d a ∧ 0 < d := by
    refine ⟨_, ((Real.hasDerivAt_arctan a).add_const 2).const_mul _, mul_pos w.coeff_pos ?_⟩
    est [sq_nonneg a]
  have ds := (dg.hasDerivWithinAt.sub dbill).sub hd.hasDerivWithinAt
  exact (left_gt ds (sub_neg.mpr ((sub_nonpos.mpr hb).trans_lt hp))).mono
    fun _ hy => lt_of_le_of_lt w.high hy

end Winner

/-! ### First time with a nonnegative score -/

variable {lo hi : ℝ}

structure First (m : Mass ι) (δ v lo hi : ℝ) (Z : ℝ → Phase ι d)
    (a : ℝ) (s : Finset ι) (n : V d) : Prop extends Winner m δ v s n (Z a) a where
  mem : a ∈ Set.Icc lo hi
  ode : ∀ t ∈ Set.Icc lo hi, ODE m Z t
  strict : lo < a
  before {t : ℝ} {n : V d} {s} :
    lo ≤ t → t < a → ‖n‖ ≤ 1 → Allows m δ (Z t).1 s → score m δ v s n (Z t) t < 0

lemma Setup.first (h : Setup m δ v)
    (hd : ∀ t ∈ Set.Icc lo hi, ODE m Z t)
    (hi' : ‖(Z lo).2‖ ≤ v/4)
    (hw : ∃ t ∈ Set.Icc lo hi, ∃ s, Sep (Z t).1 δ s ∧ v ≤ ‖m.center s (Z t).2‖) :
    ∃ a s n, First m δ v lo hi Z a s n := by
  let D := Set.Icc lo hi ×ˢ Metric.closedBall (0 : V d) 1
  have mem (t n) : (t, n) ∈ D ↔ t ∈ Set.Icc lo hi ∧ ‖n‖ ≤ 1 := by
    simp only [D, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
  have hc : IsCompact D := isCompact_Icc.prod (isCompact_closedBall _ _)
  let S := {p ∈ D | ∃ s, Allows m δ (Z p.1).1 s ∧ 0 ≤ score m δ v s p.2 (Z p.1) p.1}
  have cs : IsClosed S := by
    rw [isClosed_iff_frequently]
    intro p hp
    have pd := isClosed_iff_frequently.mp hc.isClosed p (hp.mono fun _ hy => hy.1)
    have c : ContinuousAt (fun y : ℝ × V d => Z y.1) p :=
      (hd _ pd.1).continuousAt.comp continuousAt_fst
    obtain ⟨s, hs⟩ := frequently_exists.mp (hp.mono fun _ hy => hy.2)
    exact ⟨pd, s, allows_limit c.fst (hs.mono fun _ hy => hy.1),
      ge_of_tendsto_of_frequently (score_cont continuousAt_snd c continuousAt_fst).tendsto
        (hs.mono fun _ hy => hy.2)⟩
  have ne : S.Nonempty := by
    obtain ⟨t, ht, s, hs, hfast⟩ := hw
    obtain ⟨n, hn, hp⟩ := h.high hs.1 hfast t
    exact ⟨(t, n), (mem _ _).mpr ⟨ht, hn⟩, s,
      mem_of_mem_nhds (allows_near h.pos h.dist tendsto_id hs), hp.le⟩
  obtain ⟨⟨a, n⟩, ⟨had, s, hs, hp⟩, hmin⟩ :=
    (hc.of_isClosed_subset cs (fun _ hp => hp.1)).exists_isMinOn ne continuous_fst.continuousOn
  obtain ⟨ha, hn⟩ := (mem _ _).mp had
  let allowed := {s // Allows m δ (Z a).1 s}
  have : Nonempty allowed := ⟨⟨s, hs⟩⟩
  obtain ⟨⟨s', hs'⟩, hmax⟩ := Finite.exists_max fun s : allowed => score m δ v s n (Z a) a
  refine ⟨a, s', n, ⟨h, hn, hs', fun t ht => hmax ⟨t, ht⟩, hp.trans (hmax ⟨s, hs⟩)⟩,
    ha, hd, ?_, ?_⟩
  · have big : v/4 < ‖(Z a).2‖ := h.fast hn hp
    exact ha.1.lt_of_ne fun e => hi'.not_gt (e ▸ big)
  · intro t n' r ht hta hn' hr
    exact lt_of_not_ge fun hhigh => hta.not_ge (show (a, n).1 ≤ (t, n').1 from
      hmin ⟨(mem _ _).mpr ⟨⟨ht, hta.le.trans ha.2⟩, hn'⟩, r, hr, hhigh⟩)

namespace First
variable (f : First m δ v lo hi Z a s n)
include f

lemma earlier {x : ℝ} (hx : x ∈ Set.Icc lo a) (ht : Sep (Z x).1 δ t) :
    ‖m.center t (Z x).2‖ < v := by
  by_contra! hfast
  obtain ⟨n', hn', h⟩ := f.toSetup.high ht.1 hfast x
  have c := (f.ode _ ⟨hx.1, hx.2.trans f.mem.2⟩).continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, Allows m δ (Z y).1 t ∧ 0 < score m δ v t n' (Z y) y :=
    (allows_near f.pos f.dist c.fst.tendsto ht).and
      ((score_cont continuousAt_const c continuousAt_id).eventually (lt_mem_nhds h))
  rcases hx.2.eq_or_lt with rfl | hxa
  · obtain ⟨y, ⟨h1, h2⟩, hlo, hhi⟩ :=
      ((hnear.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT f.strict)).exists
    exact h2.not_gt (f.before hlo.le hhi hn' h1)
  · exact h.not_gt (f.before hx.1 hxa hn' hnear.self_of_nhds.1)

lemma boundary :
    ∃ i ∈ s, ∃ j ∉ s, ∃ᶠ y in 𝓝[<] a, ¬ Ok m δ (Z y).1 i j := by
  by_contra! hh
  have hnear : ∀ᶠ y in 𝓝[<] a, Allows m δ (Z y).1 s :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      eventually_all.mpr fun j => eventually_all.mpr fun hj =>
        hh i hi j hj
  obtain ⟨y, ⟨h1, h2⟩, hlo, hhi⟩ :=
    ((hnear.and (f.left (f.ode _ f.mem))).and (Ioo_mem_nhdsLT f.strict)).exists
  exact h2.not_gt (f.before hlo.le hhi f.unit h1)

lemma patch_speed (hi : i ∈ s) (hj : j ∉ s)
    (ht : Patch δ (Z a).1 i t u) (hu : Patch δ (Z a).1 j u t) :
    v/4 * m.minMass ≤ ‖m.center u (Z a).2 - m.center t (Z a).2‖ := by
  have small : δ/16 ≤ 3 * δ / 8 := by est [f.dist]
  have st : t ⊆ s := fun k hk => by_contra fun hn => by
    have w := (f.allow i hi k hn).1
    rw [norm_sub_rev] at w
    exact (ht.1.2.1 k hk).not_ge (small.trans w)
  have su : u ⊆ sᶜ := fun k hk => mem_compl.mpr fun h =>
    (hu.1.2.1 k hk).not_ge (small.trans (f.allow k h j hj).1)
  rw [norm_sub_rev]
  refine le_trans (f.faster (t := t) (u := u) ?_ ?_)
    ((le_abs_self _).trans (proj_gap_bound f.unit _ _))
  · exact ⟨⟨i, ht.1.1⟩, st, fun k hk l hl hn =>
      ht.2 k hk l hn fun h => mem_compl.mp (su h) hl⟩
  · exact ⟨⟨j, hu.1.1⟩, su, fun k hk l hl hn =>
      hu.2 k hk l hn fun h => mem_compl.mp hl (st h)⟩

omit [Nonempty ι] in
lemma radial (hi : i ∈ s) (hj : j ∉ s)
    (hb : ∃ᶠ y in 𝓝[<] a, ¬ Ok m δ (Z y).1 i j)
    (ht : Collar δ (Z a).1 i t) (hu : Collar δ (Z a).1 j u) :
    let x := m.center u (Z a).1 - m.center t (Z a).1
    let z := m.center u (Z a).2 - m.center t (Z a).2
    ‖x‖ = δ/2 ∧ 0 ≤ ⟪x, z⟫ := by
  intro x z
  have lo := (f.allow i hi j hj).2 t u ht hu
  have hd : HasDerivAt (fun y => (Z y).1) (Z a).2 a := (f.ode _ f.mem).fst
  let X y := m.center u (Z y).1 - m.center t (Z y).1
  have dx : HasDerivAt X z a :=
    (m.center u - m.center t).hasFDerivAt.comp_hasDerivAt a hd
  have freq : ∃ᶠ y in 𝓝[<] a, ‖X y‖ ≤ δ/2 := by
    apply hb.mp
    have ct := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio a))
    filter_upwards [ht.persist ct, hu.persist ct] with y hyt hyu hy
    exact (lt_of_not_ge fun h => hy (ok_collar f.pos hyt hyu h)).le
  refine ⟨le_antisymm (le_of_tendsto_of_frequently
    (dx.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) freq) lo, ?_⟩
  by_contra! hn
  obtain ⟨y, hy, hgt⟩ := (freq.and_eventually
    (left_gt dx.norm_sq.hasDerivWithinAt (mul_neg_of_pos_of_neg zero_lt_two hn))).exists
  exact hgt.not_ge (pow_le_pow_left₀ (norm_nonneg _) (hy.trans lo) _)

end First

/-- Extract the first fast cluster split. `δ` is the separation scale and `v` a speed
threshold large compared with the escape speed there (more precisely, we need `Strong`).
Assume the speeds start small and some δ-separated cluster reaches speed v.

Get a time `a` where the speed is already substantial, but *up through that time*
δ-separated clusters are still slow. At a we have a pair i, j at distance comparable to
δ. Furthermore, if they have clear neighborhoods t, u and all other particles are far
from these (`Patch`), then the centers of t and u have substantial relative speed,
with nonnegative radial component. -/
theorem first_fast
    (hm : m.Pos) (ht : m.total = 1)
    (hδ : 0 < δ) (hv : 0 < v) (hs : Strong m δ v)
    (hd : ∀ t ∈ Set.Icc lo hi, HasDerivAt Z ((m.vf d).vec (Z t)) t)
    (hinit : ‖(Z lo).2‖ ≤ v/4)
    (hw : ∃ t ∈ Set.Icc lo hi, ∃ s, Sep (Z t).1 δ s ∧ v ≤ ‖m.center s (Z t).2‖) :
    ∃ a ∈ Set.Icc lo hi, ∃ i j,
      v/4 < ‖(Z a).2‖ ∧
      (∀ t ∈ Set.Icc lo a, ∀ s, Sep (Z t).1 δ s → ‖m.center s (Z t).2‖ < v) ∧
      ‖(Z a).1 j - (Z a).1 i‖ ∈ Set.Icc (3 * δ / 8) (5 * δ / 8) ∧
      ∀ t u, Patch δ (Z a).1 i t u → Patch δ (Z a).1 j u t →
        let x := m.center u (Z a).1 - m.center t (Z a).1
        let z := m.center u (Z a).2 - m.center t (Z a).2
        v/4 * m.minMass ≤ ‖z‖ ∧ ‖x‖ = δ/2 ∧ 0 ≤ ⟪x, z⟫ := by
  obtain ⟨a, s, n, f⟩ := Setup.first ⟨hm, ht, hδ, hv, hs⟩ hd hinit hw
  obtain ⟨i, hi, j, hj, hb⟩ := f.boundary
  refine ⟨a, f.mem, i, j, f.fast f.unit f.high,
    fun _ hx _ ht => f.earlier hx ht, ⟨(f.allow i hi j hj).1, ?_⟩,
    fun _ _ ht hu => ⟨f.patch_speed hi hj ht hu, f.radial hi hj hb ht.1 hu.1⟩⟩
  have c := tendsto_dist (hd _ f.mem).continuousAt.fst.tendsto j i
  refine le_of_tendsto_of_frequently (c.mono_left nhdsWithin_le_nhds)
    (hb.mono fun _ hy => (lt_of_not_ge fun h => hy (ok_far hm hδ h)).le)

end Score

/-!
## Opening

Toward `launch`. Apply the first high score argument in rescaled units. Hyperbolicity
ensures the numerical inequality `Strong`. At the split the kinetic energy is large, so
there is a tiny pair by conservation. Additionally we have a particle pair (from that
argument) at distance comparable to the cutoff. With no third short mode this identifies
a sibling opening.
-/

open Ul Site
open scoped Gauge

section
variable [World]
variable {ι κ : Type} {m : Mass ι} {d : ℕ}
variable {X : Ul (Config ι d)} {δ : Ul ℝ}

@[ultra] def UPatch (δ : Ul ℝ) (X : Ul (Config ι d)) (p : ι) (t u : Finset ι) : Prop :=
  (p ∈ t ∧ (∀ k ∈ t, un (X.at p - X.at k) < δ/16) ∧
    (∀ k ∉ t, δ/16 < un (X.at p - X.at k))) ∧
  ∀ k ∈ t, ∀ l ∉ t, l ∉ u → δ ≤ un (X.at k - X.at l)

variable {s : Sites m κ} {i j : Site κ} {p r : ι}

lemma sib_est (hp : p ∈ s.part i) (hr : r ∈ s.part j) (hx : un (s.ux X) ≤ δ/64)
    (hd : un (X.at r - X.at p) ∈ Set.Icc (3 * δ / 8) (5 * δ / 8)) :
    un (s.uedge i j X) ∈ Set.Icc (5 * δ / 16) δ := by
  suffices ∀ x y z : Ul ℝ, x ≤ δ/64 → y ∈ Set.Icc (3 * δ / 8) (5 * δ / 8) →
      |y-z| ≤ 2*x → z ∈ Set.Icc (5 * δ / 16) δ by
    exact this _ _ _ hx hd (s.offset hp hr)
  transfer
  rintro x y z hx ⟨l, u⟩ e
  constructor <;> est [l, u, e, hx]

variable {g : Gauge (Ul ℝ)}

structure Layout (s : Sites m κ) (X : Ul (Config ι d)) (δ : Ul ℝ) (g : Gauge (Ul ℝ)) : Prop where
  pos : 0 < δ
  scale : δ ≼⟦g⟧ 1
  tiny : un (s.ux X) ≺₀ δ
  edge : 5 * δ / 16 ≤ un (s.uedge A B X)
  far ⦃i j : Site κ⦄ : i.root ≠ j.root → 1 ≺⟦g⟧ un (s.uedge i j X)

lemma layout (s : Sites m κ) (hδ : 0 < δ) (scale : δ ≼⟦g⟧ 1)
    (tiny : un (s.ux X) ≺₀ δ) (two : TwoModes m κ g X)
    (hd : un (X.at r - X.at p) ∈ Set.Icc (3 * δ / 8) (5 * δ / 8)) :
    ∃ s : Sites m κ, Layout s X δ g ∧ p ∈ s.part A ∧ r ∈ s.part B := by
  obtain ⟨i, hi⟩ := s.cover p
  obtain ⟨j, hj⟩ := s.cover r
  obtain ⟨l, u⟩ := sib_est hi hj (by trop [tiny, hδ]) hd
  have ne : i ≠ j := by
    rintro rfl
    rw [Sites.uedge, sub_self, un_zero] at l
    exact absurd l (by trop [hδ])
  obtain ⟨e, rfl, rfl⟩ := Sites.permAB ne
  refine ⟨s.rename e, ⟨hδ, scale, tiny, l, ?_⟩, hi, hj⟩
  exact two (s.rename e) (show un (s.ux X) ≼⟦g⟧ 1 by trop [tiny, scale])
    (show un (s.uedge (e A) (e B) X) ≼⟦g⟧ 1 by trop [u, scale])

namespace Layout
variable (h : Layout s X δ g)
include h

lemma edges (ne : i ≠ j) : 5 * δ / 16 ≤ un (s.uedge i j X) := by
  by_cases hr : i.root = j.root
  · rw [s.un_sib X ne hr]; exact h.edge
  · trop [h.scale, h.far hr]

lemma sep (i) : USep X (δ/4) (s.part i) := by
  refine ⟨s.nonempty i, fun p hp r hr => ?_⟩
  obtain ⟨j, hj⟩ := s.cover r
  have ne : j ≠ i := fun e => hr (e ▸ hj)
  have small : un (s.ux X) ≤ δ/64 := by trop [h.tiny, h.pos]
  transfer [small, h.edges ne, s.offset (q := X) hj hp]
  intro a b c
  est -enrich [a, b, c]

lemma close (hp : p ∈ s.part i) (hr : r ∈ s.part i) :
    un (X.at p - X.at r) < δ/16 := by
  have e := s.offset (q := X) hr hp
  rw [Sites.uedge, sub_self, un_zero, sub_zero] at e
  trop [e, h.tiny, h.pos]

lemma cross (hp : p ∈ s.part i) (hr : r ∈ s.part j)
    (hr' : i.root ≠ j.root) :
    δ ≤ un (X.at p - X.at r) := by
  have f := h.far hr'
  refine le_trans ?_ (s.edge_lower hp hr ?_)
  · trop [f, h.scale, h.pos]
  · trop [f, h.scale, h.pos, h.tiny]

lemma sep_out (k) : USep X δ (s.part (out k)) := by
  refine ⟨s.nonempty _, fun p hp r hr => ?_⟩
  obtain ⟨j, hj⟩ := s.cover r
  have ne : out k ≠ j := fun e => hr (e ▸ hj)
  apply h.cross hp hj
  intro h
  rcases Sites.sib_cases ne h with e | e
  · exact out_ne_A e.1
  · exact out_ne_B e.1

lemma patch (hp : p ∈ s.part i) (e : i = A ∧ j = B ∨ i = B ∧ j = A) :
    UPatch δ X p (s.part i) (s.part j) := by
  refine ⟨⟨hp, fun _ hr => h.close hp hr, fun r hr =>
    lt_of_lt_of_le (by trop [h.pos]) ((h.sep i).2 p hp r hr)⟩,
    fun k hk l hl hl' => ?_⟩
  obtain ⟨w, hw⟩ := s.cover l
  have ne : i ≠ w := fun e => hl (e ▸ hw)
  have ne' : w ≠ j := fun e => hl' (e ▸ hw)
  apply h.cross hk hw
  intro h
  rcases Sites.sib_cases ne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne' ((e.resolve_right (fun h => A_ne_B h.1)).2).symm
  · exact ne' ((e.resolve_left (fun h => B_ne_A h.1)).2).symm

end Layout

end

/-- The launch conclusions.

We can ensure the speed bound on `δ`-separated clusters even **at** launch, since we work
with smaller separations internally. The new siblings see a (weakly) outward relative velocity
at least as large in order as the threshold speed (but possibly much larger). -/
public structure Launch [World] {ι κ : Type} [Fintype ι] {d : ℕ} {m : Mass ι}
    (g : Gauge (Ul ℝ)) (A : UArc m d) (δ v : Ul ℝ) (s : Sites m κ) (a : Ul ℝ) : Prop where
  mem : a ∈ A.I
  earlier {t} (ht : t ∈ A.I) (hta : t ≤ a) {S} (hs : USep (A.q t) δ S) :
    un (m.uc S (A.v t)) ≼₀ v
  opening : s.Opening g (A.q a) (A.v a)
  gap : un (s.uY (A.q a)) ≍₀ δ
  speed : v ≼₀ un (s.uY (A.v a))
  bounded (i) : un (s.upos i (A.v a)) ≼₀ 1
  rest (i) : un (s.upos (.out i) (A.v a)) ≼₀ v

/-- A fast δ-separated cluster from a slow start witnesses an opening, given a
coarse bound on cluster speeds and exclusion of a third short mode. We allow
an infinitesimal threshold speed, as long as it's hyperbolic at scale δ. -/
public theorem launch [World] {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}
    (ht : m.total = 1) (κ : Type) [Fintype κ]
    (card : Fintype.card ι = Fintype.card κ + 3)
    {g : Gauge (Ul ℝ)} (T : UArc m d) {δ v : Ul ℝ}
    (hδ : 0 < δ) (hv : 0 < v)
    (fast : 1 ≺₀ δ * v^2) (scale : δ ≼⟦g⟧ 1)
    (ini : un (T.v T.lo) ≺₀ v) (energy : T.energy ≺₀ v^2)
    (two : ∀ t ∈ T.I, TwoModes m κ g (T.q t))
    (cap : ∀ t ∈ T.I, ∀ S, USep (T.q t) (δ / 4) S → un (m.uc S (T.v t)) ≼₀ 1)
    (witness : ∃ t ∈ T.I, ∃ S, USep (T.q t) δ S ∧ v ≤ un (m.uc S (T.v t))) :
    ∃ s : Sites m κ, ∃ a, Launch g T δ v s a := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hm : 0 < std m.minMass := by transfer; exact T.pos.minMass_pos
  -- The scalar estimate in Strong. The correction sees distances within
  -- additive O(δ) and projected speed gaps of order v; easily pays for forces.
  have strong : ∀ r x z : Ul ℝ, 3 * δ / 8 ≤ r →
      |x| ≤ r + 2 * (std (proxyConst m) * δ) → v/4 * std m.minMass ≤ z →
      (r ^ 2)⁻¹ ≤ (v * std m.minMass ^ 2 / 100) * (1 / (1 + (x/δ)^2) * (z/δ)) := by
    intro r x z hr hx hz
    trop [fast, hv, hδ, hr, hx, hz, hm]
  have hinit : un (T.v T.lo) ≤ v/4 := by
    trop [ini, hv]
  obtain ⟨a, ha, p, r, big, earlier, dist, cell⟩ :
      ∃ a ∈ T.I, ∃ p r,
        v/4 < un (T.v a) ∧
        (∀ t ∈ Set.Icc T.lo a, ∀ s, USep (T.q t) δ s → un (m.uc s (T.v t)) < v) ∧
        un ((T.q a).at r - (T.q a).at p) ∈ Set.Icc (3 * δ / 8) (5 * δ / 8) ∧
        ∀ t u, UPatch δ (T.q a) p t u → UPatch δ (T.q a) r u t →
          let x := m.uc u (T.q a) - m.uc t (T.q a)
          let z := m.uc u (T.v a) - m.uc t (T.v a)
          v/4 * std m.minMass ≤ un z ∧ un x = δ/2 ∧ 0 ≤ inn x z := by
    transfer [hδ, hv, strong, @T.derivAt, hinit, witness]
    exact first_fast T.pos ht

  -- Use energy and put a sibling site layout at the split.
  obtain ⟨s, layout, hp, hr⟩ :
      ∃ s : Sites m κ, Layout s (T.q a) δ g ∧ p ∈ s.part A ∧ r ∈ s.part B := by
    obtain ⟨j, i, ne, e⟩ := exists_uminSep (T.q a)
    obtain ⟨s, rfl, rfl⟩ := Sites.exists_of_ne T.pos card ne.symm
    have tiny : uminSep (T.q a) ≺₀ δ := by
      trop [T.speed_bound ha, T.sep_pos ha, energy, fast, big, hv]
    exact layout s hδ scale (by rw [e] at tiny; exact tiny) (two a ha) dist
  obtain ⟨sgap, eq, rad⟩ :
      v/4 * std m.minMass ≤ un (s.uY (T.v a)) ∧
      un (s.uY (T.q a)) = δ/2 ∧ 0 ≤ inn (s.uY (T.q a)) (s.uY (T.v a)) :=
    cell _ _ (layout.patch hp (.inl ⟨rfl, rfl⟩)) (layout.patch hr (.inr ⟨rfl, rfl⟩))
  have bounded (i) : un (s.upos i (T.v a)) ≼₀ 1 := cap _ ha _ (layout.sep i)
  have speed : v ≼₀ un (s.uY (T.v a)) := by trop [sgap, hv, hm]
  have sb : un (s.uY (T.v a)) ≼₀ 1 := by
    unfold Sites.uY Sites.uedge
    trop [bounded A, bounded B]

  -- Collect launch properties.
  refine ⟨s, a, {
    mem := ha
    earlier := fun hx hxa _ hs => by trop [earlier _ ⟨hx.1, hxa⟩ _ hs]
    opening := {
      sep := by trop [eq, scale]
      speed := by trop [speed, sb, fast, scale]
      fast := by trop [speed, eq, fast]
      outward := rad
      binary := by trop [layout.tiny, eq]
      vel := fun i => by trop [bounded i]
      far := fun _ _ hn => layout.far hn
    }
    gap := by trop [eq]
    speed := speed
    bounded := bounded
    rest := fun i => ?_
  }⟩
  unfold Sites.upos
  trop [earlier _ ⟨ha.1, le_rfl⟩ _ (layout.sep_out i)]

end OAI.MathematicalPhysics.NewtonianGravity.One.Kinematic
