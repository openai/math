module

public import OAI.NumberTheory.HeckeWeil.AR.Axial

/-!
# Common metric geometry of WBT lattices

These spaces allow nonzero distance with zero gaps in both directions,
as may occur under ultralimits with loss of second moment.

Main consequences of sorting contraction:

* order closedness, monotone convergence;
* rectangle law (`dist_inf_sup`, `halfChord_sort`);
* monotonicity of interpolation (`chord_mono`);
* L¹/L² comparison (`d1_le`, `dist_sq_cap`) and hence
  strict length on the tight part;
* in cones, square norm valuation, pairing supermodular.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter
open scoped Topology unitInterval

section
variable {X : Type*} [WBT X] {x y z w : X}

lemma dist_sq_cut (x y z : X) :
    dist (x ⊓ z) (y ⊓ z) ^ 2 + dist (x ⊔ z) (y ⊔ z) ^ 2 ≤ dist x y ^ 2 := by
  simpa using dist_sq_sort x z y z

instance : SortMetric X where
  dist_sq_chain {x y z} hx hy := by
    simpa only [inf_of_le_left hx, sup_of_le_right hx, inf_of_le_right hy, sup_of_le_left hy]
      using dist_sq_cut x z y
  dist_inf_right_le x y z :=
    le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_cut x y z)) dist_nonneg
  dist_sup_right_le x y z :=
    le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_cut x y z)) dist_nonneg

instance : TopologicalLattice X := SortMetric.topo
instance : OrderClosedTopology X := SortMetric.closed
instance : SupConvergenceClass X := SortMetric.supConvergence
instance : InfConvergenceClass X := SortMetric.infConvergence

/-- Choice of joins and meets, if needed. -/
abbrev WBT.cond (X : Type*) [WBT X] : ConditionallyCompleteLattice X :=
  letI : Nonempty X := ⟨0⟩
  SortMetric.cond

lemma cross_nonneg (hx : x ≤ y) (hz : z ≤ w) : 0 ≤ cross x y z w := by
  have h := dist_sq_sort x y w z
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx,
    inf_eq_right.mpr hz, sup_eq_left.mpr hz] at h
  unfold OAI.NumberTheory.Transcendence.Schanuel.CAT.cross
  linarith

lemma pair_mono_diff (hx : x ≤ y) (hz : z ≤ w) :
    pair y z - pair x z ≤ pair y w - pair x w := by
  have h := cross_nonneg hx hz
  rw [cross_eq] at h
  linarith

lemma pair_mono_left (hx : x ≤ y) (hz : 0 ≤ z) : pair x z ≤ pair y z := by
  have h := pair_mono_diff hx hz
  simp only [pair_zero_right, sub_self, sub_nonneg] at h
  exact h

lemma pair_mono_right (hx : 0 ≤ x) (hy : y ≤ z) : pair x y ≤ pair x z := by
  rw [pair_comm, pair_comm x]
  exact pair_mono_left hy hx

lemma pair_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ pair x y := by
  simpa using pair_mono_left hx hy

lemma dist_inf_eq_sup (x y : X) : dist (x ⊓ y) x = dist y (x ⊔ y) := by
  apply le_antisymm
  · simpa using dist_inf_left_le x y (x ⊔ y)
  · simpa only [sup_eq_right.mpr (inf_le_right (a := x))] using dist_sup_right_le (x ⊓ y) x y

lemma dist_inf_eq_sup' (x y : X) : dist (x ⊓ y) y = dist x (x ⊔ y) := by
  rw [inf_comm, dist_inf_eq_sup, sup_comm]

/-- A pair and its sort form a rectangle (diagonals in the two orders).
We have equal opposite sides; squared diagonals at least sum of squared sides
(by sorting). So quadrilateral inequality must be exact. Use its proof by CN
to also get the common midpoint. -/
private lemma rectangle (x y : X) :
    dist x y ^ 2 = dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 ∧
    dist (x ⊓ y) (x ⊔ y) ^ 2 = dist x y ^ 2 ∧
    halfChord (x ⊓ y) (x ⊔ y) = halfChord x y := by
  have h := dist_sq_cut y x x
  rw [inf_comm, sup_comm, inf_idem, sup_idem, dist_comm (x ⊔ y), dist_comm y x] at h
  have h' := dist_sq_chain (show x ⊓ y ≤ x from inf_le_left)
    (show x ≤ x ⊔ y from le_sup_left)
  have p := half_cn x y (halfChord (x ⊓ y) (x ⊔ y))
  rw [dist_comm _ x, dist_comm _ y] at p
  have q := half_cn (x ⊓ y) (x ⊔ y) x
  have r := half_cn (x ⊓ y) (x ⊔ y) y
  rw [dist_comm x (x ⊓ y)] at q
  rw [dist_comm y (x ⊓ y), dist_inf_eq_sup', ← dist_inf_eq_sup] at r
  have n := sq_nonneg (dist (halfChord (x ⊓ y) (x ⊔ y)) (halfChord x y))
  refine ⟨?_, ?_, dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)⟩ <;> linarith

lemma dist_sq_rectangle (x y : X) :
    dist x y ^ 2 = dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 :=
  (rectangle x y).1

lemma dist_inf_sup (x y : X) : dist (x ⊓ y) (x ⊔ y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (rectangle x y).2.1

lemma halfChord_sort (x y : X) : halfChord (x ⊓ y) (x ⊔ y) = halfChord x y :=
  (rectangle x y).2.2

lemma d1_le (x y : X) : d1 x y ≤ Real.sqrt (rate X) * dist x y := by
  rw [d1_eq_sub, ← dist_inf_sup x y, dist_comm]
  exact (le_abs_self _).trans (abs_len_sub ..)

/-- Modularity even without strict length, via the metric. -/
instance : IsModularLattice X where
  sup_inf_le_assoc_of_le {x} y {z} hx := by
    let u := y ⊓ z
    let a := x ⊔ u
    let b := (x ⊔ y) ⊓ z
    have hu : u ≤ a := le_sup_right
    have ha : a ≤ b :=
      sup_le (le_inf le_sup_left hx) (inf_le_inf le_sup_right le_rfl)
    have ay : a ⊔ y = x ⊔ y := by simp [a, u, sup_assoc]
    have h : dist u b ≤ dist u a := calc
      _ ≤ dist y (x ⊔ y) := dist_inf_right_le ..
      _ = dist (u ⊔ y) (a ⊔ y) := by rw [ay, sup_eq_right.mpr (show u ≤ y from inf_le_left)]
      _ ≤ _ := dist_sup_right_le ..
    have e : a = b := by
      refine dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl)
      linarith [dist_sq_chain hu ha, pow_le_pow_left₀ dist_nonneg h 2]
    exact e.ge

/-! ## Chords -/

private lemma chord_eqn (x y : X) (t : I) :
    (1 - (t : ℝ)) * dist (chord x y t) x ^ 2 + t * dist (chord x y t) y ^ 2 =
    (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  rw [dist_chord_left, dist_chord_right]
  ring

/-- Ordered pairs remain ordered under interpolation — fixed locus of a contraction. -/
lemma chord_mono (hx : x ≤ z) (hy : y ≤ w) (t : I) :
    chord x y t ≤ chord z w t := by
  let a := chord x y t
  let b := chord z w t
  have h := dist_sq_sort a b x z
  have k := dist_sq_sort a b y w
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx] at h
  rw [inf_eq_left.mpr hy, sup_eq_right.mpr hy] at k
  have p := mul_le_mul_of_nonneg_left h (unitInterval.one_minus_nonneg t)
  have q := mul_le_mul_of_nonneg_left k (unitInterval.nonneg t)
  refine inf_eq_left.mp (dist_le_zero.mp (le_of_sq_le_sq ?_ le_rfl))
  linarith only [p, q, chord_eqn x y t, chord_eqn z w t,
    cn x y t (a ⊓ b), cn z w t (a ⊔ b), sq_nonneg (dist (a ⊔ b) (chord z w t))]

lemma geoconvex_Iic (x : X) : Geoconvex (Iic x) :=
  fun _ hy _ hz t => (chord_mono hy hz t).trans_eq (chord_same ..)

lemma geoconvex_Ici (x : X) : Geoconvex (Ici x) := by
  intro y hy z hz t
  change x ≤ _
  simpa using chord_mono hy hz t

lemma geoconvex_Icc (x y : X) : Geoconvex (Icc x y) :=
  fun _ hz _ hw t => ⟨geoconvex_Ici x hz.1 hw.1 t, geoconvex_Iic y hz.2 hw.2 t⟩

lemma projects_inf (x y : X) : Projects (Iic y) x (x ⊓ y) := by
  refine ⟨inf_le_right, ?_⟩
  intro z hz
  have h := dist_sq_cut x z y
  rw [inf_eq_left.mpr hz, sup_eq_right.mpr hz, dist_comm (x ⊔ y), ← dist_inf_eq_sup,
    dist_comm (x ⊓ y) x, add_comm] at h
  exact h

lemma projects_sup (x y : X) : Projects (Ici y) x (x ⊔ y) := by
  refine ⟨le_sup_right, ?_⟩
  intro z hz
  have h := dist_sq_cut x z y
  rw [inf_eq_right.mpr hz, sup_eq_left.mpr hz, dist_inf_eq_sup'] at h
  exact h

lemma InCap.chord {a b : ℝ} (hx : InCap a b x) (hy : InCap a b y) (t : I) :
    InCap a b (chord x y t) :=
  geoconvex_Icc _ _ hx hy t

lemma Capped.chord (hx : Capped x) (hy : Capped y) (t : I) :
    Capped (chord x y t) := by
  obtain ⟨_, _, h, k⟩ := hx.common hy
  exact (h.chord k t).capped

lemma dist_sq_le_of_le {s : ℝ} (h : x ≤ y) (hs : y ≤ shift x s) :
    dist x y ^ 2 ≤ s * (len y - len x) := by
  have p := dist_sq_chain h hs
  rw [dist_sq_shift_right, dist_sq_shift_right, dist_self, dist_comm y x] at p
  linarith

lemma dist_sq_cap {a b : ℝ} (hx : InCap a b x) (hy : InCap a b y) :
    dist x y ^ 2 ≤ (b - a) * d1 x y := by
  rw [d1_eq_sub, ← dist_inf_sup]
  exact dist_sq_le_of_le (inf_le_left.trans le_sup_left) ((hx.sup hy).le_shift (hx.inf hy))

/-! ## Tightness -/

lemma Capped.tight (h : Capped x) : Tight x := subset_closure h

@[simp] lemma tight_anchor (t : ℝ) : Tight (anchor t : X) :=
  (capped_anchor t).tight

@[simp] lemma tight_zero : Tight (0 : X) := capped_zero.tight

lemma isClosed_tight : IsClosed {x : X | Tight x} := isClosed_closure

lemma Tight.shift (hx : Tight x) (s : ℝ) : Tight (shift x s) := by
  refine map_mem_closure (f := fun x => AR.shift x s) (by fun_prop) hx ?_
  exact fun x h => Capped.shift h s

lemma Tight.inf (hx : Tight x) (hy : Tight y) : Tight (x ⊓ y) := by
  refine map_mem_closure₂ (f := (· ⊓ ·)) ?_ hx hy ?_
  · exact continuous_fst.inf continuous_snd
  · exact fun _ h _ k => Capped.inf h k

lemma Tight.sup (hx : Tight x) (hy : Tight y) : Tight (x ⊔ y) := by
  refine map_mem_closure₂ (f := (· ⊔ ·)) ?_ hx hy ?_
  · exact continuous_fst.sup continuous_snd
  · exact fun _ h _ k => Capped.sup h k

lemma geoconvex_capped : Geoconvex {x : X | Capped x} :=
  fun _ h _ k t => Capped.chord h k t

lemma geoconvex_tight : Geoconvex {x : X | Tight x} := geoconvex_capped.closure

lemma Tight.chord (hx : Tight x) (hy : Tight y) (t : I) : Tight (chord x y t) :=
  geoconvex_tight hx hy t

lemma Tight.of_between (hx : Tight x) (hz : Tight z) (h : x ≤ y) (k : y ≤ z) : Tight y := by
  have h' : Tight (x ⊔ y ⊓ z) := by
    refine map_mem_closure₂ (f := fun a b => a ⊔ y ⊓ b) ?_ hx hz ?_
    · exact continuous_fst.sup (continuous_const.inf continuous_snd)
    · intro a ha b hb
      exact Capped.of_between ha (Capped.sup ha hb) le_sup_left (sup_le_sup le_rfl inf_le_right)
  rwa [inf_eq_left.mpr k, sup_eq_right.mpr h] at h'

lemma dist_clip_le (x y : X) (a b : ℝ) :
    dist (clip x a b) (clip y a b) ≤ dist x y :=
  (dist_sup_right_le ..).trans (dist_inf_right_le ..)

@[fun_prop] lemma continuous_clip :
    Continuous (fun p : X × ℝ × ℝ => clip p.1 p.2.1 p.2.2) := by
  unfold clip
  fun_prop

lemma _root_.Filter.Tendsto.clip {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → ℝ} {h : ι → ℝ} {a : X} {b : ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun i => clip (f i) (g i) (h i)) l (𝓝 (clip a b c)) :=
  let hh := (continuous_clip.tendsto _).comp (hf.prodMk_nhds (hg.prodMk_nhds hh))
  hh

@[fun_prop] lemma _root_.Continuous.clip {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → ℝ} {h : ι → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun i => clip (f i) (g i) (h i)) :=
  let hh := continuous_clip.comp (hf.prodMk (hg.prodMk hh))
  hh

lemma Tight.tendsto_clip (hx : Tight x) :
    Tendsto (fun t => clip x (-t) t) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  filter_upwards [Capped.eventually hy] with t ht
  have d := dist_clip_le x y (-t) t
  rw [ht.clip_eq] at d
  linarith [dist_triangle_right (clip x (-t) t) x y]

lemma Tight.eq_of_d1 (hx : Tight x) (hy : Tight y) (h : d1 x y = 0) : x = y := by
  refine tendsto_nhds_unique hx.tendsto_clip (hy.tendsto_clip.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hab := (neg_nonpos.mpr ht).trans ht
  have g := dist_sq_cap (inCap_clip x hab) (inCap_clip y hab)
  have d : d1 (clip x (-t) t) (clip y (-t) t) = 0 :=
    le_antisymm ((d1_clip_le ..).trans_eq h) (d1_nonneg ..)
  rw [d, mul_zero] at g
  exact (dist_le_zero.mp (le_of_sq_le_sq (by simpa using g) le_rfl)).symm

lemma Tight.eq_of_len (hx : Tight x) (hy : Tight y) (h : x ≤ y) (k : len y ≤ len x) :
    x = y :=
  hx.eq_of_d1 hy ((d1_of_le h).trans (sub_eq_zero.mpr (k.antisymm (len_mono h))))

lemma Tight.le_of_gap (hx : Tight x) (hy : Tight y) (h : gap x y ≤ 0) : x ≤ y :=
  inf_eq_left.mp ((hx.inf hy).eq_of_len hx inf_le_left (sub_nonpos.mp h))

end

@[simp] lemma bt_tight {X : Type*} [BT X] (x : X) : Tight x := BT.tight x

instance {X : Type*} [BT X] : Strict X where
  strictMono_len := fun {x y} h =>
    lt_of_not_ge fun k => h.ne ((bt_tight x).eq_of_len (bt_tight y) h.le k)

/-! ## In a cone -/

section
variable {X : Type*} [WBTCone X] {s : ℝ} {x y z w : X}

def dilIso (hs : 0 < s) : X ≃o X where
  toFun := dil s
  invFun := dil s⁻¹
  left_inv := inv_dil_dil hs
  right_inv := dil_inv_dil hs
  map_rel_iff' := by
    intro x y
    exact ⟨fun h => by simpa [inv_dil_dil hs] using dil_mono s⁻¹ h,
      fun h => dil_mono s h⟩

lemma dil_le_dil_iff (hs : 0 < s) : dil s x ≤ dil s y ↔ x ≤ y :=
  (dilIso hs).le_iff_le

lemma dil_inf (s : ℝ) (x y : X) :
    dil s (x ⊓ y) = dil s x ⊓ dil s y := by
  rcases le_or_gt s 0 with h | h
  · simp [dil_nonpos h]
  · exact (dilIso h).map_inf ..

lemma dil_sup (s : ℝ) (x y : X) :
    dil s (x ⊔ y) = dil s x ⊔ dil s y := by
  rcases le_or_gt s 0 with h | h
  · simp [dil_nonpos h]
  · exact (dilIso h).map_sup ..

lemma dil_clip (hs : 0 ≤ s) (x : X) (a b : ℝ) :
    dil s (clip x a b) = clip (dil s x) (s * a) (s * b) := by
  simp [clip, dil_sup, dil_inf, dil_anchor hs]

lemma gap_dil (hs : 0 ≤ s) (x y : X) :
    gap (dil s x) (dil s y) = s * gap x y := by
  rw [gap_eq, gap_eq, ← dil_inf, len_dil hs, len_dil hs, mul_sub]

lemma d1_dil (hs : 0 ≤ s) (x y : X) :
    d1 (dil s x) (dil s y) = s * d1 x y := by
  simp [d1, gap_dil hs, mul_add]

lemma cadd_sort (x y : X) : cadd (x ⊓ y) (x ⊔ y) = cadd x y := by
  simp only [cadd, halfChord_sort]

lemma cadd_mono (hx : x ≤ z) (hy : y ≤ w) : cadd x y ≤ cadd z w :=
  dil_mono _ (chord_mono hx hy halfTime)

lemma InCap.dil {a b : ℝ} (hx : InCap a b x) (hs : 0 ≤ s) :
    InCap (s * a) (s * b) (dil s x) := by
  unfold InCap
  rw [← dil_anchor hs, ← dil_anchor hs]
  exact ⟨dil_mono s hx.1, dil_mono s hx.2⟩

lemma Capped.dil (hx : Capped x) (s : ℝ) : Capped (dil s x) := by
  rw [← dil_max_zero]
  obtain ⟨_, _, h⟩ := hx.cap
  exact (h.dil (le_max_right ..)).capped

lemma Tight.dil (hx : Tight x) (s : ℝ) : Tight (dil s x) := by
  refine map_mem_closure (f := AR.dil s) (by fun_prop) hx ?_
  exact fun _ h => Capped.dil h s

lemma Capped.cadd (hx : Capped x) (hy : Capped y) : Capped (cadd x y) :=
  (hx.chord hy halfTime).dil 2

lemma Tight.cadd (hx : Tight x) (hy : Tight y) : Tight (cadd x y) :=
  (hx.chord hy halfTime).dil 2

/-- Squared norm satisfies the valuation identity. Compare squared norms of
midpoints using the rectangle law. -/
lemma size_sq_sort (x y : X) :
    size (x ⊓ y) ^ 2 + size (x ⊔ y) ^ 2 = size x ^ 2 + size y ^ 2 := by
  have h : chord (x ⊓ y) (x ⊔ y) halfTime = chord x y halfTime := halfChord_sort x y
  have k := congrArg (fun z => size z ^ 2) h
  rw [size_sq_chord, size_sq_chord, coe_halfTime, dist_inf_sup] at k
  linarith

lemma pair_supermod (x y z : X) :
    pair x z + pair y z ≤ pair (x ⊓ y) z + pair (x ⊔ y) z := by
  have h := dist_sq_sort x y z z
  rw [inf_idem, sup_idem] at h
  unfold pair
  linarith [size_sq_sort x y]

lemma cadd_of_disjoint (h : x ⊓ y = 0) : cadd x y = x ⊔ y := by
  rw [← cadd_sort, h, zero_cadd]

lemma pair_of_disjoint (h : x ⊓ y = 0) : pair x y = 0 := by
  have p := size_sq_sort x y
  rw [h, size_zero, ← cadd_of_disjoint h, size_sq_cadd] at p
  linarith

end
end OAI.NumberTheory.HeckeWeil.AR
