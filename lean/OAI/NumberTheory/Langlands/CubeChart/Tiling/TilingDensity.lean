module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.Tiling
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Small charts, and Haar density recovered from them

Take a tiny chart cube with coordinate displacements distorted (relative to
multiplicative cube displacement) by at most r > 1. By covering and packing
it at any sufficiently small scale t (use midpoint grids in the coordinates)
we compare density at scale t to density at the chart scale, with ratio loss
at most r^(2d). Thus the density has a finite positive limit. We also use the
distortion estimates to build multi-resolution nets, in the next module.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.CubeChart.Tiling

open MeasureTheory.Langlands

variable {H : Type} {d : ℕ}

section Tiny

variable [Group H] (C : CubeChart H d)

/-- A region with accurate comparison of coordinates with group displacement. -/
structure Tiny (r R : ℝ) : Prop where
  factor : 1 < r
  pos : 0 < R
  exact {u} : ‖u‖ ≤ R/2 → C.coord (C.atPt u) = u
  toCube {x y} : x ∈ C.cube R → y ∈ C.cube R →
    ∀ {a}, r * ‖C.coord x - C.coord y‖ ≤ a/2 → y ∈ x • C.cube a
  ofCube {x} : x ∈ C.cube R →
    ∀ {a}, a ≤ R → ∀ {y}, y ∈ x • C.cube a →
      ‖C.coord x - C.coord y‖ ≤ r * a/2 ∧ C.atPt (C.coord y) = y

variable {C} {r R : ℝ} (τ : Tiny C r R)
include τ

lemma Tiny.rpos : 0 < r := zero_lt_one.trans τ.factor

lemma Tiny.bound {a} (ha : a ≤ R) {x} (hx : x ∈ C.cube a) :
    ‖C.coord x‖ ≤ a/2 := by
  obtain ⟨u,hu,rfl⟩ := hx
  rwa [τ.exact (le_trans hu (by linarith))]

lemma Tiny.disjoint {a} (ha : a ≤ R) {x y} (hx : x ∈ C.cube R) (hy : y ∈ C.cube R)
    (sep : r * a < ‖C.coord x - C.coord y‖) :
    Disjoint (x • C.cube a) (y • C.cube a) := by
  rw [disjoint_left]
  intro z h k
  have p := (τ.ofCube hx ha h).1
  have q := (τ.ofCube hy ha k).1
  rw [norm_sub_rev] at q
  have t := norm_add_le (C.coord x - C.coord z) (C.coord z - C.coord y)
  rw [sub_add_sub_cancel] at t
  linarith

omit τ in
lemma tiny [TopologicalSpace H] [IsTopologicalGroup H] (h : C.Local) (hr : 1 < r) :
    ∀ᶠ R in 𝓝[>] 0, Tiny C r R := by
  obtain ⟨δ,hδ,e⟩ := Metric.eventually_nhds_iff.mp h.exact
  have t : Tendsto (fun z : H × H => z.1⁻¹ * z.2) (𝓝 (1,1)) (𝓝 1) := by
    have : Continuous (fun z : H × H => z.1⁻¹ * z.2) := by fun_prop
    simpa using this.tendsto (1,1)
  have t' : Tendsto (fun z : H × H => z.1 * z.2) (𝓝 (1,1)) (𝓝 1) := by
    simpa using continuous_mul.tendsto ((1:H), (1:H))
  have p := (continuous_fst.tendsto _).prodMk_nhds t'
  have w : Tendsto (fun R : ℝ => (R,R)) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT hδ,
    w.eventually (h.near_prod_cube ((h.displacement r hr).and (t.eventually h.test))),
    w.eventually (h.near_prod_cube
      ((p.eventually (h.displacement r hr)).and (t'.eventually h.near)))]
    with R hR forward backward
  have ex {u} (hu : ‖u‖ ≤ R/2) : C.coord (C.atPt u) = u :=
    e (by rw [dist_zero_right]; linarith [hR.2])
  refine ⟨hr,hR.1,ex, ?_, ?_⟩
  · intro x y hx hy a ha
    obtain ⟨b,c⟩ := forward x hx y hy
    exact mem_smul_set_iff_inv_smul_mem.mpr (c a (b.1.trans ha))
  · intro x hx a ha y hy
    obtain ⟨_, ⟨u,hu,rfl⟩, rfl⟩ := mem_smul_set.mp hy
    have le := le_trans hu (show a/2 ≤ R/2 by linarith)
    obtain ⟨b,c⟩ := backward x hx _ (C.mem_cube le)
    refine ⟨b.2.trans ?_, c⟩
    rw [inv_mul_cancel_left,ex le,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (by linarith)

end Tiny

section Measure

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  {I : Type} [Fintype I] {A B : Set H} {ν : Measure H} [ν.IsHaarMeasure]

omit [BorelSpace H] in
lemma measure_cover (ν : Measure H) [ν.IsHaarMeasure] [AEMeasurableLeftTranslations ν] (hA : IsCompact A)
    (p : I → H) (cov : ∀ x ∈ B, ∃ i, x ∈ p i • A) :
    ν.real B ≤ Fintype.card I * ν.real A := by
  have k : IsCompact (⋃ i, p i • A) := isCompact_iUnion fun _ => hA.smul _
  have sub : B ⊆ ⋃ i, p i • A := fun x hx => mem_iUnion.mpr (cov x hx)
  refine (measureReal_mono sub k.measure_ne_top).trans ?_
  have := AEMeasurableLeftTranslations.invariant ν
  simpa [Measure.real, measure_smul] using
    measureReal_iUnion_fintype_le (μ := ν) (fun i => p i • A)

lemma measure_pack [T2Space H] (hA : IsCompact A) (hB : ν B ≠ ⊤)
    (p : I → H) (sub : ∀ i, p i • A ⊆ B)
    (disj : Pairwise fun i j => Disjoint (p i • A) (p j • A)) :
    Fintype.card I * ν.real A ≤ ν.real B := by
  have le := measureReal_mono (iUnion_subset sub) hB
  rw [measureReal_iUnion_fintype disj (fun _ => (hA.smul _).measurableSet)
    (fun _ => (hA.smul _).measure_ne_top)] at le
  simpa [Measure.real,measure_smul] using le

end Measure

section Partition

-- Midpoint grid of step b in a cube of side k*b.

private def mid (b : ℝ) {k : ℕ} (i : Fin k) : ℝ :=
  - (k * b)/2 + i.val * b + b/2

private lemma mid_cover {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : |x| ≤ k*b/2) : ∃ i : Fin k, |mid b i - x| ≤ b/2 := by
  rw [abs_le] at hx
  rcases hx.2.eq_or_lt with rfl|lt
  · refine ⟨⟨k-1, by omega⟩, ?_⟩
    simp only [mid,Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one,abs_le]
    constructor <;> linarith
  let t := (x + k*b/2) / b
  have t0 : 0 ≤ t := div_nonneg (by linarith) hb.le
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt t0).mpr ((div_lt_iff₀ hb).mpr (by linarith))⟩,?_⟩
  have l := (le_div_iff₀ hb).mp (Nat.floor_le t0)
  have u := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one t)
  simp only [mid,abs_le]
  constructor <;> linarith

private def cubature (b : ℝ) {k : ℕ} (i : Fin d → Fin k) : Fin d → ℝ :=
  fun a => mid b (i a)

variable {R b : ℝ} {k : ℕ} (hk : 0 < k) (hb : 0 < b) (hR : k * b = R)

include hb in
private lemma mid_sep {i j : Fin k} (h : i ≠ j) : b ≤ |mid b i - mid b j| := by
  wlog lt : j < i generalizing i j
  · rw [abs_sub_comm]
    exact this h.symm (lt_or_gt_of_ne h |>.resolve_right lt)
  have s : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast lt
  apply le_trans _ (le_abs_self _)
  unfold mid
  linarith [mul_le_mul_of_nonneg_right s hb.le]

include hb in
private lemma cubature_sep {i j : Fin d → Fin k} (h : i ≠ j) :
    b ≤ ‖cubature b i - cubature b j‖ := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  apply le_trans _ (norm_le_pi_norm _ a)
  exact mid_sep hb ha

include hk hb hR

private lemma cubature_cover (u : Fin d → ℝ) (hu : ‖u‖ ≤ R/2) :
    ∃ i : Fin d → Fin k, ‖cubature b i - u‖ ≤ b/2 := by
  subst R
  choose i hi using fun a => mid_cover hb hk (x := u a) ((norm_le_pi_norm _ a).trans hu)
  exact ⟨i,(pi_norm_le_iff_of_nonneg (by positivity)).mpr hi⟩

private lemma cubature_bound (i : Fin d → Fin k) : ‖cubature b i‖ ≤ R/2 - b/2 := by
  subst R
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  refine (pi_norm_le_iff_of_nonneg (by linarith [mul_le_mul_of_nonneg_right k1 hb.le])).mpr ?_
  intro a
  have s : ((i a).val : ℝ) + 1 ≤ k := by exact_mod_cast (i a).isLt
  simp only [cubature,mid,Real.norm_eq_abs,abs_le]
  constructor
  · linarith [show 0 ≤ ((i a).val : ℝ)*b by positivity]
  · linarith [mul_le_mul_of_nonneg_right s hb.le]

end Partition

section Compare

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H]
  {C : CubeChart H d} (ν : Measure H) [ν.IsHaarMeasure]
  {R r : ℝ} (τ : Tiny C r R)
  {a b : ℝ} {k : ℕ} (hk : 0 < k) (hb : 0 < b) (hR : k * b = R) (ka : IsCompact (C.cube a))

include τ hk hb hR ka

private lemma density_cover [AEMeasurableLeftTranslations ν] (ha : r*b ≤ a) :
    ν.real (C.cube R) ≤ (k : ℝ)^d * ν.real (C.cube a) := by
  rw [show (k : ℝ)^d = ↑(Fintype.card (Fin d → Fin k)) by simp]
  apply measure_cover ν ka (fun i => C.atPt (cubature b i))
  intro x hx
  obtain ⟨i,hi⟩ := cubature_cover hk hb hR _ (τ.bound le_rfl hx)
  have bd : ‖cubature b i‖ ≤ R/2 := by linarith [cubature_bound hk hb hR i]
  refine ⟨i,τ.toCube (C.mem_cube bd) hx ?_⟩
  rw [τ.exact bd]
  linarith [mul_le_mul_of_nonneg_left hi τ.rpos.le]

private lemma density_pack [T2Space H] [BorelSpace H] (kR : IsCompact (C.cube R))
    (ha : a ≤ R) (small : r*a < b) :
    (k : ℝ)^d * ν.real (C.cube a) ≤ ν.real (C.cube R) := by
  have bd (i : Fin d → Fin k) : ‖cubature b i‖ ≤ R/2 := by
    linarith [cubature_bound hk hb hR i]
  rw [show (k : ℝ)^d = ↑(Fintype.card (Fin d → Fin k)) by simp]
  apply measure_pack ka kR.measure_ne_top (fun i => C.atPt (cubature b i))
  · intro i x hx
    obtain ⟨disp,e⟩ := τ.ofCube (C.mem_cube (bd i)) ha hx
    rw [τ.exact (bd i),norm_sub_rev] at disp
    refine ⟨_,show ‖C.coord x‖ ≤ R/2 from ?_,e⟩
    linarith [cubature_bound hk hb hR i, norm_sub_norm_le (C.coord x) (cubature b i)]
  · intro i j h
    apply τ.disjoint ha (C.mem_cube (bd i)) (C.mem_cube (bd j))
    rw [τ.exact (bd i),τ.exact (bd j)]
    exact small.trans_le (cubature_sep hb h)

end Compare

section Density

private lemma mesh {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ k : ℕ, 0 < k ∧ x < k*a ∧ k*a < y := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy)] with a ha
  refine ⟨⌊x/a⌋₊ + 1, by omega, ?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨(div_lt_iff₀ ha.1).mp (Nat.lt_floor_add_one _), by
    have l := (le_div_iff₀ ha.1).mp (Nat.floor_le (div_pos hx ha.1).le)
    linarith [ha.2]⟩

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
  {C : CubeChart H d} (h : C.Local) (ν : Measure H) [ν.IsHaarMeasure]
include h

private lemma sandwich {r : ℝ} (hr : 1 < r) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ν.real (C.cube a) / a^d ∈ Icc (v / (r^2)^d) (v * (r^2)^d) := by
  obtain ⟨R,τ,kR⟩ := ((tiny h hr).and
    (h.compact_cube.filter_mono nhdsWithin_le_nhds)).exists
  have rp := τ.rpos
  have hR := τ.pos
  have sq : r < r^2 := by nlinarith
  refine ⟨ν.real (C.cube R) / R^d, div_pos (ENNReal.toReal_pos
    (ν.measure_pos_of_mem_nhds (h.cube_mem_nhds hR)).ne'
    kR.measure_ne_top) (by positivity), ?_⟩
  filter_upwards [mesh (mul_pos rp hR) (mul_lt_mul_of_pos_right sq hR),
    mesh (div_pos hR (pow_pos rp 2)) (show R/r^2 < R/r by gcongr),
    h.compact_cube.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT hR]
    with a cov pack ka ⟨ha,ha'⟩
  constructor
  · obtain ⟨k,hk,lo,hi⟩ := cov
    have kp : 0 < (k : ℝ) := by positivity
    have c := density_cover ν τ hk (div_pos hR kp) (by field_simp) ka
      (by rw [← mul_div_assoc, div_le_iff₀ kp,mul_comm a]; exact lo.le)
    rw [div_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ((k : ℝ)^d * ν.real (C.cube a)) * a^d := by gcongr
      _ = ν.real (C.cube a) * (k*a)^d := by ring
      _ ≤ ν.real (C.cube a) * (r^2*R)^d :=
        mul_le_mul_of_nonneg_left (by gcongr) measureReal_nonneg
      _ = _ := by ring
  · obtain ⟨k,hk,lo,hi⟩ := pack
    have kp : 0 < (k : ℝ) := by positivity
    rw [div_lt_iff₀ (pow_pos rp 2)] at lo
    rw [lt_div_iff₀ rp] at hi
    have c := density_pack ν τ hk (div_pos hR kp) (by field_simp) ka kR ha'.le
      ((lt_div_iff₀ kp).mpr (by linarith))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ν.real (C.cube a) * (k*a*r^2)^d :=
        mul_le_mul_of_nonneg_left (by gcongr) measureReal_nonneg
      _ = ((k : ℝ)^d * ν.real (C.cube a)) * (r^2)^d * a^d := by ring
      _ ≤ _ := by gcongr

theorem density :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun a => ν.real (C.cube a) / a^d) (𝓝[>] 0) (𝓝 c) := by
  let f := fun a => ν.real (C.cube a) / a^d
  have cmp (x y : ℝ) (hx : MapClusterPt x (𝓝[>] 0) f) (hy : MapClusterPt y (𝓝[>] 0) f) :
      x ≤ y := by
    have t := (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 1) (𝓝 1))
    have t' := (t.mono_left (nhdsWithin_le_nhds (s := Ioi 1)) |>.pow 2).pow d
    have t'' : Tendsto (fun r => y * (r^2)^d * (r^2)^d) (𝓝[>] (1:ℝ)) (𝓝 y) := by
      simpa using (t'.const_mul y).mul t'
    apply ge_of_tendsto t''
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨v,_,bounds⟩ := sandwich h ν (show 1 < r from hr)
    have rp : 0 < r := zero_lt_one.trans hr
    have lo := (isClosed_Icc.mem_of_mapClusterPt hy bounds).1
    exact (isClosed_Icc.mem_of_mapClusterPt hx bounds).2.trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp lo) (by positivity))
  obtain ⟨v,hv,bounds⟩ := sandwich h ν (show (1:ℝ) < 2 by norm_num)
  obtain ⟨c,hc,k⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently
    (f := f) bounds.frequently
  exact ⟨c, lt_of_lt_of_le (by positivity) hc.1,
    isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt bounds fun x _ hx =>
      le_antisymm (cmp x c hx k) (cmp c x k hx)⟩

end Density

end OAI.NumberTheory.Langlands.CubeChart.Tiling
