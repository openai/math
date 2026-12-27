module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Flake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Compass
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic Eisenstein series

We work with any finite label coefficients, in the sum
`∑ c(v) / (v z)^m`, m > 0. For m ≤ 2 require mean zero,
and use the flurry convention; the sum is holomorphic.
Here also the summability results used for `crystal` and `wintry`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open Set

/-- Real-row coordinate. -/
def chord (v : Row ℝ) (z : ℂ) := (v 0 : ℂ) * z + v 1

@[simp] lemma chord_zero (z) : chord 0 z = 0 := by simp [chord]

lemma chord_cast (v : Row ℤ) (z) : chord (rowCast ℝ v) z = vz v z := by simp [chord, vz]

lemma chord_smul (a : ℝ) (v) (z) : chord (a • v) z = a * chord v z := by
  simp [chord]; ring

variable {m : ℕ} {z : ℂ}

lemma chord_ne {v} (hv : v ≠ 0) (hz : 0 < z.im) : chord v z ≠ 0 := by
  intro h
  have im := congrArg Complex.im h
  simp [chord, hz.ne'] at im
  simp [chord, im] at h
  apply hv
  funext i
  fin_cases i <;> simp [im,h]

@[fun_prop]
lemma chord_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : X → Row ℝ} {k : X → ℂ} {x : X} {n}
    (hv : ContDiffAt ℝ n v x) (hk : ContDiffAt ℝ n k x) :
    ContDiffAt ℝ n (fun x => chord (v x) (k x)) x := by simp only [chord, ← Complex.ofRealCLM_apply]; fun_prop

lemma compass_pow {s : Set ℂ} (hm : 0 < m) (hs : ∀ z ∈ s, 0 < z.im) :
    Compass s m (fun z v => (chord v z ^ m)⁻¹) where
  smooth x hx v hv :=
    ContDiffAt.inv (by fun_prop) (pow_ne_zero _ (chord_ne hv (hs x hx)))
  zero x _ := by simp [hm.ne']

  scale _ _ t ht := by
    have h0 : 0 ≤ t := by linarith
    refine ⟨((t : ℂ)^m)⁻¹, ?_, fun y => ?_⟩
    · simp [abs_of_nonneg h0, Real.rpow_neg h0]
    · rw [chord_smul, mul_pow, mul_inv, smul_eq_mul]

variable {D : ℕ}

/-- Single summand with tile weight. -/
def comet (m : ℕ) (c : Tile D → ℂ) (z : ℂ) (v : Row ℤ) :=
  c (tile D v) / vz v z ^ m

lemma comet_analytic (c : Tile D → ℂ) (hz : 0 < z.im) (v : Row ℤ) :
    AnalyticAt ℂ (fun z => comet m c z v) z := by
  unfold comet
  rcases eq_or_ne v 0 with rfl|hv
  · simp [vz]; exact analyticAt_const
  · exact analyticAt_const.div (by unfold vz; fun_prop) (pow_ne_zero _ (vz_ne hv hz))

lemma comet_normal (hm : 2 < m) (c : Tile D → ℂ) [NeZero D]
    {s : Set ℂ} (hs : IsCompact s) (hp : ∀ z ∈ s, 0 < z.im) :
    NormalSeries s (comet m c) := by
  obtain ⟨b,hb⟩ := (finite_range fun P => ‖c P‖).bddAbove
  refine ((compass_pow (m := m) (by omega) hp).normal hs (by exact_mod_cast hm)).dominate b ?_
  intro x _ v
  rw [comet, div_eq_mul_inv, norm_mul, chord_cast]
  exact mul_le_mul_of_nonneg_right (hb ⟨_,rfl⟩) (norm_nonneg _)

/-- Canonical value when glazed sum exists. -/
def ice [NeZero D] (m : ℕ) (c : Tile D → ℂ) (z : ℂ) := ∑' v, glaze D (comet m c z) v

variable [NeZero D] {c : Tile D → ℂ}

lemma comet_normal_glaze (hm : 0 < m) (hc : ∑ P, c P = 0)
    {s : Set ℂ} (hs : IsCompact s) (hp : ∀ z ∈ s, 0 < z.im) :
    NormalSeries s (fun z => glaze D (comet m c z)) := by
  simpa [chord_cast, comet, div_eq_mul_inv, Function.comp_def, smul_eq_mul]
    using! ((compass_pow hm hp).normal_glaze hs (by exact_mod_cast hm) hc)

lemma comet_summable_glaze (hm : 0 < m) (hc : ∑ P, c P = 0) (hz : 0 < z.im) :
    Summable (glaze D (comet m c z)) :=
  (comet_normal_glaze hm hc (s := {z}) isCompact_singleton (by simpa)).summable rfl

lemma comet_summable (hm : 2 < m) (c : Tile D → ℂ) (hz : 0 < z.im) :
    Summable (comet m c z) :=
  (comet_normal hm c (s := {z}) isCompact_singleton (by simpa)).summable rfl

lemma ice_flurry (hm : 0 < m) (hc : ∑ P, c P = 0) (hz : 0 < z.im) :
    HasFlurry (comet m c z) (ice m c z) :=
  hasFlurry_glaze (comet_summable_glaze hm hc hz).hasSum

lemma ice_hasSum (hm : 2 < m) (hc : ∑ P, c P = 0) (hz : 0 < z.im) :
    HasSum (comet m c z) (ice m c z) :=
  (ice_flurry (by omega) hc hz).eq_hasSum (comet_summable hm c hz)



lemma NormalSeries.analyticAt {ι : Type*} {f : ℂ → ι → ℂ} {s : Set ℂ}
    (h : NormalSeries s f) (hs : s ∈ 𝓝 z)
    (hf : ∀ i x, x ∈ s → DifferentiableAt ℂ (fun y => f y i) x) :
    AnalyticAt ℂ (fun y => ∑' i, f y i) z := by
  obtain ⟨_,ha,_,hb⟩ := h
  apply DifferentiableOn.analyticAt _ (interior_mem_nhds.mpr hs)
  exact Complex.differentiableOn_tsum_of_summable_norm (F := fun i x => f x i) ha
    (fun i x hx => (hf i x (interior_subset hx)).differentiableWithinAt) isOpen_interior
    (fun i x hx => hb x (interior_subset hx) i)

lemma diff_glaze {f : ℂ → Row ℤ → ℂ}
    (hf : ∀ v, DifferentiableAt ℂ (fun z => f z v) z) (v) :
    DifferentiableAt ℂ (fun z => glaze D (f z) v) z := by
  unfold glaze avg
  simp only [Complex.real_smul]
  fun_prop

lemma ice_analytic (hm : 0 < m) (hc : ∑ P, c P = 0) (hz : 0 < z.im) :
    AnalyticAt ℂ (ice m c) z := by
  obtain ⟨s,hs,hn,hp⟩ := exists_compact_subset
    (isOpen_lt continuous_const Complex.continuous_im) hz
  exact (comet_normal_glaze hm hc hs (fun _ hz => hp hz)).analyticAt (mem_interior_iff_mem_nhds.mp hn) fun v x hx =>
    diff_glaze (fun w => (comet_analytic c (hp hx) w).differentiableAt) v

lemma glint_sum_zero {c : Tile D → ℚ} (h : c 0 = 0) (M : Label D) :
    ∑ v, glint M c v = 0 := by simp [glint_sum, h]

variable {h R : Tile D} {M : Label D} {t : ℕ}

/-- Summability after twice averaging. -/
lemma summable_glaze_crystal (o : Off h R) (hz : 0 < z.im) :
    Summable (glaze D (crystal t h R M z)) := by
  rw [funext (crystal_glint t h R M z)]
  exact comet_summable_glaze (m := t+2) (by omega) (glint_sum_zero (burr_zero o _) M) hz

lemma wintry_eq :
    wintry h R M z = comet 1 (glint M (flake h R)) z := by
  ext1; rw [wintry_glint, comet, pow_one]

lemma summable_glaze_wintry (o : Off h R) (hz : 0 < z.im) :
    Summable (glaze D (wintry h R M z)) := by
  rw [wintry_eq]
  exact comet_summable_glaze (by omega) (glint_sum_zero (flake_leaf o).zero M) hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
