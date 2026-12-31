module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Smooth
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A gauge via a linear representation

For the Lie part, assume a finite-dimensional faithful representation,
a topological embedding. Pair it with its opposite inverse to simplify
calculus for rounding geometric products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Box

open Filter Topology MeasureTheory Metric

variable {G E : Type*} [Group G] [NormedRing E]

structure Ok [TopologicalSpace G] (R : G →* E) : Prop where
  induce : IsInducing R
  inv : ∀ g h, dist (R g⁻¹) (R h⁻¹) = dist (R g) (R h)

lemma ok_pair [TopologicalSpace G] {R : G →* Eˣ} (h : IsInducing R) :
    Ok ((Units.embedProduct E).comp R) where
  induce := Units.isEmbedding_embedProduct.isInducing.comp h
  inv g k := by
    rw [Prod.dist_eq, Prod.dist_eq, max_comm]
    change max (dist ((R g⁻¹)⁻¹).val ((R k⁻¹)⁻¹).val)
        (dist (R g⁻¹).val (R k⁻¹).val) =
      max (dist (R g).val (R k).val) (dist ((R g)⁻¹).val ((R k)⁻¹).val)
    rw [map_inv, map_inv, inv_inv, inv_inv]

def length (R : G →* E) (g : G) : ℝ := min 1 (dist (R g) 1)

lemma length_nonneg (R : G →* E) (g : G) : 0 ≤ length R g :=
  le_min zero_le_one dist_nonneg

lemma length_one (R : G →* E) : length R 1 = 0 := by simp [length]

variable {R : G →* E}

lemma length_small {g : G} {r : ℝ} (hr : r < 1) (hg : length R g ≤ r) :
    dist (R g) 1 ≤ r := (min_le_iff.mp hg).resolve_left hr.not_ge

lemma dist_left (R : G →* E) (g h k : G) :
    dist (R (g*h)) (R (g*k)) ≤ ‖R g‖ * dist (R h) (R k) := by
  rw [dist_eq_norm, dist_eq_norm, map_mul, map_mul, ← mul_sub]
  exact norm_mul_le ..

lemma dist_right (R : G →* E) (g h k : G) :
    dist (R (g*k)) (R (h*k)) ≤ dist (R g) (R h) * ‖R k‖ := by
  rw [dist_eq_norm, dist_eq_norm, map_mul, map_mul, ← sub_mul]
  exact norm_mul_le ..

lemma bound {g : G} (h : dist (R g) 1 ≤ 1) :
    ‖R g‖ ≤ 1 + ‖(1:E)‖ := by
  simpa using (dist_triangle (R g) 1 0).trans (add_le_add_left h _)

variable [TopologicalSpace G]

namespace Ok

lemma nearInv (ok : Ok R) (g : G) : dist (R g⁻¹) 1 = dist (R g) 1 := by
  simpa using ok.inv g 1

lemma length_cont (ok : Ok R) : Continuous (length R) :=
  continuous_const.min (ok.induce.continuous.dist continuous_const)

lemma length_basis (ok : Ok R) (s : Set G) (hs : s ∈ 𝓝 (1:G)) :
    ∃ r : ℝ, 0 < r ∧ ∀ g, length R g ≤ r → g ∈ s := by
  rw [ok.induce.nhds_eq_comap, map_one] at hs
  obtain ⟨t,ht,h⟩ := hs
  obtain ⟨r,rp,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨min r (1/2), lt_min rp (by norm_num), fun g hg => h (b ?_)⟩
  exact (length_small ((min_le_right ..).trans_lt (by norm_num)) hg).trans (min_le_left ..)

lemma triangle (ok : Ok R) {C : ℝ} (hc : 1 + ‖(1:E)‖ ≤ C) (g h : G) :
    length R (g⁻¹ * h) ≤ length R h + C * length R g := by
  have c1 : 1 ≤ C := le_trans (by simp) hc
  have cp : 0 ≤ C := zero_le_one.trans c1
  rcases le_total (length R h + C * length R g) 1 with hi | hi
  · rcases eq_or_lt_of_le hi with e | e
    · rw [e]; exact min_le_left ..
    have b := mul_le_mul_of_nonneg_right c1 (length_nonneg R g)
    have hg : length R g < 1 := by linarith [length_nonneg R h]
    have hh : length R h < 1 := by linarith [length_nonneg R g]
    have d := dist_right R g⁻¹ 1 h
    rw [one_mul, map_one, ok.nearInv] at d
    calc
      length R _ ≤ dist (R (g⁻¹*h)) 1 := min_le_right ..
      _ ≤ _ := dist_triangle _ (R h) _
      _ ≤ length R g * C + length R h := add_le_add
        (d.trans (mul_le_mul (length_small hg le_rfl)
          ((bound ((length_small hh le_rfl).trans hh.le)).trans hc)
          (norm_nonneg _) (length_nonneg ..)))
        (length_small hh le_rfl)
      _ = _ := by ring
  · exact le_trans (min_le_left ..) hi

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform covering number by translates from bounded scale to half that scale. -/
lemma cover (ok : Ok R) : ∃ t : Finset E, ∀ r : ℝ, 0 < r → r < 1 →
    ∃ a : E → G, ∀ g, length R g ≤ r → ∃ i ∈ t, length R ((a i)⁻¹ * g) ≤ r/2 := by
  let L := 1 + ‖(1:E)‖
  have lp : 0 < L := by unfold L; positivity
  let eps := 1 / (4 * L)
  have ep : 0 < eps := by unfold eps; positivity
  obtain ⟨t,ht⟩ := (isCompact_closedBall (0:E) 1).elim_finite_subcover
    (fun x : E => ball x eps) (fun _ => isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self ep⟩)
  refine ⟨t, fun r rp rr => ?_⟩
  let u g := r⁻¹ • (R g - 1)
  let p (i : E) (g : G) := length R g ≤ r ∧ u g ∈ ball i eps
  have : ∀ i : E, ∃ a, ∀ g : G, p i g → p i a := by
    intro i
    by_cases h : ∃ a, p i a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ _ => ha⟩
    · exact ⟨1,fun g hg => False.elim (h ⟨g,hg⟩)⟩
  choose a ha using this
  refine ⟨a, fun g hg => ?_⟩
  have zu : dist (u g) 0 ≤ 1 := by
    unfold u
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rp),
      inv_mul_le_iff₀ rp, mul_one]
    exact (dist_eq_norm (R g) 1) ▸ length_small rr hg
  obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (ht zu)
  refine ⟨i,hi,?_⟩
  obtain ⟨al,au⟩ := ha i g ⟨hg,hu⟩
  have d : dist (u g) (u (a i)) ≤ eps + eps :=
    (dist_triangle _ i _).trans (add_le_add (mem_ball.mp hu).le
      (by rw [dist_comm]; exact (mem_ball.mp au).le))
  unfold u at d
  rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rp),
    inv_mul_le_iff₀ rp] at d
  have ar : ‖R (a i)⁻¹‖ ≤ L := bound (by
    rw [ok.nearInv]; exact (length_small rr al).trans rr.le)
  have d' := dist_left R (a i)⁻¹ g (a i)
  rw [inv_mul_cancel, map_one] at d'
  refine le_trans (min_le_right ..) (d'.trans ?_)
  calc
    _ ≤ L * (r * (eps + eps)) := mul_le_mul ar d dist_nonneg lp.le
    _ = r / 2 := by unfold eps; field_simp; ring

variable [MeasurableSpace G] [BorelSpace G] [WeaklyLocallyCompactSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]

lemma gauge (ok : Ok R) : Nonempty (Gauge μ (length R)) := by
  obtain ⟨t,ht⟩ := ok.cover
  let C : ℝ := max (1 + ‖(1:E)‖) (t.card : ℝ)
  have hc : 1 + ‖(1:E)‖ ≤ C := le_max_left ..
  obtain ⟨s,hs,h⟩ := exists_compact_mem_nhds (1:G)
  obtain ⟨ρ,rp,b⟩ := ok.length_basis s h
  let δ := min ρ (1/2)
  let A (r : ℝ) := {g | length R g ≤ r}
  have cp (r) (hr : r ≤ δ) : IsCompact (A r) :=
    hs.of_isClosed_subset (isClosed_le ok.length_cont continuous_const)
      (fun g hg => b g (le_trans hg (hr.trans (min_le_left ..))))
  refine ⟨{
    nonneg := length_nonneg R
    one := length_one R
    cont := ok.length_cont
    basis := ok.length_basis
    C := C
    pos := le_trans (by simp) hc
    triangle := ok.triangle hc
    δ := δ
    δpos := lt_min rp (by norm_num)
    compact := cp
    vol_pos := ?_
    double := ?_ }⟩
  · intro r hr r0
    have nah : A r ∈ 𝓝 (1:G) := (ok.length_cont.tendsto _)
      (ge_mem_nhds (show length R 1 < r by rwa [length_one]))
    exact ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds nah).ne' (cp r hr).measure_lt_top.ne
  · intro r hr r0
    have r1 : r < 1 := (hr.trans (min_le_right ..)).trans_lt (by norm_num)
    obtain ⟨a,ha⟩ := ht r r0 r1
    let B i := ((a i)⁻¹ * ·) ⁻¹' A (r/2)
    have vol i : μ (B i) = μ (A (r/2)) := measure_preimage_mul ..
    have cov : μ (A r) ≤ ∑ i ∈ t, μ (B i) :=
      (measure_mono (fun g hg => Set.mem_iUnion₂.mpr (by
        obtain ⟨i,hi,h'⟩ := ha g hg
        exact ⟨i,hi,h'⟩))).trans
        (measure_biUnion_finset_le ..)
    simp only [vol, Finset.sum_const, nsmul_eq_mul] at cov
    have hc' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
      (cp (r/2) (by linarith)).measure_lt_top.ne) cov
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hc'
    exact hc'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg)

end Ok

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract.Box
