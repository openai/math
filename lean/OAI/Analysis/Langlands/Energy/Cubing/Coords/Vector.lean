module

public import OAI.Analysis.Langlands.Energy.Cubing.Cost
public import OAI.Analysis.Langlands.Energy.Cubing.Coords
public import OAI.NumberTheory.Langlands.TimeGroup.LogTail

/-!
# Cubing including the time direction

Shifted-grid ambiguity bound uniform on all unit time bands by
integer translation.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands.Energy.Cubing.Coords

open NumberTheory.Langlands

open TimeGroup _root_.MeasureTheory Set

variable {G : Type*} [Group G] [TopologicalSpace G] (c : Coords G)

abbrev Index := Option (Fin c.m)

def v (z : TimeGroup G) : c.Index → ℝ
  | none => z.1.toAdd
  | some i => c.f z.2 i

lemma continuous_v : Continuous c.v := by
  refine continuous_pi ?_
  rintro (_|i)
  · exact continuous_fst
  · exact (continuous_apply i).comp (c.cont.comp continuous_snd)

variable {z w : TimeGroup G}

lemma v_bound {T} (h : 1 ≤ T) (hz : |z.1.toAdd| ≤ T) (i) :
    |c.v z i| ≤ T := by
  cases i with
  | none => exact hz
  | some j => exact (c.bound _ _).trans h

lemma v_lip {r} (h : z⁻¹ * w ∈ expBox r) : dist (c.v z) (c.v w) ≤ r := by
  obtain ⟨ht, x, hx, he⟩ := h
  refine (dist_pi_le_iff ((norm_nonneg _).trans hx)).mpr ?_
  rintro (_|i)
  · rw [dist_comm, Real.dist_eq, sub_eq_add_neg, add_comm]
    exact ht
  · apply (dist_le_pi_dist (c.f z.2) (c.f w.2) i).trans
    simpa [he] using (c.lip z.2 x).trans hx

lemma v_small {n : ℕ} (h : dist (c.v z) (c.v w) ≤ (2 ^ (c.d+n))⁻¹) :
    z⁻¹ * w ∈ expBox ((2 ^ n)⁻¹) := by
  rw [dist_pi_le_iff (by positivity)] at h
  constructor
  · have ht := h none
    rw [dist_comm, Real.dist_eq, sub_eq_add_neg, add_comm] at ht
    exact ht.trans (by gcongr; norm_num; omega)
  · refine c.small n ?_
    rw [dist_pi_le_iff (by positivity)]
    exact fun i => h i

/-- The raw label, not truncated in time. -/
def cube (s : ℝ) (n : ℕ) := bin s (c.d+n) ∘ c.v

/-- Band points near label changes. -/
def mist (s : ℝ) (n : ℕ) (r x : ℝ) : Set (TimeGroup G) :=
  {z | z.1.toAdd ∈ Icc x (x+1) ∧
    ∃ w, dist (c.v z) (c.v w) ≤ r ∧ c.cube s n z ≠ c.cube s n w}

variable [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]

lemma thin_mist : ∃ s ∈ Icc (0 : ℝ) 1, ∃ A : ℝ, 1 ≤ A ∧
    ∀ (n : ℕ) (r x : ℝ), 0 < r →
      kappa G (c.mist s n r x) ≤ ENNReal.ofReal (A * 4 ^ (c.d+n) * r) := by
  let V : Set (TimeGroup G) := (Multiplicative.toAdd ⁻¹' Icc (0:ℝ) 2) ×ˢ univ
  have hc : IsCompact V := (show IsCompact (Icc (0:ℝ) 2) from isCompact_Icc).prod isCompact_univ
  have : IsFiniteMeasure ((kappa G).restrict V) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  obtain ⟨s, hs, A, ha, h⟩ := shift ((kappa G).restrict V) c.v c.continuous_v.measurable
  refine ⟨s, hs, A, ha, fun n r x hr => ?_⟩
  let a : TimeGroup G := (Multiplicative.ofAdd (-(⌊x⌋:ℝ)), 1)
  let k : c.Index → ℤ := fun i => i.elim ⌊x⌋ (fun _ => 0)
  have eq z : c.v (a * z) = c.v z - fun i => (k i : ℝ) := by
    ext (_|i) <;> simp [k, v, a, add_comm, sub_eq_add_neg]
  specialize h (c.d+n) r hr
  rw [Measure.restrict_apply' hc.measurableSet] at h
  refine (measure_mono ?_).trans (((measurePreserving_mul_left _ a).measure_preimage_le _).trans h)
  rintro z ⟨⟨hl, hu⟩, w, hw, ne⟩
  have hz : (a*z).1.toAdd ∈ Icc (0:ℝ) 2 := by
    change -(⌊x⌋:ℝ) + z.1.toAdd ∈ _
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  refine ⟨⟨c.v_bound (by norm_num) (by rw [abs_of_nonneg hz.1]; exact hz.2),
    c.v (a*w), ?_, ?_⟩, hz, trivial⟩
  · rwa [eq, eq, dist_sub_right]
  · rw [eq, eq, bin_sub, bin_sub]
    exact fun e => ne (sub_left_injective e)

end OAI.Analysis.Langlands.Energy.Cubing.Coords
