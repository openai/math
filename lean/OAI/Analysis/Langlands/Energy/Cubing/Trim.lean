module

public import OAI.Analysis.Langlands.Energy.MeshLaw
import OAI.Analysis.Langlands.Energy.Cubing.Coords.Vector
import OAI.NumberTheory.Langlands.TimeGroup.Box

/-!
# Separated grids with gaps

Use shifted cubes at depth n. Mark as gap the finer subcubes of
depth m containing points near another n-cube. Thus changes to the
label (coarse address and gap bit) require leaving the m-subcube,
whereas gap points are forced near another n-cube.
-/

namespace OAI.Analysis.Langlands.Energy.Cubing

open NumberTheory.Langlands

open TimeGroup _root_.MeasureTheory Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] (c : Coords G)

private structure Trim (s : ℝ) (n m : ℕ) (T : ℝ) where
  k : ℕ
  f : TimeGroup G → Fin k
  meas : Measurable f
  gap : Set (Fin k)
  size : T = 1 → (k:ℝ) ≤ 4 * (9 * 2^(c.d+n)) ^ Fintype.card c.Index
  factor {z w} : c.cube s m z = c.cube s m w → f z = f w
  detects {z w} : |z.1.toAdd| ≤ T → f z = f w → c.cube s n z = c.cube s n w
  sep {z w} : f z ∉ gap → f w ∉ gap → dist (c.v z) (c.v w) ≤ (2 ^ m)⁻¹ → f z = f w
  near {z} : f z ∈ gap → ∃ w, dist (c.v z) (c.v w) ≤ 2 * (2 ^ m)⁻¹ ∧
    c.cube s n z ≠ c.cube s n w

private lemma trim {s : ℝ} (hs : s ∈ Icc 0 1) {n m : ℕ} (hle : n ≤ m) (T : ℝ) :
    Nonempty (Trim c s n m T) := by
  classical
  let v (z : {z : TimeGroup G // |z.1.toAdd| ≤ T}) := c.v z
  have hv (z) (i) : |v z i| ≤ max 1 T :=
    c.v_bound (le_max_left ..) (z.2.trans (le_max_right ..)) i
  let S := range (bin s (c.d+n) ∘ v)
  let ft : Fintype S := (bin_finite hv s (c.d+n)).fintype
  let clip i := if h : i ∈ S then some (⟨i,h⟩ : S) else none
  let bad i := ∃ z w, c.cube s m z = i ∧ dist (c.v z) (c.v w) ≤ (2^m)⁻¹ ∧
    c.cube s n z ≠ c.cube s n w
  let e := Fintype.equivFin (Option S × Bool)
  let f z := e (clip (c.cube s n z), decide (bad (c.cube s m z)))
  let gap := {i | (e.symm i).2 = true}
  have hg z : f z ∈ gap ↔ bad (c.cube s m z) := by simp [f, gap]
  have refi {z w} (h : c.cube s m z = c.cube s m w) : c.cube s n z = c.cube s n w :=
    refine_bin (by omega) h
  refine ⟨⟨_, f, ?_, gap, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hc j : Measurable (c.cube s j) := (measurable_bin ..).comp c.continuous_v.measurable
    exact (measurable_of_countable
      (fun p => e (clip p.1, decide (bad p.2)))).comp ((hc n).prodMk (hc m))
  · intro hT
    have hb : ∀ z i, |v z i| ≤ 1 := by
      exact fun z i => (hv z i).trans (by rw [hT, max_self])
    have hc : (Fintype.card S : ℝ) ≤ _ := bin_count hb hs
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]
    push_cast
    have : (1:ℝ) ≤ (9 * 2^(c.d+n)) ^ Fintype.card c.Index :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
    linarith
  · intro z w h
    simp [f, h, refi h]
  · intro z w ht he
    have h : clip (c.cube s n z) = clip (c.cube s n w) :=
      congrArg Prod.fst (e.injective he)
    have hz : c.cube s n z ∈ S := ⟨⟨z,ht⟩, rfl⟩
    by_cases hw : c.cube s n w ∈ S <;> simp [clip, hz, hw] at h
    exact h
  · intro z w hz hw hd
    rw [hg] at hz hw
    have : c.cube s n z = c.cube s n w := by
      by_contra ne
      exact hz ⟨_, _, rfl, hd, ne⟩
    simp [f, this, hz, hw]
  · intro z hz
    obtain ⟨y,w,e',hd,ne⟩ := (hg z).mp hz
    refine ⟨w, (dist_triangle _ (c.v y) _).trans ?_, by rwa [← refi e']⟩
    rw [two_mul]
    exact add_le_add ((dist_bin e'.symm).trans (by gcongr; norm_num; omega)) hd

open Real

variable (G) in
public lemma grid :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ T : ℝ,
      ∃ g : GapGrid G C b T, T = 1 → (g.n : ℝ) ≤ exp (C * b) := by
  obtain ⟨c⟩ := coordinates G
  obtain ⟨s, hs, A, ha, hmist⟩ := c.thin_mist
  obtain ⟨B, hB, hg⟩ := grow ha c.d (Fintype.card c.Index)
  obtain ⟨C, hc, hstep⟩ := double_step hB
  refine ⟨C, hc, fun b hb T => ?_⟩
  obtain ⟨n, m, hle, hn, hm, hsmall, hcost⟩ := hstep b hb
  obtain ⟨t⟩ := trim c hs hle T
  refine ⟨⟨t.k, t.f, t.meas, ?_, ?_, t.gap, ?_, ?_⟩, fun hT =>
    (t.size hT).trans ((hg n).2.trans ((pow_le_pow_right₀ hB (Nat.succ_le_succ hle)).trans hcost))⟩
  · refine ⟨mul_nonneg (by linarith) (by linarith), fun x r hr _ => ?_⟩
    refine (measure_mono ?_).trans ((hmist m r x hr).trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro z ⟨hz, w, hw, ne⟩
      exact ⟨hz, w, c.v_lip hw, mt t.factor ne.symm⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [(hg m).1, Real.exp_pos (C*b)]) hr.le
  · intro z w ht he
    exact expBox_mono hn (c.v_small (dist_bin (t.detects ht he)))
  · intro x
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans
      ((hmist n (2 * (2 ^ m)⁻¹) x (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)))
    · exact fun z hz => ⟨hz.1, t.near hz.2⟩
    · rw [← mul_assoc, mul_comm _ 2]
      exact (mul_le_mul_of_nonneg_right (hg n).1 (by positivity)).trans hsmall
  · intro i j ne hi hj z hz w hw hbox
    have hsep : (2 ^ m)⁻¹ ≤ dist (c.v z) (c.v w) := by
      refine isClosed_le continuous_const (c.continuous_v.dist continuous_const)
        |>.closure_subset_iff.mpr ?_ hz
      intro z' hz'
      refine isClosed_le continuous_const (continuous_const.dist c.continuous_v)
        |>.closure_subset_iff.mpr ?_ hw
      intro w' hw'
      change t.f z' = i at hz'
      change t.f w' = j at hw'
      subst i j
      exact le_of_not_ge (mt (t.sep hi hj) ne)
    exact hm.not_ge (hsep.trans (c.v_lip hbox))

end OAI.Analysis.Langlands.Energy.Cubing
