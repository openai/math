module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Mills

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M

open Gauss MeasureTheory Real Set

variable {ι J : Type*}

/-- Upper tail event. -/
def spike (X : RV ι) (u : ℝ) : Set (Sample ι) := {ω | u ≤ X ω}

/-- Event some observable reaches threshold. -/
def scan (X : J → RV ι) (u : ℝ) : Set (Sample ι) := ⋃ i, spike (X i) u

lemma meas_spike (X : RV ι) (u : ℝ) : MeasurableSet (spike X u) :=
  measurableSet_le measurable_const (by fun_prop)

lemma meas_scan [Countable J] {m : MeasurableSpace (Sample ι)} {X : J → RV ι} {u : ℝ}
    (h : ∀ i, Measurable[m] (X i)) : MeasurableSet[m] (scan X u) :=
  .iUnion fun i => measurableSet_le measurable_const (h i)

lemma spike_scan (X : J → RV ι) (i) (u) : spike (X i) u ⊆ scan X u :=
  subset_iUnion (fun i => spike (X i) u) i

namespace Gauss.Model

variable {S : Model ι} {X : RV ι} {Y : J → RV ι} {T u : ℝ}

lemma spike_eq (h : S.c X X = 1) (u : ℝ) :
    S.P.real (spike X u) = tail u := by
  change _ = (ProbabilityTheory.gaussianReal 0 1).real (Ici u)
  have e := (S.law X).map_eq
  rw [h, toNNReal_one] at e
  rw [← e, measureReal_def (μ := S.P.map X), Measure.map_apply X.measurable measurableSet_Ici]
  rfl

lemma spike_upper (ht : 0 ≤ T) (hu : T ≤ u) (h : S.c X X ≤ 1)
    {A B : Set (Sample ι)} (m : MeasurableSet A)
    (inc : ∀ ω, S.shift (T • X) ω ∈ spike X u ∩ A → ω ∈ B) :
    S.P.real (spike X u ∩ A) ≤ exp (-T ^ 2 / 2) * S.P.real B := by
  refine S.upper (T • X) ((meas_spike ..).inter m) ?_ inc
  rintro ω ⟨hx, _⟩
  rw [S.c_smul_left, S.c_smul_right, RV.smul_eval]
  change u ≤ X ω at hx
  linear_combination (T ^ 2 / 2) * h + T * (hu.trans hx)

lemma scan_agree [Countable J] {κ : Type*} {R : Model κ} {Z : J → RV κ}
    (h : ∀ i j, S.c (Y i) (Y j) = R.c (Z i) (Z j)) (u : ℝ) :
    S.P.real (scan Y u) = R.P.real (scan Z u) := by
  let A : Set (Sample J) := ⋃ j, {ω | u ≤ ω j}
  have m : MeasurableSet A := .iUnion fun j =>
    measurableSet_le measurable_const (measurable_pi_apply j)
  have e := (S.families R Y Z h).measure_mem_eq m
  simp only [A, preimage_iUnion] at e
  exact congrArg ENNReal.toReal e

variable [Fintype J]

/-- Union bound with one tilt per window. -/
lemma scan_upper (ht : 0 ≤ T) (hu : T ≤ u) (h : ∀ i, S.c (Y i) (Y i) ≤ 1)
    {A B : Set (Sample ι)} (m : MeasurableSet A)
    (inc : ∀ i ω, S.shift (T • Y i) ω ∈ A → ω ∈ B) :
    S.P.real (scan Y u ∩ A) ≤ Fintype.card J * exp (-T ^ 2 / 2) * S.P.real B := by
  rw [scan, iUnion_inter, mul_assoc]
  calc
    _ ≤ _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : J, exp (-T ^ 2 / 2) * S.P.real B :=
      Finset.sum_le_sum (fun i _ => spike_upper ht hu (h i) m
        (fun ω g => inc i ω g.2))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma scan_tail (h : ∀ i, S.c (Y i) (Y i) = 1) :
    S.P.real (scan Y u) ≤ Fintype.card J * tail u := by
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp [fun i => spike_eq (h i)]

/-- Common-signal concentration given scan. -/
lemma scan_conc (ht : 0 ≤ T) (hu : T ≤ u) (h : ∀ i, S.c (Y i) (Y i) ≤ 1)
    {Z : RV ι} (hz : S.c Z Z ≤ 1)
    {v : ℝ} (cov : ∀ i, S.c Z (Y i) = v)
    {a : ℝ} (ha : 0 ≤ a) :
    S.P.real (scan Y u ∩ {ω | a ≤ |Z ω - T * v|}) ≤
      Fintype.card J * exp (-T ^ 2 / 2) * (2 * exp (-a ^ 2 / 2)) := by
  have b := S.chernoff_abs Z (A := {ω | a ≤ |Z ω|}) ha zero_lt_one hz (fun _ h => h)
  rw [mul_one] at b
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
  apply scan_upper ht hu h (measurableSet_le measurable_const (by fun_prop))
  simp [cov]

/-- Multiplicative shift, up to concentration error. -/
lemma scan_shift (ht : 0 ≤ T) (h : ∀ i, S.c (Y i) (Y i) ≤ 1)
    {Z : RV ι} {v : ℝ} (hz : S.c Z Z = v) (hv : v ≤ 1)
    (cov : ∀ i, S.c Z (Y i) = v)
    {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    exp (-(s ^ 2 * v / 2) - s * (T * v + a)) *
      (S.P.real (scan Y T) - Fintype.card J * exp (-T ^ 2 / 2) * (2 * exp (-a ^ 2 / 2))) ≤
      S.P.real (scan Y (T + s * v)) := by
  let E : Set (Sample ι) := {ω | a ≤ |Z ω - T * v|}
  have m : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have c := scan_conc ht le_rfl h (hz.le.trans hv) cov ha
  have b : _ ≤ S.P.real (scan Y T \ E) :=
    (sub_le_sub_left c (S.P.real (scan Y T))).trans (le_of_eq (by
      change _ - S.P.real (scan Y T ∩ E) = _
      rw [sub_eq_iff_eq_add, measureReal_sdiff_add_inter m]))
  apply (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans
  -- Translate good hits by tilt sZ (raising all scores by sv).
  apply S.lower (s • Z) ((meas_scan (by fun_prop)).diff m)
  · rintro ω ⟨_, he⟩
    simp only [E, mem_ofPred_eq, not_le, abs_lt] at he
    rw [S.c_smul_left, S.c_smul_right, hz, RV.smul_eval, sq, mul_assoc]
    gcongr
    linarith
  · rintro ω ⟨r, _⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp r
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [spike, mem_ofPred, S.eval_shift, S.c_smul_right, S.symm, cov]
    exact add_le_add hi le_rfl

/-- Packing bound for a coarse family. -/
lemma pack (ht : 0 ≤ T) (h : ∀ i, S.c (Y i) (Y i) = 1)
    {d : ℝ} (cov : ∀ i j, i ≠ j → S.c (Y i) (Y j) ≤ 1 - d) :
    (Fintype.card J : ℝ) *
      (tail T - Fintype.card J * exp (-T ^ 2 / 2 - d * T ^ 2 / 4)) ≤
      S.P.real (scan Y T) := by
  classical
  let e := exp (-T ^ 2 / 2 - d * T ^ 2 / 4)
  let A (i : J) := spike (Y i) T
  let B (i : J) := ⋃ j, ⋃ (_ : i ≠ j), A j
  have m (i) : MeasurableSet (B i) := .iUnion fun _ => .iUnion fun _ => meas_spike ..
  -- Pairwise overlap by Chernoff.
  have pair (i j) (hij : i ≠ j) : S.P.real (A i ∩ A j) ≤ e := by
    apply S.chernoff ((T / 2) • (Y i + Y j))
    rintro ω ⟨(hi : T ≤ Y i ω), (hj : T ≤ Y j ω)⟩
    simp only [RV.add_eval, RV.smul_eval, c_smul_left, c_smul_right,
      c_add_left, c_add_right, S.symm (Y j) (Y i), h]
    linear_combination (T / 2) * hi + (T / 2) * hj + (T ^ 2 / 4) * cov i j hij
  have bad (i) : S.P.real (A i ∩ B i) ≤ Fintype.card J * e := by
    rw [show B i = _ from rfl, inter_iUnion]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i ≠ j
    · simpa [hij] using pair i j hij
    · simpa [hij] using (exp_pos _).le
  calc
    _ = ∑ _i : J, (tail T - Fintype.card J * e) := by simp [e, mul_sub]
    _ ≤ ∑ i, S.P.real (A i \ B i) := Finset.sum_le_sum (fun i _ => by
      have hs : S.P.real (A i) = tail T := spike_eq (h i) T
      rw [← measureReal_sdiff_add_inter (m i)] at hs
      linarith [bad i])
    _ = S.P.real (⋃ i, A i \ B i) := by
      rw [measureReal_iUnion_fintype _ (fun i => (meas_spike ..).diff (m i))]
      intro i j hij
      exact disjoint_left.mpr (fun _ hi hj => hi.2 (mem_iUnion₂.mpr ⟨j, hij, hj.1⟩))
    _ ≤ _ := measureReal_mono (iUnion_mono (fun _ => sdiff_subset))

end Gauss.Model
end OAI.NumberTheory.HeckeWeil.M
