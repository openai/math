module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit

/-!
# Displacement on the identity line

For totally imaginary levels the two archimedean labels are distinct.
At finite places the identity label occurs exactly at times which are
multiples of the residue degree times log p (with the origin deleted).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Set Displacement Guard
open scoped ENNReal

variable {F : Level}

open Level

def Level.line (F : Level) (s : Set ℝ) : Set F.Time :=
  {x | x.t ∈ s ∧ x.g = 1}

@[simp] lemma Level.mem_line {x : F.Time} {s : Set ℝ} :
    x ∈ F.line s ↔ x.t ∈ s ∧ x.g = 1 := Iff.rfl

lemma Level.line_eq_image (F : Level) (s) :
    F.line s = (fun t ↦ (⟨t, 1⟩ : F.Time)) '' s :=
  Set.ext fun _ => ⟨fun h => ⟨_, h.1, TimeType.ext rfl h.2.symm⟩, by
    rintro ⟨t,ht,rfl⟩; exact ⟨ht,rfl⟩⟩

lemma Level.isCompact_line (F : Level) {s} (hs : IsCompact s) :
    IsCompact (F.line s) := by
  rw [F.line_eq_image]
  exact hs.image (by fun_prop)

lemma Level.measurableSet_line (F : Level) {s} (hs : MeasurableSet s) :
    MeasurableSet (F.line s) := by
  rw [F.line_eq_image]
  exact (isClosedEmbedding_slice _).measurableEmbedding.measurableSet_image' hs

@[simp] lemma Level.line_singleton (F : Level) (t) :
    F.line {t} = {⟨t, 1⟩} := by rw [F.line_eq_image, image_singleton]

lemma gamma_infinite_line (w : IPlace F) (s) :
    gamma F (.infinite w) (F.line s) =
      ∫⁻ t in s, ENNReal.ofReal (idDensity t) := by
  rw [gamma_infinite_apply]
  simp [conj_ne_one]

variable (w : FPlace F)

namespace Displacement

/-- Step of the lattice of times in the identity line. -/
def linePeriod : ℝ :=
  w.inertiaDeg ℚ * Real.log w.p

lemma linePeriod_pos : 0 < linePeriod w :=
  mul_pos (Nat.cast_pos.mpr (w.inertiaDeg_pos ℚ)) (log_pos w)

lemma weight_ne_zero_eq {j : ℤ} (hj : j ≠ 0) {g} (hg : g ∈ w.frobCoset ℚ j) :
    weight w j g = Real.log w.p / w.ramificationIdx ℚ *
      min 1 (Real.exp (j * Real.log w.p)) := by
  classical
  rw [weight, _root_.ite_eq_right hj, FPlace.frobDist_apply, _root_.ite_eq_left hg, w.card_inertiaOver ℚ]
  ring

lemma weight_pos_le {j : ℤ} (hj : 0 < j) (g) :
    weight w j g ≤ Real.log w.p / w.ramificationIdx ℚ := by
  by_cases hg : g ∈ w.frobCoset ℚ j
  · rw [weight_ne_zero_eq w hj.ne' hg, min_eq_left, mul_one]
    exact Real.one_le_exp (mul_nonneg (by positivity) (log_pos w).le)
  rw [weight_eq_zero w hg]
  exact div_nonneg (log_pos w).le (by positivity)

lemma atomBand_line (j) (s : Set ℝ) :
    atomBand w j (F.line s) =
      s.indicator (fun _ => ENNReal.ofReal (weight w j 1)) (j * Real.log w.p) := by
  classical
  by_cases h : (j:ℝ) * Real.log w.p ∈ s <;> simp [atomBand_apply, indicator_apply, h]

end Displacement
lemma gamma_finite_line (s) :
    gamma F (.finite w) (F.line s) =
      ∑' k : ℤ, (s \ {0}).indicator
        (fun t => ENNReal.ofReal (Real.log w.p / w.ramificationIdx ℚ * min 1 (Real.exp t)))
        (k * linePeriod w) := by
  let m := (w.inertiaDeg ℚ : ℤ)
  have hm : 0 < m := Int.natCast_pos.mpr (w.inertiaDeg_pos ℚ)
  have hi : Function.Injective fun k => m * k := fun _ _ => mul_left_cancel₀ hm.ne'
  simp_rw [gamma_finite_apply, atomBand_line]
  rw [← hi.tsum_eq]
  · apply tsum_congr
    intro k
    have e : ((m*k : ℤ) : ℝ) * Real.log w.p = k * linePeriod w := by
      simp [m, linePeriod]; ring
    by_cases hk : k = 0
    · simp [hk]
    have hk' : (k:ℝ) * linePeriod w ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) (linePeriod_pos w).ne'
    rw [weight_ne_zero_eq w (mul_ne_zero hm.ne' hk) ((w.one_mem_frobCoset ℚ _).mpr (dvd_mul_right m k)), e]
    classical
    simp [indicator_apply, hk']
  · intro j hj
    have h : m ∣ j := by
      by_contra hh
      apply hj
      dsimp only
      rw [weight_eq_zero w ((w.one_mem_frobCoset ℚ j).not.mpr hh)]
      simp
    obtain ⟨k,rfl⟩ := h
    exact ⟨k,rfl⟩

lemma gamma_finite_line_zero {s}
    (h : ∀ k : ℤ, k ≠ 0 → (k : ℝ) * linePeriod w ∉ s) :
    gamma F (.finite w) (F.line s) = 0 := by
  rw [gamma_finite_line, ENNReal.tsum_eq_zero]
  intro k
  apply indicator_of_notMem
  by_cases hk : k = 0
  · simp [hk]
  simp [h k hk]

lemma gamma_finite_line_atom {k : ℤ} (hk : k ≠ 0) :
    gamma F (.finite w) {⟨k * linePeriod w, 1⟩} =
      ENNReal.ofReal (Real.log w.p / w.ramificationIdx ℚ *
        min 1 (Real.exp (k * linePeriod w))) := by
  rw [← Level.line_singleton, gamma_finite_line, tsum_eq_single k]
  · rw [indicator_of_mem]
    exact ⟨mem_singleton _, fun h =>
      mul_ne_zero (Int.cast_ne_zero.mpr hk) (linePeriod_pos w).ne' (mem_singleton_iff.mp h)⟩
  · intro j hj
    apply indicator_of_notMem
    simp [mul_left_inj' (linePeriod_pos w).ne', hj]

lemma gamma_finite_line_eq {v w : FPlace F} (h : v.p = w.p) (s) :
    gamma F (.finite v) (F.line s) = gamma F (.finite w) (F.line s) := by
  have e : v.below ℚ = w.below ℚ := by rw [FPlace.below_rat, FPlace.below_rat, h]
  obtain ⟨σ,rfl⟩ := FPlace.exists_smul_eq e
  simp [gamma_finite_line, linePeriod, FPlace.p_smul,
    FPlace.ramificationIdx_smul, FPlace.inertiaDeg_smul]

lemma sum_gamma_color (v : Place F) {s} (hs : MeasurableSet s) :
    ∑ g : F.G, gamma F v {x | x.t ∈ s ∧ x.g = g} = gamma F v {x | x.t ∈ s} := by
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion]
  · congr 1; ext x; simp
  · exact fun _ _ h => disjoint_left.mpr fun x hx hx' => h (hx.2.symm.trans hx'.2)
  · exact fun g => (hs.preimage (by fun_prop)).inter (measurableSet_eq_fun (by fun_prop) measurable_const)

lemma sum_gamma_real_color (v : Place F) {s} (hs : MeasurableSet s)
    (ht : gamma F v {x | x.t ∈ s} ≠ ∞) :
    ∑ g : F.G, (gamma F v).real {x | x.t ∈ s ∧ x.g = g} = (gamma F v).real {x | x.t ∈ s} := by
  unfold Measure.real
  rw [← ENNReal.toReal_sum, sum_gamma_color v hs]
  exact fun g _ => ne_top_of_le_ne_top ht (measure_mono fun _ h => h.1)

lemma gamma_infinite_color (v : IPlace F) (g : F.G) (s) :
    gamma F (.infinite v) {x | x.t ∈ s ∧ x.g = g} =
      ({1} : Set F.G).indicator
        (fun _ => ∫⁻ t in s, ENNReal.ofReal (idDensity t)) g +
      ({v.conjOver ℚ} : Set F.G).indicator
        (fun _ => ∫⁻ t in s, ENNReal.ofReal (conjDensity t)) g := by
  rw [gamma_infinite_apply]
  congr 1
  · by_cases h : g = 1
    · simp [h]
    · simp [h, Ne.symm h]
  · by_cases h : g = v.conjOver ℚ
    · simp [h]
    · simp [h, Ne.symm h]

variable {a b : ℝ}

private lemma density_bound (ρ : ℝ → ℝ) (hρ : ∀ t, a ≤ t → ρ t ≤ idDensity a) :
      (∫⁻ t in Icc a b, ENNReal.ofReal (ρ t)) ≤ ENNReal.ofReal (idDensity a) * ENNReal.ofReal (b-a) := by
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (idDensity a))
      measurableSet_Icc (fun t ht => ENNReal.ofReal_le_ofReal (hρ t ht.1))).trans ?_
    simp

lemma gamma_infinite_Icc_le (v : IPlace F) (ha : 0 < a) :
    gamma F (.infinite v) {x | x.t ∈ Icc a b} ≤
      ENNReal.ofReal (2 * idDensity a) * ENNReal.ofReal (b-a) := by
  rw [gamma_infinite_apply, two_mul,
    ENNReal.ofReal_add (idDensity_nonneg _) (idDensity_nonneg _), add_mul]
  exact add_le_add (density_bound _ fun _ => idDensity_le ha)
    (density_bound _ fun t ht => (conjDensity_le_idDensity (ha.trans_le ht).ne').trans (idDensity_le ha ht))

lemma gamma_infinite_color_Icc_le (v : IPlace F) (g : F.G) (ha : 0 < a) :
    gamma F (.infinite v) {x | x.t ∈ Icc a b ∧ x.g = g} ≤
      ENNReal.ofReal (idDensity a) * ENNReal.ofReal (b-a) := by
  classical
  rw [gamma_infinite_color]
  by_cases h : g = 1
  · subst g
    simp [(conj_ne_one v).symm]
    exact density_bound _ fun _ => idDensity_le ha
  rw [indicator_of_notMem (mt mem_singleton_iff.mp h), zero_add, indicator_apply]
  split
  · exact density_bound _ fun t ht =>
      (conjDensity_le_idDensity (ha.trans_le ht).ne').trans (idDensity_le ha ht)
  · simp

private lemma pick_time (ha : 0 < a)
    (hs : {n : ℕ | (n:ℝ) * Real.log w.p ∈ Icc a b}.Subsingleton) :
    ∃ j : ℤ, 0 < j ∧ ∀ᵐ x ∂gamma F (.finite w),
      x.t ∈ Icc a b → x.t = j * Real.log w.p := by
  let S := {n : ℕ | (n:ℝ) * Real.log w.p ∈ Icc a b}
  have h : ∃ n : ℕ, 0 < n ∧ ∀ m ∈ S, m = n := by
    by_cases he : S.Nonempty
    · obtain ⟨n,hn⟩ := he
      have : 0 < (n:ℝ) * Real.log w.p := ha.trans_le hn.1
      exact ⟨n, Nat.cast_pos.mp (pos_of_mul_pos_left this (log_pos w).le), fun m hm => hs hm hn⟩
    · exact ⟨1, by decide, fun _ hm => (he ⟨_,hm⟩).elim⟩
  obtain ⟨n,hn,hu⟩ := h
  refine ⟨n, by exact_mod_cast hn, ?_⟩
  filter_upwards [ae_gamma_mem_deck w] with x hx
  obtain ⟨k,hk,-⟩ := hx
  change _ = k * Real.log w.p at hk
  rw [hk]
  intro h
  have hk0 : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left (ha.trans_le h.1) (log_pos w).le)
  have : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0.le
  have hmem : k.toNat ∈ S := by simpa [S, this]
  rw [← hu k.toNat hmem, Int.toNat_of_nonneg hk0.le]

lemma gamma_finite_Icc_le (ha : 0 < a)
    (hs : {n : ℕ | (n:ℝ) * Real.log w.p ∈ Icc a b}.Subsingleton) :
    gamma F (.finite w) {x | x.t ∈ Icc a b} ≤ ENNReal.ofReal (Real.log w.p) := by
  obtain ⟨j,hj,he⟩ := pick_time w ha hs
  rw [← gamma_finite_time_singleton_pos w hj]
  exact measure_mono_ae he

lemma gamma_finite_color_Icc_le (g : F.G) (ha : 0 < a)
    (hs : {n : ℕ | (n:ℝ) * Real.log w.p ∈ Icc a b}.Subsingleton) :
    gamma F (.finite w) {x | x.t ∈ Icc a b ∧ x.g = g} ≤
      ENNReal.ofReal (Real.log w.p / w.ramificationIdx ℚ) := by
  obtain ⟨j,hj,he⟩ := pick_time w ha hs
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (weight_pos_le w hj g))
  rw [← gamma_finite_atom]
  apply measure_mono_ae
  filter_upwards [he] with x hx
  exact fun h => mem_singleton_iff.mpr (TimeType.ext (hx h.1) h.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
