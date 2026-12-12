module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Near
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Tune
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

/-!
# Low sensors: the profiles

Place straight tents along a logarithmic net in the frequency band. Some
tent reaches the required depth at each point near the band. Conversely a
tent is positive only in a slight enlargement of its corresponding interval.

Here we use a mesh of size `η²` and a relative slope increase of `4η`.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open Primes Real Set

variable (r : Resolution)

private lemma mesh_pos : 0 < r.η ^ 2 := pow_pos r.pos _

/-! ### Logarithmic net -/

private lemma grid {a b x d : ℝ} (hd : 0 < d) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : Fin (⌊(b - a) / d⌋₊ + 1), |x - (a + i.val * d)| ≤ d := by
  have hb' := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hb a) hd.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hb'⟩, ?_⟩
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x - a) / d))
  dsimp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One sensor index per grid point per interval. -/
def Index (B : Band) : Type :=
  Σ I : B.intervals, Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)

@[no_expose]
instance (B : Band) : Fintype (r.Index B) := by unfold Index; infer_instance

private lemma ratio_nonneg {B : Band} (I : ℝ × ℝ) (hI : I ∈ B.intervals) :
    0 ≤ (log I.2 - log I.1) / r.η ^ 2 :=
  div_nonneg (sub_nonneg.mpr (log_le_log (B.pos I hI) (B.lt I hI).le)) r.mesh_pos.le

lemma index_card_le (B : Band) :
    Fintype.card (r.Index B) ≤ B.logLength / r.η ^ 2 + B.card := by
  have hcard : Fintype.card (r.Index B) = ∑ I : B.intervals,
      Fintype.card (Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)) :=
    Fintype.card_sigma
  simp only [hcard, Fintype.card_fin, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∑ I : B.intervals, ((log I.val.2 - log I.val.1) / r.η ^ 2 + 1) :=
      Finset.sum_le_sum fun I _ => add_le_add_left (Nat.floor_le (r.ratio_nonneg _ I.property)) _
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort B.intervals (fun I => log I.2 - log I.1)]
      simp [Band.logLength, Band.card]

variable {B : Band} {x : ℝ}

private def center (j : r.Index B) : ℝ := exp (log j.1.val.1 + j.2.val * r.η ^ 2)

private lemma center_pos (j : r.Index B) : 0 < r.center j := exp_pos _

private lemma center_mem (j : r.Index B) : r.center j ∈ B.carrier := by
  obtain ⟨⟨I, hI⟩, ⟨n, hn⟩⟩ := j
  apply B.interval_subset hI
  have hp := B.pos I hI
  change exp (log I.1 + n * r.η ^ 2) ∈ Icc I.1 I.2
  constructor
  · rw [← log_le_iff_le_exp hp]
    exact le_add_of_nonneg_right (by positivity)
  · rw [← le_log_iff_exp_le (hp.trans (B.lt I hI))]
    exact add_le_of_le_sub_left ((le_div_iff₀ r.mesh_pos).mp
      ((Nat.le_floor_iff (r.ratio_nonneg I hI)).mp (Nat.le_of_lt_succ hn)))

private lemma net (hx : x ∈ B.carrier) :
    ∃ j : r.Index B, |log x - log (r.center j)| ≤ r.η ^ 2 := by
  obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hx
  obtain ⟨i, hi⟩ := grid r.mesh_pos (log_le_log (B.pos I hI) hlo)
    (log_le_log (B.pos_of_mem hx) hhi)
  exact ⟨⟨⟨I, hI⟩, i⟩, by simpa only [center, log_exp] using hi⟩

/-! ### Low sensor tents -/

variable {v s : ℝ}

lemma factor_le : 1 + 4 * r.η ≤ 3 / 2 := by linarith [r.small]

private lemma slope_lt (hv : 0 < v) : (1 + 4 * r.η) * v < v / r.η := by
  rw [lt_div_iff₀ r.pos, mul_right_comm]
  apply mul_lt_of_lt_one_left hv
  nlinarith [r.pos, r.small]

/-- Tent centered at the grid point indexed by `j`. -/
def tent (hv : 0 < v) (j : r.Index B) : Tent :=
  Tent.near (mul_pos (by have := r.pos; positivity) hv) (r.slope_lt hv) (r.center_pos j)

variable (hv : 0 < v)

lemma validCut {f : ℝ} (hf : 0 < f) (hf' : ∀ y ∈ B.carrier, f ≤ y) (j : r.Index B) :
    (r.tent hv j).ValidCut (f / 2) :=
  Tent.near_validCut _ _ _ (half_pos hf) (by gcongr; exact hf' _ (r.center_mem j))

lemma ceiling (j : r.Index B) (s : ℝ) :
    (r.tent hv j).W s ≤ (1 + 4 * r.η) * v * s := by
  rw [tent, Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_pos hv r.pos).le (abs_nonneg _))

/-- Low sensor coverage persists across a neighborhood of the band. -/
lemma reach (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, v * s ≤ (r.tent hv j).W s := by
  obtain ⟨j, hj⟩ := r.net hx
  have he : (1 + 4 * r.η) * v - v / r.η * (2 * (r.η ^ 2 + r.η ^ 2)) = v := by
    field_simp [r.pos.ne']
    ring
  exact ⟨j, le_trans (le_of_eq (congrArg (· * s) he.symm)) (Tent.near_reach _ _ _ hs
    (by nlinarith [r.pos, r.small]) ((abs_sub_le _ _ _).trans (add_le_add h hj)))⟩

lemma support (j : r.Index B) (h : 0 ≤ (r.tent hv j).W s) :
    0 < s ∧ ∃ x ∈ B.carrier, |log s - log x| ≤ 4 * r.η := by
  rw [tent] at h
  have hsteep : 2 * ((1 + 4 * r.η) * v) < v / r.η * (4 * r.η) := by
    rw [show v / r.η * (4 * r.η) = 4 * v by field_simp [r.pos.ne'], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [r.small]) hv
  obtain ⟨hs, hd⟩ := Tent.near_support _ _ _ (by linarith [r.small]) hsteep h
  exact ⟨hs, _, r.center_mem j, hd.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
