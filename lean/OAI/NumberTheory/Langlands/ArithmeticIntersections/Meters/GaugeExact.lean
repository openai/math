module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Polynomial.Fourier

/-!
# Dual charges attaining the tail bound

Only need dual ≤ tail integral. Induct removing the top layer of a finite nonnegative
vector. The added b on this layer uses its exponential threshold. The envelope
increment is bounded by a positive-part function of known integral.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real MeasureTheory

variable {ι : Type}

/-- Tail mass of Y under the uniform law. -/
def tail (Y : ι → ℝ) (t : ℝ) : ℝ := favg (fun i => if t < Y i then 1 else 0)

/-- Exponential pair in tail form (P1, after (P:exp)). -/
def expPair (Y : ι → ℝ) : ℝ :=
  ∫ t in Set.Ici 0, tail Y t * (1 - log (tail Y t))

namespace DualAux

def call (a z : ℝ) := max 0 (z - a) * exp (-z)

lemma int_call_zero : ∫ z : ℝ, call 0 z = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ)<1)
  norm_num at h
  rw [show call 0 = (Set.Ioi 0).indicator (fun z => z * exp (-z)) by
    ext z
    rw [call, sub_zero, Set.indicator_apply]
    split
    · rename_i hz
      rw [max_eq_right (Set.mem_Ioi.mp hz).le]
    · rename_i hz
      rw [max_eq_left (not_lt.mp hz), zero_mul]]
  rw [integral_indicator measurableSet_Ioi, h]

lemma int_call (a : ℝ) : ∫ z : ℝ, call a z = exp (-a) := by
  rw [← integral_add_right_eq_self (call a) a]
  rw [show (fun z => call a (z + a)) = (fun z => call 0 z * exp (-a)) by
    ext z
    rw [call, call, sub_zero, add_sub_cancel_right, neg_add, exp_add, mul_assoc]]
  rw [integral_mul_const, int_call_zero, one_mul]

lemma integrable_call (a : ℝ) : Integrable (call a) := by
  by_contra h
  exact (exp_pos _).ne' ((int_call a).symm.trans (integral_undef h))

variable [Finite ι] [Nonempty ι]

lemma tail_pos {Y : ι → ℝ} {t : ℝ} {i} (hi : t < Y i) : 0 < tail Y t := by
  let := Fintype.ofFinite ι
  rw [tail, favg_eq]
  refine div_pos (Finset.sum_pos' (fun i _ => by split <;> norm_num) ?_) (by positivity)
  exact ⟨i, Finset.mem_univ _, by rw [ite_eq_left hi]; norm_num⟩

def dens (Y : ι → ℝ) (t : ℝ) := tail Y t * (1 - log (tail Y t))

lemma dens_of_le {Y : ι → ℝ} {t : ℝ} (h : ∀ i, Y i ≤ t) : dens Y t = 0 := by
  have : tail Y t = 0 := by simp [tail, fun i => not_lt.mpr (h i)]
  rw [dens, this, zero_mul]

/-- Whole-line density increment when adding one top layer. -/
lemma dens_layer {Y : ι → ℝ} {a u : ℝ} (hau : a < u)
    (hY : ∀ i, Y i ≤ a ∨ Y i = u) :
    dens Y = fun t => dens (fun i => min a (Y i)) t +
      (Set.Ico a u).indicator (fun _ => dens Y a) t := by
  funext t
  rcases lt_or_ge t a with hta|hta
  · have ht : t ∉ Set.Ico a u := fun h => (not_le.mpr hta) h.1
    simp [ht, dens, tail, hta]
  rw [dens_of_le (Y := fun i => min a (Y i)) (t := t)
    (fun i => (min_le_left ..).trans hta), zero_add]
  rcases lt_or_ge t u with htu|htu
  · rw [Set.indicator_of_mem (show t ∈ Set.Ico a u from ⟨hta, htu⟩)]
    have ht i : (t < Y i) = (a < Y i) := by
      rcases hY i with hi|hi
      · simp [not_lt.mpr (hi.trans hta), not_lt.mpr hi]
      · simp [hi,hau,htu]
    simp [dens, tail, ht]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ico a u from fun h => not_lt.mpr htu h.2)]
    apply dens_of_le
    intro i
    rcases hY i with hi|hi
    · exact hi.trans hta
    · exact hi.trans_le htu

/-- Inductive bound; g majorizes the exponentially weighted envelope. -/
def Attain (Y : ι → ℝ) : Prop :=
  IntegrableOn (dens Y) (Set.Ici 0) ∧
  ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ ∃ g : ℝ → ℝ, Integrable g ∧ (∀ z, 0 ≤ g z) ∧
    (∀ z i, exp (-z) * (z * Y i - b i) ≤ g z) ∧
    favg b + ∫ z, g z = expPair Y

lemma attain_zero : Attain (fun _ : ι => 0) := by
  have he : (dens (fun _ : ι => 0)) =ᵐ[volume.restrict (Set.Ici (0:ℝ))] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    exact dens_of_le fun _ => Set.mem_Ici.mp hz
  refine ⟨(integrable_zero ..).congr he.symm,
    fun _ => 0, fun _ => le_rfl, fun _ => 0,
    integrable_zero .., fun _ => le_rfl, by simp, ?_⟩
  unfold expPair
  change _ = ∫ t in Set.Ici 0, dens (fun _ : ι => 0) t
  rw [integral_congr_ae he]
  simp

lemma attain_layer {Y : ι → ℝ} {a u : ℝ} (ha : 0 ≤ a) (hau : a < u)
    (hY : ∀ i, Y i ≤ a ∨ Y i = u) (imax : ι) (hmax : Y imax = u)
    (h : Attain (fun i => min a (Y i))) : Attain Y := by
  let X i := min a (Y i)
  rcases (show Attain X from h) with ⟨hd,b,hb,g,hg,hg0,hup,he⟩
  let ℓ := (Set.Ico a u).indicator (fun _ => dens Y a)
  have hl : IntegrableOn ℓ (Set.Ici 0) :=
    ((integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp))).integrableOn
  have il : ∫ t in Set.Ici 0, ℓ t = (u - a) * dens Y a := by
    have hs : Set.Ico a u ⊆ Set.Ici 0 := fun t ht => ha.trans ht.1
    rw [setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_self_of_subset_right hs, setIntegral_const]
    simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hau.le)]
  have hdens : dens Y = fun t => dens X t + ℓ t := dens_layer hau hY
  have I : expPair Y = expPair X + (u - a) * dens Y a := by
    change (∫ t in Set.Ici 0, dens Y t) = _
    nth_rw 1 [hdens]
    rw [integral_add hd hl, il]
    rfl
  refine ⟨hdens.symm ▸ hd.add hl, ?_⟩
  let k := - log (tail Y a)
  have hp : 0 < tail Y a := tail_pos (i := imax) (by rw [hmax]; exact hau)
  have hk : 0 ≤ k :=
    neg_nonneg.mpr <| log_nonpos hp.le (favg_le (fun i => by split <;> norm_num))
  have hu := sub_pos.mpr hau
  refine ⟨fun i => b i + ((u - a) * k) * (if a < Y i then 1 else 0),
    fun i => add_nonneg (hb i) (mul_nonneg (mul_nonneg hu.le hk) (by split <;> norm_num)),
    fun z => g z + (u - a) * call k z, hg.add ((integrable_call _).const_mul _),
    fun z => add_nonneg (hg0 z) (by unfold call; positivity), ?_, ?_⟩
  · intro z i
    dsimp only
    rcases hY i with hi | hi
    · rw [ite_eq_right (not_lt.mpr hi), mul_zero, add_zero, ← show X i = _ from min_eq_right hi]
      exact (hup z i).trans (le_add_of_nonneg_right (by unfold call; positivity))
    · have hm := le_max_right (0:ℝ) (z-k)
      rw [hi, ite_eq_left hau]
      specialize hup z i
      rw [show X i = a from min_eq_left (hi.symm ▸ hau.le)] at hup
      unfold call
      linarith only [hup, mul_le_mul_of_nonneg_left hm
        (mul_nonneg hu.le (exp_pos (-z)).le)]
  · rw [favg_add, favg_mul, integral_add hg ((integrable_call _).const_mul _),
      integral_const_mul, int_call, show exp (-k) = tail Y a by
        rw [show -k = _ from neg_neg _, exp_log hp], I, ← he]
    dsimp [dens,k,tail]
    ring

lemma attain_finite (s : Finset ℝ) (Y : ι → ℝ) (h0 : 0 ∈ s)
    (hy : ∀ i, Y i ∈ s) (hyn : ∀ i, 0 ≤ Y i) : Attain Y := by
  induction s using Finset.induction_on_max generalizing Y with
  | empty => cases h0
  | insert u s hu ih =>
    rcases Finset.mem_insert.mp h0 with he|hs
    · rw [show Y = fun _ => 0 by
        funext i
        apply le_antisymm _ (hyn i)
        rcases Finset.mem_insert.mp (hy i) with h|h
        · rw [h,he]
        · exact (hu _ h).le.trans_eq he.symm]
      exact attain_zero
    by_cases hm : ∃ i, Y i = u
    · obtain ⟨i,hi⟩ := hm
      let a := s.max' ⟨_,hs⟩
      have ha : a ∈ s := Finset.max'_mem ..
      have ha0 : 0 ≤ a := Finset.le_max' _ _ hs
      refine attain_layer ha0 (hu a ha) (fun j => ?_) i hi (ih _ hs (fun j => ?_)
        (fun j => le_min ha0 (hyn j)))
      · rcases Finset.mem_insert.mp (hy j) with h|h
        · exact .inr h
        · exact .inl (Finset.le_max' _ _ h)
      · rcases Finset.mem_insert.mp (hy j) with h|h
        · rw [h, min_eq_left (hu _ ha).le]; exact ha
        · rw [min_eq_right (Finset.le_max' _ _ h)]
          exact h
    exact ih Y hs (fun i => (Finset.mem_insert.mp (hy i)).resolve_left
      (fun h => hm ⟨i,h⟩)) hyn

end DualAux

theorem exists_dual [Finite ι] [Nonempty ι] (Y : ι → ℝ) (hy : ∀ i, 0 ≤ Y i) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ favg b + Psi.charge Y b ≤ expPair Y := by
  let := Fintype.ofFinite ι
  obtain ⟨_,b,hb,g,hg,hg0,hup,he⟩ := DualAux.attain_finite
    (insert 0 (Finset.univ.image Y)) Y (by simp) (fun i => by simp) hy
  refine ⟨b,hb,le_trans (add_le_add_right ?_ _) he.le⟩
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Ioi (0:ℝ)) hg (ae_of_all _ hg0))
  refine integral_mono_of_nonneg (ae_of_all _ fun z =>
    mul_nonneg (exp_pos _).le (Psi.env_nonneg ..)) hg.integrableOn (ae_of_all _ fun z => ?_)
  change exp (-z) * Psi.env Y b z ≤ _
  rw [← le_div_iff₀' (exp_pos _)]
  exact Psi.env_le (div_nonneg (hg0 _) (exp_pos _).le)
    fun i => (le_div_iff₀' (exp_pos _)).mpr (hup _ i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# The physical bound for a disk gauge as displayed in Paper 1

The unit-rate height guarantee used in `existence:raw` is in the dual
form `Reading.budget`. Here for convenience we verify it also implies the
tail-integral form with actual disk excess.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Polynomial Real

private lemma leading_le (P : ℂ[X]) (M : ℝ) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ M) :
    ‖P.leadingCoeff‖ ≤ M := by
  have h0 := (norm_nonneg _).trans (h 1 (by simp))
  by_cases hp : P = 0
  · simpa [hp]
  apply le_of_sq_le_sq _ h0
  refine le_trans (Finset.single_le_sum (f := fun i => ‖P.coeff i‖^2)
    (fun _ _ => sq_nonneg _) (show P.natDegree ∈ P.support from ?_)) ?_
  · exact mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  rw [P.sum_sq_norm_coeff_eq_circleAverage]
  rw [← circleAverage_const (M^2) 0 1]
  refine circleAverage_mono ((P.continuous.norm.pow 2).continuousOn.circleIntegrable')
    (continuous_const.continuousOn.circleIntegrable') ?_
  intro x hx
  exact pow_le_pow_left₀ (norm_nonneg _) (h x (by simpa using hx)) 2

lemma disk_lower (P : ℂ[X]) (hP : P.Monic) (w : ℂ) {R M : ℝ} (hR : 0 < R)
    (h : ∀ z : ℂ, ‖z-w‖ ≤ R → ‖P.eval z‖ ≤ M) :
    R ^ P.natDegree ≤ M := by
  let Q := C (R:ℂ) * X + C w
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hl := leading_le (P.comp Q) M fun z hz => by
    rw [eval_comp]
    apply h
    simp [Q, hz, abs_of_pos hR]
  have hQ : Q.natDegree ≠ 0 := by rw [natDegree_linear hr]; decide
  rwa [leadingCoeff_comp hQ, hP.leadingCoeff, one_mul, leadingCoeff_linear hr,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at hl

namespace Reading

variable (r : Reading) {K : GField}

/-- Actual log excess on the gauge disk. -/
def diskZ (inc : r.F ≤ K) (Q : K[X]) (c : ℝ) (D : (K →+* ℂ) → ℝ)
    (σ : K →+* ℂ) (x : r.lab) : ℝ :=
  log (sSup ((fun z => ‖(Q.map σ).eval z‖) ''
    Metric.closedBall (σ (GField.incl inc (r.y x))) ((1 + 5*c^2)*exp (D σ)))) /
      Q.natDegree - D σ

lemma diskZ_spec (inc : r.F ≤ K) (Q : K[X]) (hQ : Q.Monic) (hk : 0 < Q.natDegree)
    (c : ℝ) (D : (K →+* ℂ) → ℝ) (σ x) :
    0 ≤ r.diskZ inc Q c D σ x ∧ ∀ z : ℂ,
      ‖z - σ (GField.incl inc (r.y x))‖ ≤ (1 + 5*c^2)*exp (D σ) →
        ‖(Q.map σ).eval z‖ ≤ exp (Q.natDegree * (D σ + r.diskZ inc Q c D σ x)) := by
  let w := σ (GField.incl inc (r.y x))
  let R := (1 + 5*c^2)*exp (D σ)
  let M := sSup ((fun z => ‖(Q.map σ).eval z‖) '' Metric.closedBall w R)
  have h (z) (hz : ‖z - w‖ ≤ R) : ‖(Q.map σ).eval z‖ ≤ M := by
    refine le_csSup (((isCompact_closedBall w R).image
      (Q.map σ).continuous.norm).bddAbove) ⟨z, ?_, rfl⟩
    simpa [dist_eq_norm] using hz
  have hr : 0 < R := by unfold R; positivity
  have hlow := disk_lower _ (hQ.map σ) w hr h
  rw [hQ.natDegree_map] at hlow
  have hd : exp (D σ) ≤ R := le_mul_of_one_le_left (exp_pos _).le (by nlinarith)
  have hpow : exp (D σ * Q.natDegree) ≤ M := by
    rw [mul_comm, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le hd _).trans hlow
  have hm := (exp_pos _).trans_le hpow
  have hk' : 0 < (Q.natDegree : ℝ) := by exact_mod_cast hk

  constructor
  · change 0 ≤ log M / _ - _
    rwa [sub_nonneg, le_div_iff₀ hk', ← exp_le_exp, exp_log hm]
  · intro z hz
    change _ ≤ exp (_ * (_ + (log M / _ - _)))
    rw [add_sub_cancel, mul_div_cancel₀ _ hk'.ne', exp_log hm]
    exact h z hz

/-- Bill of `realization:F:cost` (at rate one). -/
lemma budget_disk (inc : r.F ≤ K) (Q : K[X]) (hQ : Q.Monic) (hk : 0 < Q.natDegree)
    (hint : ∀ j, IsIntegral ℤ (Q.coeff j))
    (c : ℝ) (lo : r.tau ≤ c) (hi : c ≤ 1 / 2)
    (D : (K →+* ℂ) → ℝ) (hD : 0 ≤ favg D) :
    ∃ b ∈ r.budget, b ≤ (r.tau * favg D +
      (1/c) * favg (fun σ => expPair (r.diskZ inc Q c D σ)) +
      10*c*log (1/c)) / r.a := by
  have spec := r.diskZ_spec inc Q hQ hk c D
  choose b hb he using fun σ => exists_dual (r.diskZ inc Q c D σ) (fun x => (spec σ x).1)
  let g : Gauge r :=
    ⟨c, lo, hi, K, inc, Q, hQ, hk, hint, D, hD, r.diskZ inc Q c D, b,
      fun σ x => (spec σ x).1, hb, fun σ x => (spec σ x).2⟩
  refine ⟨g.bill, ⟨g,rfl⟩, ?_⟩
  rw [div_mul_eq_mul_div, one_mul]
  change (r.tau * favg D + g.penalty / c + 10*c*log (1/c)) / r.a ≤ _
  have ha := r.a_pos
  have hc := r.tau_pos.trans_le lo
  gcongr
  exact favg_mono he

end Reading
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
