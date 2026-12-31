module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Request
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Angular calculations for charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Thin

open Filter MeasureTheory NumberField
open Real (log exp)
open scoped RealInnerProductSpace ENNReal


open Set

lemma clears_omega (s : Pole) (S : Set ℝ) (v : Plane) :
    Clears (s.moment S fun q => ENNReal.ofReal ⟪v,q⟫) (omega s S v) := by
  apply Clears.of_ne
  apply ne_top_of_le_ne_top _ (lintegral_mono' Measure.restrict_le_self le_rfl)
  rw [slopeMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have hint : Integrable (fun x : ℝ => (1+x^2)⁻¹ * (‖v‖/2)) := by
    apply Integrable.mul_const
    convert! (show Integrable (fun x : ℝ => (1+x^2)^(-1:ℝ)) from by
      simpa [show -(2:ℝ)/2 = -1 by norm_num, sq_abs] using
        (integrable_rpow_neg_one_add_norm_sq
          (μ := (volume : Measure ℝ)) (r := 2) (by norm_num))) using 1
    funext x; rw [Real.rpow_neg (by positivity), Real.rpow_one]
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono fun x => ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left (real_inner_le_norm ..) (by positivity))
  have hn : ‖s.slice x‖ = Real.sqrt (1+x^2) := by
    simp [Complex.norm_def, Complex.normSq_apply, ← sq, add_comm]
  rw [hn]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt (by positivity)]

private lemma via_Λ (s : Pole) (T : Set ℝ) (v : Plane) {K : ℝ} (hk : 0 ≤ K)
    {S : Set ℝ} (hS : MeasurableSet S) (hS' : S ⊆ Ioi 0)
    (hT : T ≤ᵐ[slopeMeasure] S)
    (hv : ∀ x ∈ T, ⟪v,s.slice x⟫ ≤ K*x) :
    ENNReal.ofReal (omega s T v) ≤ ENNReal.ofReal (K/2) * Λ ℝ S := by
  rw [← (clears_omega ..).eq, Pole.moment]
  calc
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (K*x) ∂slopeMeasure :=
      setLIntegral_mono (by fun_prop) (fun x hx => ENNReal.ofReal_le_ofReal (hv x hx))
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (K*x) ∂slopeMeasure :=
      lintegral_mono' (Measure.restrict_mono_ae hT) le_rfl
    _ ≤ _ := by
      rw [slopeMeasure, restrict_withDensity hS,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
        Λ_real, withDensity_apply _ hS, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_mono (by fun_prop) (fun x hx => ?_)
      have hx' : 0 < x := hS' hx
      have sq : x ≤ Real.sqrt (1+x^2) := by
        rw [Real.le_sqrt hx'.le (by positivity)]
        linarith
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 1/(2*x^3) * (K*x) := by gcongr
        _ = _ := by field_simp

lemma omega_rest_le (s : Pole) (T : Set ℝ) (v : Plane)
    (M L H K : ℝ) (hm : 0 < M) (hl : M ≤ L) (hh : L ≤ H) (hk : 0 ≤ K)
    (hT : T ≤ᵐ[slopeMeasure] (Icc M L ∪ Ici H : Set ℝ))
    (hv : ∀ x ∈ T, ⟪v,s.slice x⟫ ≤ K*x) :
    omega s T v ≤ K*(1/(2*M) - 1/(2*L) + 1/(2*H)) := by
  have hp := (hm.trans_le hl).trans_le hh
  have hs : Icc M L ∪ Ici H ⊆ Ioi 0 := union_subset
    (fun _ hx => hm.trans_le hx.1) (fun _ hx => hp.trans_le hx)
  have hb := via_Λ s T v hk (measurableSet_Icc.union measurableSet_Ici) hs hT hv
  have ch : Clears (Λ ℝ (Ici H)) (1/H) :=
    ⟨by positivity, by rw [measure_congr Ioi_ae_eq_Ici.symm, Λ_Ioi hp]⟩
  have cm : Clears (Λ ℝ (Icc M L)) (1/M-1/L) := by
    rw [measure_congr Ioo_ae_eq_Icc.symm]; exact mass_axialBand hm hl
  have c := (Clears.ofReal (by positivity : 0 ≤ K/2)).mul (cm.add ch)
  calc
    _ ≤ _ := (Clears.ofReal (clears_omega s T v).nonneg).mono c
      (hb.trans (mul_le_mul_right (measure_union_le ..) _))
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma omega_le (s : Pole) (T : Set ℝ) (v : Plane)
    (M K : ℝ) (hm : 0 < M) (hk : 0 ≤ K) (hT : T ≤ᵐ[slopeMeasure] Ici M)
    (hv : ∀ x ∈ T, ⟪v,s.slice x⟫ ≤ K*x) :
    omega s T v ≤ K/(2*M) := by
  simpa [div_eq_mul_inv] using omega_rest_le s T v M M M K hm le_rfl le_rfl hk
    (hT.trans (Eventually.of_forall fun _ hx => Or.inr hx)) hv

namespace Request

variable (r : Request)

/-- Cost of filling in from actual to asking speed in one bin. -/
def run (i : r.idx) : ℝ :=
  let b := r.bin i
  r.K * (b.A * b.c.arch - omega b.s b.slopes r.v)

/-- Lower per request at raw axial entropies e. -/
def lower (e : r.idx → ℝ) : ℝ :=
  ∑ᶠ i, ((r.bin i).A * e i - r.run i)

/-- Upper per request. -/
def upper : ℝ :=
  (r.K + r.P.d * log (1 + Nat.card r.idx)) *
    ∑ s : Pole, omega s (r.wedge s) r.v

variable {r}

lemma Valid.cover {E} (h : r.Valid E) :
    ∑ s : Pole, omega s (r.wedge s) r.v =
      (∑ s : Pole, omega s (r.rest s) r.v) + ∑ᶠ i, omega (r.bin i).s (r.bin i).slopes r.v := by
  let := Fintype.ofFinite r.idx
  have eq (s : Pole) :
      omega s (r.wedge s) r.v = omega s (r.rest s) r.v +
        ∑ i, if (r.bin i).s = s then omega s (r.bin i).slopes r.v else 0 := by
    let U (i) : Set ℝ := if (r.bin i).s = s then (r.bin i).slopes else ∅
    have hm i : MeasurableSet (U i) := by
      unfold U
      split <;> [exact measurableSet_Ioo; exact MeasurableSet.empty]
    have hd : Pairwise (Function.onFun Disjoint U) := by
      intro i j hij
      change Disjoint (U i) (U j)
      unfold U
      split_ifs with hi hj
      · exact h.apart i j hij (hi.trans hj.symm)
      all_goals simp
    have hr : r.rest s = r.wedge s \ ⋃ i, U i := by
      ext x
      simp [rest,U,Set.mem_ite_empty_right]
    have cov : (⋃ i, U i) ⊆ r.wedge s := iUnion_subset fun i => by
      unfold U
      split
      · rename_i he; exact he ▸ h.sub i
      · exact empty_subset _
    unfold omega Pole.moment
    rw [← sdiff_union_of_subset cov, lintegral_union (MeasurableSet.iUnion hm)
      disjoint_sdiff_left, ← hr,
      ENNReal.toReal_add,
      lintegral_iUnion hm hd, tsum_fintype, ENNReal.toReal_sum]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold U; split <;> simp
    · exact fun i _ => (clears_omega s _ r.v).ne
    · exact (clears_omega s _ r.v).ne
    · exact (clears_omega s _ r.v).ne
  simp_rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    finsum_eq_sum_of_fintype]
  simp

lemma Valid.charge_eq {E} (h : r.Valid E) (Y : r.idx → Ridge.Report) (R : ℝ) :
    r.charge R Y =
      (∑ᶠ i, (Y i).height * (r.bin i).c.arch) +
      R * (r.upper - r.lower (fun i => (Y i).entropy * (r.bin i).c.arch)) := by
  let := Fintype.ofFinite r.idx
  have key i : ((Y i).height + R * (r.bin i).A * (r.K - (Y i).entropy))
      * (r.bin i).c.arch =
      (Y i).height * (r.bin i).c.arch +
      R * (r.K * omega (r.bin i).s (r.bin i).slopes r.v -
        ((r.bin i).A * ((Y i).entropy * (r.bin i).c.arch) - r.run i)) := by
    simp only [run]; ring
  simp only [charge, key, upper, lower, finsum_eq_sum_of_fintype]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h.cover, finsum_eq_sum_of_fintype]
  ring

end Request

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
