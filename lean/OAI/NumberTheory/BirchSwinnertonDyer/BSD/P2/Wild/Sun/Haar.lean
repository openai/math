module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Dyadic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Dilation invariance identifies the limit
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

omit [IsLocallyFiniteMeasure μ] in
lemma dense_shifts (h : ∀ n : ℕ, 0 < n → μ.map (Real.log n + ·) = μ) :
    Dense {x | μ.map (x + ·) = μ} := by
  have ratio {r s : ℝ} (hr : μ.map (r + ·) = μ) (hs : μ.map (s + ·) = μ) :
      μ.map (r-s + ·) = μ := by
    calc
      _ = (μ.map (s + ·)).map (r-s + ·) := by rw [hs]
      _ = _ := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        simpa [Function.comp_def, ← add_assoc]
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q,hq,kq⟩ := exists_rat_btwn (Real.exp_lt_exp.mpr hab)
  have pos : (0:ℝ) < q := (Real.exp_pos _).trans hq
  have hn : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast pos)
  have hd := q.den_pos
  refine ⟨Real.log q, ?_, (Real.lt_log_iff_exp_lt pos).mpr hq, (Real.log_lt_iff_lt_exp pos).mpr kq⟩
  rw [Rat.cast_def, Real.log_div (by positivity) (by positivity)]
  apply ratio _ (h _ hd)
  simpa only [show (q.num.toNat : ℝ) = (q.num : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn.le]
    using h q.num.toNat (by omega)

lemma all_shifts (h : ∀ n : ℕ, 0 < n → μ.map (Real.log n + ·) = μ) :
    μ.IsAddLeftInvariant := by
  refine ⟨fun x => ?_⟩
  have : IsLocallyFiniteMeasure (μ.map (x + ·)) := by
    refine ⟨fun y => ⟨Icc (y-1) (y+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc,
      show x = - -x by simp, ← image_add_left, translate_Icc]
    exact isCompact_Icc.measure_lt_top
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have cont : Continuous fun a => ∫ t, f t ∂μ.map (a + ·) := by
    conv => enter [1,a]; rw [integral_map (by fun_prop) (by exact f.continuous.aestronglyMeasurable)]
    rw [continuous_iff_continuousAt]
    intro b
    refine ContinuousOn.continuousAt (s := Icc (b-1) (b+1)) ?_ (Icc_mem_nhds (by linarith) (by linarith))
    refine continuousOn_integral_of_compact_support
      (IsCompact.add f.hasCompactSupport (isCompact_Icc (a := b-1) (b := b+1)).neg) ?_ ?_
    · unfold Function.uncurry
      fun_prop
    · intro a t ha ht
      by_contra ff
      exact ht ⟨a+t, subset_closure ff, -a, neg_mem_neg.mpr ha, by ring⟩
  exact closure_minimal (by intro a (ha : μ.map _ = μ); rw [_root_.Set.mem_ofPred,ha])
    (isClosed_eq cont continuous_const) (dense_shifts h x)

namespace Tint
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : Tint P)

lemma shift_le (n : ℕ) (hn : 0 < n) :
    ∀ᵐ ω ∂P, (T.tangent ω).map (Real.log n + ·) ≤ T.tangent ω := by
  filter_upwards [T.comp] with ω h
  refine le_iInf fun j => Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply (by fun_prop) hs]
  refine (T.tangent_le ω j _).trans ?_
  refine (h.amplify (T.loc ω false) (offset j) n hn _).trans ?_
  rw [zoom_apply, lens, zoom_apply]
  apply measure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨Real.log n + x,hx,by simp only [add_assoc]⟩

lemma shift_eq (n : ℕ) (hn : 0 < n) :
    ∀ᵐ ω ∂P, (T.tangent ω).map (Real.log n + ·) = T.tangent ω := by
  refine Paid.saturate_measure (fun j : ℕ => Icc (-(j:ℝ)) j) ?_ ?_ (T.shift_le n hn)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨j,hj⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨j, abs_le.mp hj⟩
  · intro j
    refine ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_ne_top,
      ?_, T.tangent_paid _ _⟩
    rw [show Real.log n = - -Real.log n by simp]
    simp_rw [Measure.map_apply (measurable_const_add _) measurableSet_Icc, ← image_add_left, translate_Icc]
    simpa only [Real.volume_Icc, add_sub_add_left_eq_sub] using
      T.tangent_paid (-Real.log n + -(j:ℝ)) (-Real.log n + j)

lemma invariant : ∀ᵐ ω ∂P, (T.tangent ω).IsAddLeftInvariant := by
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (T.shift_eq n))] with ω h
  exact all_shifts h

lemma normalized : Paid P (fun ω => T.tangent ω (Icc 0 2)) 1 := by
  have h := T.tangent_paid 0 2
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)] at h
  norm_num at h
  exact h

public theorem haar : ∃ c : Ω → ℝ, UnitPaid P c ∧
    ∀ᵐ ω ∂P, ENNReal.ofReal (c ω / 2) • volume ≤ zoom (T.μ ω false) 0 := by
  let c ω := (T.normalized.meas.mk _ ω).toReal
  have eq : (fun ω => T.tangent ω (Icc 0 2)) =ᵐ[P] (fun ω => ENNReal.ofReal (c ω)) := by
    filter_upwards [T.normalized.meas.ae_eq_mk] with ω h
    dsimp [c]
    rw [← h, ENNReal.ofReal_toReal isCompact_Icc.measure_ne_top]
  refine ⟨c, ⟨fun _ => ENNReal.toReal_nonneg, T.normalized.meas.measurable_mk.ennreal_toReal,
    T.normalized.congr eq⟩, ?_⟩
  filter_upwards [T.invariant, eq] with ω h e
  let d : ℝ≥0∞ := (T.tangent ω).addHaarScalarFactor volume
  have eqν : T.tangent ω = d • volume :=
    Measure.isAddLeftInvariant_eq_smul_of_regular (T.tangent ω) volume
  rw [eqν, Measure.smul_apply, smul_eq_mul, Real.volume_Icc] at e
  norm_num at e
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ← e]
  norm_num
  rw [ENNReal.mul_div_cancel_right (by norm_num) (by norm_num), ← eqν]
  simpa [lens, offset] using T.tangent_le ω 0

end Tint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
