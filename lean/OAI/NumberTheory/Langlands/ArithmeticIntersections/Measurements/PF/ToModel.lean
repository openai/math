module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Data
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model.Tariffs

/-!
# Adapter: receivers and tariffs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


open MeasureTheory Wide

variable {I J : Type}

namespace Receiver

variable (r : Receiver I J)

/-- Receiver as a wide sensor model. -/
def model : Model I J r.w :=
  ⟨Subtype.val, r.point, r.h, fun i j _ => r.side i j⟩

lemma model_clause [Nonempty (r.w : Type)] : r.model.clause = r.clause := by
  funext i j q; simp [model,Model.clause,clause]

lemma model_f [Nonempty (r.w : Type)] : r.model.f = r.f := by
  unfold Model.f; rw [r.model_clause]; rfl

lemma model_exposure [Nonempty (r.w : Type)] : r.model.exposure = r.exposure := by
  unfold Model.exposure; rw [r.model_f]; rfl

variable {r}

lemma Valid.nonempty (hr : r.Valid) : Nonempty (r.w : Type) :=
  ⟨0, hr.zero_mem⟩

lemma Valid.model (hr : r.Valid) : r.model.Valid where
  zero_mem := ⟨⟨0,hr.zero_mem⟩,rfl⟩
  h_neg := hr.h_neg
  excess_lt := by
    have := hr.nonempty
    rw [r.model_f]
    exact hr.excess_lt

end Receiver

lemma ae_im_ne_zero : ∀ᵐ q : Plane ∂Λ Plane, q.im ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  apply withDensity_absolutelyContinuous
  refine Measure.addHaar_submodule volume (LinearMap.ker Complex.imCLM.toLinearMap) ?_
  intro e
  have h : Complex.I ∈ LinearMap.ker Complex.imCLM.toLinearMap := by rw [e]; exact Submodule.mem_top
  change Complex.I.im = 0 at h; simp at h

variable [Fintype J] [Nonempty J]

namespace Tariff

variable {r : Receiver I J} {t : Tariff J} {i : I}

lemma Valid.permits (hr : r.Valid) (ht : t.Valid r i) :
    r.model.Permits i t.factor (t.charge r i) := by
  classical
  have := hr.nonempty
  have hc : (1 : ℝ) ≤ Nat.card J := by exact_mod_cast (show 1 ≤ _ from Nat.card_pos (α := J))
  have hi := hr.model.h_neg i
  have hJ : 0 ≤ (2 * (Nat.card J : ℝ) - 1) := by linarith
  apply Model.permits_of_approx hi (le_add_of_nonneg_right (mul_nonneg hJ ht.range.1))
  intro ε hε
  obtain ⟨u,hu,hfactor,hfee⟩ : ∃ u : ℝ, 0 ≤ u ∧
      1 + (2 * (Nat.card J : ℝ)-1) * Real.exp (-u) ≤ t.factor + ε ∧
      u * t.leakage r i ≤ t.charge r i := by
    obtain hz | hp := ht.range.1.eq_or_lt
    · have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
          (2 * (Nat.card J : ℝ) - 1)).eventually
          (ge_mem_nhds (by simpa using hε)))
      obtain ⟨u,hu,hu'⟩ := ((Filter.eventually_ge_atTop 0).and h).exists
      exact ⟨u, hu, by simpa [factor,← hz] using hu',
        by simp [charge,ht.null_of_zero hz.symm]⟩
    exact ⟨-Real.log t.τ, neg_nonneg.mpr (Real.log_nonpos hp.le ht.range.2),
      by simpa [Real.exp_log hp,factor] using hε.le, le_rfl⟩
  let v s j := if (s,j) = (t.upper,t.exception) then (0 : ℝ) else u
  have hv : ∀ s j, 0 ≤ v s j := by intro s j; dsimp [v]; split; exact le_rfl; exact hu
  refine ⟨v,hv,le_trans ?_ hfactor, le_trans ?_ (le_add_of_le_of_nonneg hfee hε.le)⟩
  · rw [← Fintype.sum_prod_type' (fun s j => Real.exp (-v s j))]
    have E (x : Bool × J) : Real.exp (-v x.1 x.2) =
        Real.exp (-u) + if x = (t.upper,t.exception) then 1 - Real.exp (-u) else 0 := by
      dsimp [v]; split <;> simp
    simp only [E,Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,Nat.card_eq_fintype_card]
    exact le_of_eq (by ring)
  let S := t.leakSet r i
  have hS : (Λ Plane) S < ⊤ := by
    apply lt_of_le_of_lt (measure_mono ?_)
      (r.model.aperture_lt (i := i) (d := 0) (by simpa using hi))
    rintro q ⟨h,_⟩
    have k : r.model.g q ≤ r.model.head i q := h
    simpa [Model.aperture] using k
  let T := toMeasurable (Λ Plane) S
  have hT : (Λ Plane) T = _ := measure_toMeasurable S
  have ht : MeasurableSet T := measurableSet_toMeasurable ..
  calc
    _ ≤ ∫ q, T.indicator (fun _ => u) q ∂Λ Plane := ?_
    _ = _ := by
      rw [integral_indicator ht, setIntegral_const,smul_eq_mul,mul_comm,
        Measure.real,hT]; rfl
  apply integral_mono_ae (r.model.integrable_ink i v hv hi)
    ((integrable_indicator_iff ht).mpr (integrableOn_const (hT.trans_lt hS).ne))
  filter_upwards [ae_im_ne_zero] with q hq
  refine r.model.ink_le i v (Set.indicator_nonneg (fun _ _ => hu) q) ?_
  rintro j ⟨hh,_,hj⟩
  by_cases h : q ∈ T
  · rw [Set.indicator_of_mem h]
    simp [Model.rates,v]
    split; exact hu; exact le_rfl
  rw [Set.indicator_of_notMem h]
  have hn : q ∉ S := fun h' => h (subset_toMeasurable _ _ h')
  have hs : (if q.im < 0 then false else true) = t.upper := by
    have nw : ¬ t.wrong q := fun hw => hn ⟨hh,.inl hw⟩
    unfold wrong at nw
    cases e : t.upper <;> simp [e] at nw ⊢
    exacts [lt_of_le_of_ne nw hq,nw]
  have h0 : Model.rates v t.exception q = 0 := by simp [Model.rates,hs,v]
  by_cases h : j = t.exception
  · rw [h,h0]
  apply le_trans _ h0.le
  apply hj
  rw [Receiver.model_clause]
  have : Nontrivial J := ⟨j,_,h⟩
  exact lt_of_not_ge fun k => hn ⟨hh,.inr
     ⟨by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card,k⟩⟩

end Tariff
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
