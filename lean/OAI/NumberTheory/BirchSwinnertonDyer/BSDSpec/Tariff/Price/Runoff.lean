module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Margins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Settlement
import OAI.NumberTheory.BirchSwinnertonDyer.Audio

/-!
# Exponential tails; log-products and finite changes
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open BSD.Sonar Cut

local notation "γ" => Real.eulerMascheroniConstant

variable {a : ℝ} {f : FinitePrime K → ℝ}

lemma size_exp (a : ℝ) (v : FinitePrime K) :
    sizeAt a v = exp (a * level v) := by
  rw [sizeAt, Real.rpow_def_of_pos (qp v), mul_comm]
  rfl

lemma size_summable (p : a < -1) : Summable (sizeAt (K:=K) a) := by
  unfold sizeAt
  simpa using (band K).summable_q (σ := -a) (by linarith)

lemma Fee.size (a : ℝ) : Fee a (sizeAt (K:=K) a) := Asymptotics.isBigO_refl _ _

lemma Fee.summable (h : Fee a f) (p : a < -1) : Summable f := by
  obtain ⟨C,d⟩ := Asymptotics.IsBigO.bound h
  exact ((size_summable p).norm.mul_left C).of_norm_bounded_eventually d

lemma Fee.runoff (h : Fee a f) (p : a < -1) :
    Cools (fun y => front level f y - ∑' v, f v) := by
  obtain ⟨η,hη,e⟩ := exists_between (show 0 < -1-a by linarith)
  have j := (h.mul (.size η)).summable (by linarith)
  refine ⟨η,hη, .of_bound (∑' v, ‖f v * sizeAt η v‖) (.of_forall fun y => ?_)⟩
  rw [Real.norm_of_nonneg (exp_pos _).le]
  refine (((levels K).front_sum _ _).sub (h.summable p).hasSum).norm_le_of_bounded
    (j.norm.hasSum.mul_right (exp (-η*y))) (fun v => ?_)
  split
  · rw [sub_self,norm_zero]
    positivity
  · rw [zero_sub,norm_neg,norm_mul,Real.norm_of_nonneg (size_pos ..).le,size_exp,
      mul_assoc,← exp_add]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr (by nlinarith))

lemma absolute_of_logs (p : ∀ v, 0 < f v) {c : ℝ}
    (h : HasSum (fun v => log (f v)) c) :
    Absolute f ∧ (∏' v, f v) = exp c := by
  have j : HasProd f (exp c) := h.rexp.congr_fun fun v => (exp_log (p v)).symm
  refine ⟨⟨?_,j.multipliable, j.tprod_eq.symm ▸ exp_pos c⟩, j.tprod_eq⟩
  refine (h.summable.norm.mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [h.summable.tendsto_cofinite_zero.abs.eventually
    (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with v hv
  have k := abs_exp_sub_one_le hv
  rw [exp_log (p v)] at k
  rwa [Real.norm_of_nonneg (abs_nonneg _)]

variable {T : Finset (FinitePrime K)}

lemma log_subtotal (p : ∀ v ∉ T, 0 < f v) (y) :
    log (subtotal T f y) = front level (fun v => log (off T f v)) y := by
  rw [subtotal_exp p, log_exp]

lemma eventually_log_subtotal (p : ∀ v ∉ T, 0 < f v) :
    ∀ᶠ y in atTop,
      log (subtotal T f y) =
        front level (fun v => log (f v)) y - ∑ v ∈ T, log (f v) := by
  have e : ∀ᶠ y in atTop, ∀ v ∈ T, level v ≤ y :=
    (eventually_all_finset T).mpr (fun _ _ => eventually_ge_atTop _)
  filter_upwards [e] with y hy
  rw [log_subtotal p,(levels K).front_self,(levels K).front_self,
    show ∀ a b c : ℝ, a = b - c ↔ c = b - a by intros; constructor <;> intro <;> linarith,
    ← Finset.sum_sub_distrib]
  have sub : T ⊆ (levels K).top y := fun _ h => (levels K).mem_top.mpr (hy _ h)
  rw [← Finset.sum_subset sub (f := fun v => log (f v) - log (off T f v))]
  · exact Finset.sum_congr rfl (fun v hv => by simp [off,hv])
  · exact fun v _ hv => by simp [off,hv]

lemma change_primes {A : Points K} (ha : A.IsAV)
    {U : Finset (FinitePrime K)} (p : ∀ v ∉ T, 0 < f v) (r : ∀ v ∉ U, 0 < f v)
    {m C} (h : Asymptotic T f A m C) :
    ∃ D, Asymptotic U f A m D := by
  let a := (∑ v ∈ T, log (f v)) - ∑ v ∈ U, log (f v)
  refine ⟨exp (log C + a), settle ha r (exp_pos _) (Cools.congr h.logs ?_)⟩
  filter_upwards [eventually_log_subtotal p,eventually_log_subtotal r] with y hy ky
  rw [log_exp,hy,ky]
  unfold a
  ring

lemma away (T : Finset (FinitePrime K)) :
    ∀ᶠ v in cofinite, v ∉ T :=
  eventually_cofinite.mpr ((T.finite_toSet).subset fun _ h => not_not.mp h)

lemma off_large {P : FinitePrime K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ T : Finset (FinitePrime K) in atTop, ∀ v ∉ T, P v := by
  have k := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop k.toFinset] with T ht v hv
  by_contra e
  exact hv (ht (k.mem_toFinset.mpr e))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
