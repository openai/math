module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Luster
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The weight-two Mertens formula
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open BSD.Sonar Cut

local notation "γ" => Real.eulerMascheroniConstant

lemma Fee.re {a : ℝ} {f : FinitePrime K → ℂ} (h : Fee a f) :
    Fee a (fun v => (f v).re) := by
  obtain ⟨C,h⟩ := Asymptotics.IsBigO.bound h
  exact Asymptotics.IsBigO.of_bound C (h.mono fun v hv => (Complex.abs_re_le_norm _).trans hv)

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {d : ℕ} {δ : FinitePrime K → ℝ} {A : Points K} {W : Invoice K}
variable {T : Finset (FinitePrime K)}

open scoped Classical

private def mainPart (W : Invoice K) (T : Finset (FinitePrime K)) (v : FinitePrime K) : ℝ :=
  if v ∈ T then 0 else tollR W v

private def rest (W : Invoice K) (T : Finset (FinitePrime K)) (z : ℝ)
    (v : FinitePrime K) : ℝ :=
  if v ∈ T then 0 else margin W z v

private lemma log_eq (z : ℝ) (v) :
    log (off T (factor (canonical K) W z) v) =
      mainPart W T v * sizeAt (-z) v + rest W T z v := by
  unfold off mainPart rest
  split
  · simp
  · unfold margin
    ring

namespace Valid

variable (h : Valid d δ A ℓ W)
include h

private lemma fee_main :
    Fee (-1) (mainPart W T) := by
  refine h.toll_fee.re.congr ?_
  filter_upwards [away T] with v hv
  rw [mainPart,ite_eq_right hv,tollR]

private lemma annuity :
    ∃ c, Cools fun y => front level (mainPart W T) y - multiplicity W ℓ * log y - c := by
  have g : Fast (fun v => if v ∈ T then 0 else quoteW W v) ((multiplicity W ℓ : ℝ) : ℂ) := by
    rw [Complex.ofReal_intCast]
    exact h.fast.congr ((away T).mono fun _ hv => (ite_eq_right hv).symm)
  apply g.annuity
  intro v
  by_cases hv : v ∈ T <;> simp [hv,mainPart,tollR,toll]

end Valid

private def saving (W : Invoice K) (T : Finset (FinitePrime K)) (z : ℝ) :=
  ∑' v, rest W T z v

lemma margin_fee (h : Valid d δ A ℓ W) (z : ℝ) (hz : 0 ≤ z) :
    Fee (-2) (margin W z) := by
  obtain ⟨C,_,b⟩ := margin_bound W
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [h.bright] with v hv
  rw [Real.norm_of_nonneg (size_pos ..).le]
  exact b v hv z hz

private lemma rest_fee (h : Valid d δ A ℓ W) (z : ℝ) (hz : 0 ≤ z) :
    Fee (-2) (rest W T z) :=
  (margin_fee h z hz).congr ((away T).mono fun _ hv => (ite_eq_right hv).symm)

variable (b : ∀ v ∉ T, Bright W v)
include b

private lemma saving_tends :
    Tendsto (saving W T) (𝓝[>] 0) (𝓝 (saving W T 0)) := by
  obtain ⟨C,p,k⟩ := margin_bound W
  refine tendsto_tsum_of_dominated_convergence
    ((size_summable (a := -2) (by norm_num)).mul_left C) (fun v => ?_) ?_
  · by_cases hv : v ∈ T
    · simp [rest,hv]
    · simpa [rest,hv] using (b v hv).margin_tends
  · filter_upwards [self_mem_nhdsWithin] with z hz v
    unfold rest
    split
    · rw [norm_zero]
      exact mul_nonneg p (size_pos ..).le
    · exact k _ (b _ (by assumption)) z (le_of_lt hz)

namespace Valid

variable (h : Valid d δ A ℓ W)
include h

private lemma wave (z : ℝ) (hz : 0 < z) :
    Absolute (off T (factor (canonical K) W z)) ∧
    abel (canonical K) W T z = exp (collect (mainPart W T) z + saving W T z) := by
  apply absolute_of_logs (off_pos (fun v hv => (b v hv).pos hz.le))
  simp_rw [log_eq]
  exact (h.fee_main.collect_sum hz).add ((rest_fee h z hz.le).summable (by norm_num)).hasSum

theorem mertens :
    ∃ H, Mertens (canonical K) W T (multiplicity W ℓ) H := by
  obtain ⟨c,j⟩ := h.annuity (T:=T)
  refine ⟨exp (c - γ * multiplicity W ℓ + saving W T 0), exp_pos _,
    fun _ hz v hv i => (b v hv i).pos hz, fun z hz => (h.wave b z hz).1, ?_, ?_⟩
  · refine ((pins h.fee_main j).add (saving_tends b)).rexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 < z at hz
    rw [(h.wave b z hz).2, ← exp_log (zpow_pos hz _), log_zpow, ← exp_add]
    congr 1
    ring
  · refine (j.add ((rest_fee (T:=T) h 0 le_rfl).runoff (by norm_num))).congr ?_
    refine .of_forall fun y => ?_
    dsimp only
    rw [log_subtotal (fun v hv => (b v hv).pos le_rfl),log_exp,saving,
      (levels K).front_self, (levels K).front_self, (levels K).front_self]
    simp only [log_eq, neg_zero, sizeAt,rpow_zero,mul_one,Finset.sum_add_distrib]
    ring

end Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
