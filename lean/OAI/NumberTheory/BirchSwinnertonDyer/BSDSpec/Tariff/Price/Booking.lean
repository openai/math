module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Maturity
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting

/-!
# Booking the constant and assembling the asymptotic
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open BSD.Sonar Cut

local notation "γ" => Real.eulerMascheroniConstant

private lemma log_fee {a : ℝ} {f : FinitePrime K → ℝ} (h : Fee a f) (p : a < 0) :
    Fee (a+a) (fun v => log (1 + f v) - f v) := by
  refine Asymptotics.IsBigO.trans (.of_bound 1 ?_) (h.mul h)
  filter_upwards [(h.tends p).abs.eventually (ge_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))]
    with v hv
  have k : 0 ≤ 1 + f v := by linarith [neg_le_abs (f v)]
  rw [one_mul,← Complex.norm_real, Complex.ofReal_sub,Complex.ofReal_log k,
    Complex.ofReal_add,Complex.ofReal_one,norm_mul, ← sq, ← Complex.norm_real (f v)]
  exact disk (by simpa using hv)

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {d : ℕ} {δ : FinitePrime K → ℝ} {A : Points K} {W : Invoice K}

namespace Valid

variable (h : Valid d δ A ℓ W)
include h

private lemma drip_pos (v : FinitePrime K) : 0 < drip A v := h.av.normalized_pos _ one_pos

private lemma drip_inv : Fee 0 (fun v => (drip A v)⁻¹) := by
  have j : Tendsto (drip A) cofinite (𝓝 1) := by
    simpa using ((drip_fee h.av).tends (by norm_num)).add_const 1
  apply Asymptotics.IsBigO.of_bound 2
  simpa [sizeAt] using (j.inv₀ one_ne_zero).norm.eventually
    (ge_mem_nhds (show ‖(1:ℝ)⁻¹‖ < 2 by norm_num))

private lemma local_cancellation :
    Fee (-3/2) (fun v => log (δ v / drip A v) + tollR W v) := by
  let x v := (δ v - drip A v) * (drip A v)⁻¹
  have u : Fee (-1) x := (h.difference.mul h.drip_inv).relax (by norm_num)
  refine ((((log_fee u (by norm_num)).relax ?_).sub
    ((u.mul (drip_fee h.av)).relax ?_)).add h.error_fee.re).congr
      (.of_forall fun v => ?_)
  · norm_num
  · norm_num
  · dsimp only
    have k := h.drip_pos v
    have i : x v * drip A v = δ v - drip A v :=
      inv_mul_cancel_right₀ k.ne' _
    have e : δ v / drip A v = 1 + x v := by rw [div_eq_iff k.ne',add_mul,i]; ring
    rw [e,mul_sub,i, Complex.add_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re,tollR]
    ring

variable {T : Finset (FinitePrime K)}

private lemma cost_pos (p : ∀ v ∉ T, 0 < δ v) (b : ∀ v ∉ T, Bright W v) :
    ∀ v, 0 < cost (canonical K) W T δ A v :=
  off_pos (fun v hv => div_pos (mul_pos (p v hv) ((b v hv).pos le_rfl)) (h.drip_pos v))

variable (p : ∀ v ∉ T, 0 < δ v) (b : ∀ v ∉ T, Bright W v)
include p b

private lemma log_cost (v) :
    log (cost (canonical K) W T δ A v) =
      log (off T δ v) + log (off T (factor (canonical K) W 0) v) -
        log (off T (drip A) v) := by
  unfold cost off
  split
  · simp
  · rename_i hv
    have j := p v hv
    have k := (b v hv).pos le_rfl
    change log (δ v * factor (canonical K) W 0 v / drip A v) = _
    rw [log_div (by positivity) (h.drip_pos v).ne',log_mul j.ne' k.ne']

private lemma cost_fee :
    Fee (-3/2) (fun v => log (cost (canonical K) W T δ A v)) := by
  refine (h.local_cancellation.add ((margin_fee h 0 le_rfl).relax (by norm_num))).congr ?_
  filter_upwards [away T] with v hv
  rw [h.log_cost p b, log_div (p v hv).ne' (h.drip_pos v).ne']
  simp only [off,hv,_root_.ite_false,margin,sizeAt,neg_zero,rpow_zero]
  ring

private lemma paid :
    Absolute (cost (canonical K) W T δ A) ∧
    Cools (fun y =>
      front level (fun v => log (cost (canonical K) W T δ A v)) y -
      log (∏' v, cost (canonical K) W T δ A v)) := by
  have j := h.cost_fee p b
  obtain ⟨u,e⟩ := absolute_of_logs (h.cost_pos p b) (j.summable (by norm_num)).hasSum
  refine ⟨u,?_⟩
  simp_rw [e,log_exp]
  exact j.runoff (by norm_num)

private lemma front_cost (y) :
    front level (fun v => log (cost (canonical K) W T δ A v)) y =
      log (subtotal T δ y) + log (subtotal T (factor (canonical K) W 0) y)
        - log (subtotal T (drip A) y) := by
  rw [log_subtotal p, log_subtotal (fun v hv => (b v hv).pos le_rfl),
    log_subtotal (T:=T) (fun v _ => h.drip_pos v)]
  simp only [(levels K).front_self,h.log_cost p b,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma booking :
    ∃ H, Mertens (canonical K) W T (multiplicity W ℓ) H ∧
      Absolute (cost (canonical K) W T δ A) ∧
      Asymptotic T δ A (multiplicity W ℓ)
        (constant (canonical K) W T δ A (multiplicity W ℓ) H) := by
  obtain ⟨H,m⟩ := h.mertens b
  obtain ⟨u,j⟩ := h.paid p b
  have k := av_scale h.av
  have hp := m.positive
  have a : ∀ v ∈ T, 0 < A.normalized v 1 := fun v _ => h.drip_pos v
  have tp := Finset.prod_pos a
  have up := u.positive
  refine ⟨H,m,u, settle h.av p (by unfold constant; positivity)
    ((j.sub m.formula).congr ?_)⟩
  filter_upwards [eventually_log_subtotal (T:=T) (fun v _ => h.drip_pos v)]
    with y hy
  rw [h.front_cost p b, hy, log_product h.av, constant, log_mul (by positivity) up.ne',
    log_div (by positivity) (by positivity), log_mul k.ne' (by positivity),
    log_mul hp.ne' tp.ne',log_prod (fun v hv => (a v hv).ne'),log_exp]
  unfold drip
  ring

omit p b in
theorem bill : Bill (canonical K) d δ A ℓ W := by
  have j := (off_large h.positive).and (off_large h.bright)
  refine ⟨h.distance,h.recovery,h.alt_charge,h.curve_charge,h.positive,fun U r => ?_,
    j.mono (fun _ k => h.booking k.1 k.2)⟩
  obtain ⟨S,p',b'⟩ := j.exists
  obtain ⟨_,_,_,i⟩ := h.booking p' b'
  exact change_primes h.av p' r i

end Valid

theorem booked : Price canonical :=
  fun _ _ _ => ⟨fun _ _ _ hv => Charged.reads hv, fun _ _ => isogeny, fun _ => dim_zero,
    fun _ _ _ _ _ _ => Valid.bill⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
