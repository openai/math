module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.TC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma

/-!
# Gamma coefficients

The recurrence and the fact that coefficients of orders ≥ 2 tend to zero as we
move the center to the right: Cauchy estimate on digamma.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder

private def phi (a : ℕ) (z : ℂ) := (a:ℂ)+1-z
private def seq (a : ℕ) := lc (fun z => Gamma (phi a z))
private theorem phi_pos (a : ℕ) : 0 < (phi a 0).re := by
  simp [phi]; positivity

private theorem gammaAna {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gamma s := by
  refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) ?_
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
  intro z hz
  refine (differentiableAt_Gamma _ ?_).differentiableWithinAt
  intro m h
  change 0 < z.re at hz
  rw [h, neg_re, natCast_re] at hz
  linarith

theorem unit_gamma (a : ℕ) (c : ℂ) :
    UnitG (fun z => Gamma (a+1-c*z)) := by
  constructor
  · simpa [Gamma_nat_eq_factorial] using Nat.factorial_pos a
  · exact (gammaAna (by simpa [phi] using phi_pos a)).comp (by fun_prop)

private theorem unit_base (a : ℕ) : UnitG (fun z => Gamma (phi a z)) := by
  simpa [phi] using unit_gamma a 1

private theorem step (a n : ℕ) (hn : 0 < n) :
    seq (a+1) n = -(1/((a:ℂ)+1))^n / n + seq a n := by
  have h : (fun z => Gamma (phi (a+1) z)) =ᶠ[𝓝 0]
      fun z => (a+1-1*z) * Gamma (phi a z) := by
    have hc : Continuous (phi a) := by unfold phi; fun_prop
    filter_upwards [hc.continuousAt.eventually_ne
      (show phi a 0 ≠ 0 from by simp [phi]; exact_mod_cast a.succ_ne_zero)] with z hz
    rw [show phi (a+1) z = phi a z + 1 by unfold phi; push_cast; ring, Gamma_add_one _ hz]
    rw [one_mul]; rfl
  have ha : 0 < (a:ℂ)+1 := by exact_mod_cast a.succ_pos
  unfold seq
  rw [lc_congr h, lc_mul (.affine ha 1) (unit_base a), lc_affine ha 1 n hn]

private def psi (a : ℕ) (z : ℂ) := (-1) * logDeriv Gamma (phi a z)

private theorem dseq (a n : ℕ) : seq a (n+1) = tc (psi a) n / (n+1) := by
  unfold seq lc
  rw [tc_succ]
  suffices deriv (fun z => log (Gamma (phi a z))) =ᶠ[𝓝 0] psi a by rw [tc_congr this]
  have hc : Continuous (phi a) := by unfold phi; fun_prop
  filter_upwards [(unit_base a).analytic.continuousAt
      (isOpen_slitPlane.mem_nhds (unit_base a).slit),
    (continuous_re.comp hc).continuousAt.eventually (lt_mem_nhds (phi_pos a))] with z hz hz'
  have dφ : HasDerivAt (phi a) (-1) z := (hasDerivAt_id' z).const_sub _
  unfold psi
  rw [logDeriv_apply]
  have dg := (gammaAna hz').differentiableAt.hasDerivAt.comp z dφ
  exact (dg.clog hz).deriv.trans (by simp [div_eq_mul_inv])

private theorem decay (n : ℕ) (hn : 0 < n) :
    Tendsto (fun a => tc (psi a) n) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := BSD.P1.norm_logDeriv_Gammaℝ_le_log_norm 2 (by norm_num)
  let L := ‖log Real.pi‖
  have lim : Tendsto (fun a : ℕ => (2*(C*Real.log (8*(a:ℝ))) + L) / a) atTop (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<8))
    convert! (hl.const_mul (16*C)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := L)) using 1
    · ext a
      simp only [Function.comp_apply, id_eq, div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop 1] with a ha
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : 0 < (a:ℝ) := by linarith
  have hp (z : ℂ) (hz : ‖z‖ ≤ a) : 1 ≤ (phi a z).re := by
    simp [phi]; linarith [re_le_norm z]
  have hd : DifferentiableOn ℂ (psi a) (Metric.closedBall 0 (a:ℝ)) := by
    intro z hz
    have he := zero_lt_one.trans_le (hp z (by simpa using hz))
    have hg := gammaAna he
    have an : AnalyticAt ℂ (logDeriv Gamma) (phi a z) :=
      hg.deriv.div hg (Gamma_ne_zero_of_re_pos he)
    exact ((an.differentiableAt.comp z
        (show DifferentiableAt ℂ (phi a) z by unfold phi; fun_prop)).const_mul _).differentiableWithinAt
  have bd (z : ℂ) (hz : z ∈ Metric.sphere 0 (a:ℝ)) :
      ‖psi a z‖ ≤ 2*(C*Real.log (8*(a:ℝ))) + L := by
    have hz' : ‖z‖ = a := by simpa using hz
    have hw : 2 ≤ (2*phi a z).re := by simp; linarith [hp z hz'.le]
    have eq := BSD.P1.logDeriv_Gammaℝ (z := 2*phi a z) (by linarith)
    rw [show 2*phi a z/2 = phi a z by ring] at eq
    rw [show psi a z = -(2*logDeriv Gammaℝ (2*phi a z) + log Real.pi) by
          rw [psi, eq]; ring, norm_neg]
    apply (norm_add_le ..).trans
    rw [norm_mul, norm_ofNat]
    apply add_le_add_left
    gcongr
    apply (h _ hw).trans
    gcongr
    rw [norm_mul, norm_ofNat]
    have e := (norm_sub_le ((a:ℂ)+1) z).trans (add_le_add_left (norm_add_le ..) _)
    rw [hz', norm_natCast, norm_one] at e
    unfold phi; linarith
  have hn' : 0 < (n.factorial:ℝ) := by positivity
  have tail := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n ha0
    (hd.diffContOnCl_ball Subset.rfl) bd
  rw [tc, norm_div, norm_natCast]
  refine ((div_le_div_of_nonneg_right tail hn'.le).trans ?_)
  rw [div_right_comm, mul_div_cancel_left₀ _ hn'.ne']
  gcongr
  · have : 0 ≤ Real.log (8*(a:ℝ)) := Real.log_nonneg (by linarith)
    unfold L; positivity
  · exact le_self_pow₀ ha1 hn.ne'

theorem tail_sum (a n : ℕ) (hn : 1 < n) :
    HasSum (fun k : ℕ => 1 / ((a:ℝ)+k+1)^n) (tail a n) := by
  have hs := (summable_nat_add_iff (a+1)).mpr (Real.summable_one_div_nat_pow.mpr hn)
  apply Summable.hasSum
  exact hs.congr fun k => by push_cast; rw [← add_assoc, add_comm (k:ℝ)]

private theorem seq_high (a n : ℕ) (hn : 1 < n) : seq a n = (tail a n:ℂ) / n := by
  have lim : Tendsto (fun k => seq (a+k) n) atTop (𝓝 0) := by
    obtain _|n := n
    · omega
    simp only [dseq]
    have h : Tendsto (fun k => a+k) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat a
    simpa only [Function.comp_def, zero_div] using ((decay n (by omega)).comp h)
      |>.div_const ((n:ℂ)+1)
  have sum := ((hasSum_ofReal.mpr (tail_sum a n hn)).div_const (n:ℂ)).tendsto_sum_nat
  push_cast at sum
  rw [← sub_zero (seq a n)]
  refine tendsto_nhds_unique (lim.const_sub (seq a n)) (sum.congr fun k => ?_)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← add_assoc, step _ _ (by omega), div_pow]
    push_cast; ring

theorem lc_gamma (a : ℕ) (b : ℂ) (n : ℕ) :
    lc (fun z => Gamma (a+1-b*z)) n =
      if n = 0 then (Real.log a.factorial:ℂ)
      else if n = 1 then -b * (harmonic a - Real.eulerMascheroniConstant)
      else b^n/n * tail a n := by
  rcases eq_or_ne n 0 with rfl|hne
  · rw [lc_zero, _root_.ite_eq_left rfl, ofReal_log (by positivity)]
    simp [Gamma_nat_eq_factorial]
  change tc (fun z => log (Gamma (phi a (b*z)))) n = _
  rw [tc_scale (unit_base a).log, _root_.ite_eq_right hne]
  change b^n * seq a n = _
  rcases eq_or_ne n 1 with rfl|h
  · rw [_root_.ite_eq_left rfl, dseq a 0, tc_zero]
    simp only [psi, logDeriv_apply, phi, sub_zero, deriv_Gamma_nat, Gamma_nat_eq_factorial,
      mul_div_cancel_left₀ _ (show (a.factorial:ℂ) ≠ 0 by exact_mod_cast a.factorial_ne_zero)]
    push_cast; ring
  · rw [_root_.ite_eq_right h, seq_high a n (by omega)]
    ring

theorem unit_cpow {a : ℝ} (ha : 0 < a) (b : ℝ) (c : ℂ) :
    UnitG (fun z => (a:ℂ) ^ (b-c*z)) := by
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  constructor
  · simpa [← ofReal_cpow ha.le] using Real.rpow_pos_of_pos ha b
  · simp only [cpow_def_of_ne_zero ha']
    fun_prop

theorem lc_cpow {a : ℝ} (ha : 0 < a) (b : ℝ) (c : ℂ) (n : ℕ) :
    lc (fun z => (a:ℂ) ^ (b-c*z)) n =
      Real.log a * (if n = 0 then (b:ℂ) else if n = 1 then -c else 0) := by
  rw [ofReal_log ha.le]
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [cpow_def_of_ne_zero ha']
  rw [lc_of_exp _ _ (EventuallyEq.refl ..), tc_const_mul, tc_affine]
  · fun_prop
  · simp [← ofReal_log ha.le]

def factor (P : Page) (w : ℂ) := (P.A:ℂ) ^ w * Gamma (1+w)

variable {P : Page}

private theorem subfactor (a : ℕ) (b : ℂ) :
    (fun z => P.factor (a-b*z)) = fun z =>
      (P.A:ℂ) ^ (((a:ℝ):ℂ)-b*z) * Gamma (a+1-b*z) := by
  ext z; unfold factor; push_cast; rw [← add_sub_assoc, add_comm 1]

theorem unit_factor (h : 0 < P.A) (a : ℕ) (b : ℂ) :
    UnitG (fun z => P.factor (a-b*z)) := by
  rw [subfactor]
  exact (unit_cpow h _ _).mul (unit_gamma _ _)

theorem lc_arch (h : 0 < P.A) (a n : ℕ) :
    lc (fun z => P.factor (a-a*z)) n = P.arch a n := by
  rw [subfactor, lc_mul (unit_cpow h _ _) (unit_gamma ..), lc_cpow h, lc_gamma]
  unfold arch
  split_ifs <;> push_cast <;> ring

theorem lc_factor (h : 0 < P.A) (n : ℕ) (hn : 1 < n) :
    lc P.factor n = (-1)^n/n * tail 0 n := by
  rw [show P.factor = fun z => P.factor ((0:ℕ)- -1*z) by ext; simp,
    subfactor, lc_mul (unit_cpow h _ _) (unit_gamma ..), lc_cpow h, lc_gamma]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega]

theorem factor_u (h : 0 < P.A) (z : ℂ) (hz : 0 < 1 + z.re) :
    P.factor z * P.u z = P.H z := by
  have hg : Gamma (1+z) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa)
  have ha : (P.A:ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast h.ne'))
  unfold factor u
  rw [cpow_neg]
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page
