module

public import OAI.NumberTheory.BSD.AG.Metric.LeadAPI
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.ShaFiniteness.Section.Split
import OAI.NumberTheory.ShaFiniteness.Jets.Disk
import OAI.NumberTheory.RankCircuits.EC.ArchMetric

/-!
## Leading coefficient bound

We use the canonical fee factorization into a product of deltas.

* At finite places the centered open unit disk suffices. On its
  shell, any such product is at least the value at the origin.
  No bad places to exclude.
* At infinity identify delta with the standard archimedean kernel.
  Then the fee is the norm of an entire function times a
  Gaussian in one coordinate on the cover. Use maximum principle
  on radius comparable to the fraction of zeros removed.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness

namespace Lead

variable (E : Geo)

open Filter Topology ShaFiniteness.Jets

variable {E} {n : ℕ} {f : Pt → ℂ}

lemma cost (hf : f ∈ Sects E 1 n) (w : World) (j : ℕ) (P : Pt) :
    E.delta w P ^ j * feeS E 1 n w f P ≤ supS E (j+n) w (sigmaS^j * f) := by
  rw [← feeS_sigmaS_pow, ← feeS_mul]
  exact feeS_le_supS w (Sects.mul (Sects_sigmaS_pow ..) hf) _

lemma finite (hf : f ∈ Sects E 1 n) (w : World) [Mist.Ultra w.v] (j : ℕ) :
    w.v (f 0) ≤ supS E (j+n) w (sigmaS^j * f) := by
  rcases eq_or_ne f 0 with rfl|hne
  · simp
  let D : Disk E w := ⟨0,1,one_pos,by simp [w.loss_ultra]⟩
  have hzero : 0 ∈ D := D.mem
  obtain ⟨R,-,c,hc,h⟩ := Sects.factor_one hf hne w
  have hlim : Tendsto (E.delta w) D.shell (𝓝 1) := by
    refine D.dist_lim.congr' ?_
    filter_upwards [D.near] with P hP
    rw [D.mem_iff, show D.center = 0 from rfl, sub_zero] at hP
    simp [Disk.dist,D,E.delta_small w hP]
  rw [show w.v (f 0) = 1 ^ j * feeS E 1 n w f 0 by simp [feeS]]
  refine le_of_tendsto ((hlim.pow j).mul_const _) ?_
  have hfac : ∀ᶠ P in D.shell, ∀ i, E.delta w (0-R i) ≤ E.delta w (P-R i) := by
    rw [eventually_all]
    intro i
    by_cases hi : R i ∈ D
    · exact D.delta_shell hzero hi
    filter_upwards [D.near] with P hP
    exact (D.delta_const hi hP).ge
  filter_upwards [hfac] with P hP
  refine le_trans ?_ (cost hf w j P)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (E.delta_nonneg ..) _)
  rw [h,h]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => E.delta_nonneg ..) (fun i _ => hP i)) hc.le

variable (E)

open Real

lemma deltaEq (g : AutC) (P : Pt) :
    E.delta (.inf g) P = E.archD (E.auto g P) := by
  obtain ⟨q,hq,h⟩ := E.arch_transport g
  let w := World.inf g
  have hfac X :
      E.delta w X * exp (E.logN w X) = E.archD (E.auto g X) * exp (q X) := by
    obtain ⟨z,rfl⟩ := pr_surjective X
    exact (E.metric w z).symm.trans (h z)
  obtain ⟨A,hA,b⟩ := E.arch_compare
  have bd (X) :
      E.logN w X - q X ≤ log (E.slack w) + log A ∧
      q X - E.logN w X ≤ log (E.slack w) + log A := by
    rcases eq_or_ne X 0 with rfl|hne
    · rw [E.logN_zero,hq.zero]
      mist only [hA]
    have hr : E.rho w X = ‖E.auto g X‖ := rfl
    mist only [hr,b (E.auto g X),hfac X,hA,E.delta_pos w hne]
  have q1 : Quadratic (fun X => E.logN w X - q X) := by
    intro X Y
    linarith [E.quad w X Y,hq X Y]
  have q2 : Quadratic (fun X => q X - E.logN w X) := by
    intro X Y
    linarith [E.quad w X Y,hq X Y]
  have e : E.logN w P = q P := le_antisymm
    (sub_nonpos.mp (nonpos_of_quadratic q1 (fun X => (bd X).1) P))
    (sub_nonpos.mp (nonpos_of_quadratic q2 (fun X => (bd X).2) P))
  exact mul_right_cancel₀ (exp_pos _).ne' ((hfac P).trans (by rw [e]))

open Transcendence.MixedTate.Elliptic

def κ := π * E.T.tau.im

lemma κ_pos : 0 < κ E := mul_pos pi_pos E.T.tau.im_pos

lemma gauss (z : Z) :
    E.archD (pr z) = ‖E.T.s * theta E.T.tau (E.T.coord z)‖ *
      exp (-(κ E * Z.v z ^ 2)) := by
  apply mul_right_cancel₀ (exp_pos (E.archQ (pr z))).ne'
  rw [← E.archMetric, Theta.sigma, norm_mul, E.exp_archQ, mul_assoc ‖E.T.s * _‖]
  congr 1
  change ‖Complex.exp _ * E.T.gauge _ _‖ = _
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [κ,Theta.coord_def]
  ring

lemma shiftGauss (P : Pt) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z, ‖F (E.T.chart z)‖ =
        E.archD (pr z + P) * exp (κ E * Z.v z ^ 2) := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  let A (t : ℂ) :=
    (2 * π * Complex.I * Z.v x) * (t / E.T.s) - (κ E : ℂ) * (Z.v x : ℂ)^2
  refine ⟨fun t => E.T.s * theta E.T.tau (t / E.T.s + E.T.coord x) *
    Complex.exp (A t), ?_, ?_⟩
  · have h : Differentiable ℂ (theta E.T.tau) :=
      fun _ => (joint_theta _ _).slice.differentiableAt
    unfold A
    fun_prop
  intro z
  rw [norm_mul, Complex.norm_exp, ← map_add, gauss, mul_assoc, ← exp_add]
  simp only [A,Theta.chart_def,mul_div_cancel_left₀ _ E.T.sne,map_add]
  congr 2
  simp [κ,Theta.coord_def,sq]
  ring

variable {E}

lemma hol (hf : f ∈ Sects E 1 n) (g : AutC) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z, ‖F (E.T.chart z)‖ =
        feeS E 1 n (.inf g) f ((E.auto g).symm (pr z)) *
          exp (n * (κ E * Z.v z ^ 2)) := by
  rcases eq_or_ne f 0 with rfl|hne
  · exact ⟨fun _ => 0,differentiable_const _,by simp [feeS]⟩
  obtain ⟨R,-,c,hc,h⟩ := Sects.factor_one hf hne (.inf g)
  choose F d e using fun i => shiftGauss E (-E.auto g (R i))
  refine ⟨fun t => c * ∏ i, F i t, by fun_prop, fun z => ?_⟩
  rw [norm_mul,norm_prod,h,mul_assoc,exp_nat_mul]
  simp only [deltaEq, map_add, map_neg, AddEquiv.apply_symm_apply, e, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_eq_add_neg,
    Complex.norm_real, Real.norm_of_nonneg hc.le]

lemma rectangle (E : Geo) {F : ℂ → ℂ} (d : Differentiable ℂ F)
    {r B : ℝ} (hr : 0 < r) (h : ∀ z : Z, ‖z‖ = r → ‖F (E.T.chart z)‖ ≤ B) :
    ‖F 0‖ ≤ B := by
  let C := E.T.chart.symm
  let U := C ⁻¹' Metric.closedBall 0 r
  have hU : IsCompact U := C.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall ..)
  have h0 : (0 : ℂ) ∈ U := by simpa [U] using hr.le
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hU.isBounded
    ⟨d.differentiableOn, d.continuous.continuousOn⟩ ?_ (subset_closure h0)
  intro t ht
  have hx := C.continuous.frontier_preimage_subset _ ht
  rw [frontier_closedBall _ hr.ne'] at hx
  simpa [C] using h (C t) (by simpa using hx)

lemma arch (hf : f ∈ Sects E 1 n) (g : AutC)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) (j : ℕ) :
    (World.inf g).v (f 0) ≤ exp (n * (κ E * r ^ 2)) *
      (E.slack (.inf g) / r)^j * supS E (j+n) (.inf g) (sigmaS^j * f) := by
  obtain ⟨F,d,e⟩ := hol hf g
  rw [← show ‖F 0‖ = (World.inf g).v (f 0) by simpa [feeS] using e 0]
  refine rectangle E d hr fun z hz => ?_
  let P := (E.auto g).symm (pr z)
  let w := World.inf g
  have hratio : 1 ≤ E.slack w / r * E.delta w P := by
    rw [div_mul_eq_mul_div, one_le_div hr]
    have h : E.rho w P = r := by
      simp only [w,Model.rho_inf,P,AddEquiv.apply_symm_apply,norm_pr (hz.le.trans hr'),hz]
    exact h.ge.trans (E.delta_compare w P).2
  have hb :
      feeS E 1 n w f P ≤
        (E.slack w / r)^j * supS E (j+n) w (sigmaS^j * f) := by
    calc
      _ ≤ (E.slack w / r * E.delta w P)^j * feeS E 1 n w f P :=
        le_mul_of_one_le_left (feeS_nonneg ..) (one_le_pow₀ hratio)
      _ ≤ _ := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left (cost hf w j P) (by mist only [hr])
  rw [e,mul_assoc,mul_comm _ (exp _)]
  refine mul_le_mul ?_ hb (feeS_nonneg ..) (exp_pos _).le
  have hs : Z.v z ^ 2 ≤ r ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_pos hr,← hz,Z.norm_def]
    exact le_max_right ..
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (κ_pos E).le) n.cast_nonneg)

lemma ex_numeric (k S J N : ℝ) (hk : 0 < k) (hS : 1 ≤ S) (hJ : 0 < J) (hN : 0 ≤ N) :
    ∃ r, 0 < r ∧ r ≤ 1/2 ∧
      N * (k * r^2) + J * log (S/r) ≤ (k+log (2*S)+1) * J * log (exp 1 * (J+N) / J) := by
  let t := (J+N) / J
  have ht : 1 ≤ t := (one_le_div hJ).mpr (by linarith)
  have hs : 1 ≤ 2*S := by linarith
  let r := 1/(2*t)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := by unfold r; gcongr; linarith
  refine ⟨r,hr,hr',?_⟩
  have hn : N*r^2 ≤ J := by
    calc
      _ ≤ N*r := mul_le_mul_of_nonneg_left (pow_le_of_le_one hr.le (by linarith) (by decide)) hN
      _ ≤ 2*(J+N)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = J := by unfold r t; field_simp
  rw [show S/r = (2*S)*t by unfold r; rw [one_div, div_inv_eq_mul]; ring, mul_div_assoc (exp 1)]
  change _ ≤ _ * log (exp 1 * t)
  rw [log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity), log_exp]
  linarith only [mul_le_mul_of_nonneg_left hn hk.le,hJ,mul_nonneg hJ.le
    (mul_nonneg (add_nonneg hk.le (log_nonneg hs)) (log_nonneg ht))]

end Lead

open Lead Real

public theorem leadBound : LeadBound where
  bound E := by
    let S := max 2 (E.Cgeo : ℝ)
    have hS : 1 ≤ S := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)
    refine ⟨κ E + log (2*S) + 1,
      add_pos (add_pos_of_pos_of_nonneg (κ_pos E) (log_nonneg (by linarith))) one_pos,
      fun j n w f hf => ?_⟩
    cases w with
    | fin e => rw [World.loss_fin, one_mul]; exact finite hf _ _
    | inf g =>
      rw [World.loss_inf]
      rcases j.eq_zero_or_pos with rfl | hj
      · simpa using eval_le_supS (.inf g) hf 0
      obtain ⟨r,hr,hr',h⟩ := ex_numeric (κ E) S j n (κ_pos E) hS (by positivity) n.cast_nonneg
      refine (arch hf g hr hr' j).trans
        (mul_le_mul_of_nonneg_right ?_ (supS_nonneg ..))
      have h' := exp_le_exp.mpr h
      rw [exp_add, exp_nat_mul (log (S/r)), exp_log (by positivity : 0 < S/r)] at h'
      rw [E.slack_inf]
      exact h'

public lemma fee_continuous {E : Geo} {n : ℕ} {f : Pt → ℂ}
    (hf : f ∈ Sects E 1 n) :
    Continuous (feeS E 1 n (.inf 1) f) := by
  rcases eq_or_ne f 0 with rfl|hne
  · exact (continuous_const (y := (0 : ℝ))).congr (fun P => by simp [feeS])
  obtain ⟨R,-,c,-,h⟩ := Sects.factor_one hf hne (.inf 1)
  have hd : Continuous (E.delta (.inf 1)) :=
    E.archContinuous.congr (fun P => by rw [deltaEq]; simp)
  rw [funext h]
  fun_prop

end OAI.NumberTheory.BSD.AG
