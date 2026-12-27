module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateSum

/-! # Identification with the Weierstrass functions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate

open Topology Filter UpperHalfPlane

private lemma principal :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = -(1/12) ∧
      ∀ᶠ z in 𝓝 0, z ≠ 0 →
        Complex.exp z / (1 - Complex.exp z)^2 = 1/z^2 + g z := by
  let f (n : ℕ) := (Function.swap dslope 0)^[n] Complex.exp
  have ex : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_hasFPowerSeriesAt_zero
  have an (n) : AnalyticAt ℂ (f n) 0 :=
    ⟨_,ex.has_fpower_series_iterate_dslope_fslope n⟩
  have eq (n) : f n 0 = (n.factorial : ℂ)⁻¹ := by
    unfold f
    rw [← (ex.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1,
      ← FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.coeff_iterate_fslope,zero_add]
    convert NormedSpace.expSeries_apply_eq (𝕂 := ℂ) (1:ℂ) n using 1
    all_goals simp
  have recu (n z) : f n z = (n.factorial : ℂ)⁻¹ + z * f (n+1) z := by
    rw [← eq]
    unfold f
    rw [Function.iterate_succ_apply']
    change _ = f n 0 + z * dslope (f n) 0 z
    linear_combination - sub_smul_dslope (f n) 0 z
  have ne : f 1 0 ≠ 0 := by norm_num [eq]
  refine ⟨fun z ↦ (f 2 z - f 2 z ^ 2 - 2*f 3 z)/(f 1 z)^2,
    (((an 2).sub ((an 2).pow 2)).sub (analyticAt_const.mul (an 3))).div ((an 1).pow 2)
      (pow_ne_zero _ ne), by norm_num [eq,Nat.factorial], ?_⟩
  filter_upwards [(an 1).continuousAt.eventually_ne ne] with z n nz
  have e : Complex.exp z = 1 + z * f 1 z := by simpa [f] using recu 0 z
  rw [e,show 1 - (1 + z * f 1 z) = -(z * f 1 z) by ring]
  field_simp
  rw [recu 1 z,recu 2 z]
  norm_num [Nat.factorial]
  ring

def v (z : ℂ) := Complex.exp (rho*z)
def q (τ : ℍ) := v (τ:ℂ)

lemma v_ne (z) : v z ≠ 0 := Complex.exp_ne_zero _
lemma v_zero : v 0 = 1 := by simp [v]
lemma v_add (z w) : v (z+w) = v z * v w := by simp [v,mul_add,Complex.exp_add]
lemma v_neg (z) : v (-z) = (v z)⁻¹ := by simp [v,Complex.exp_neg]
lemma v_one : v 1 = 1 := by simp [v,rho]

lemma qnorm (τ : ℍ) : ‖q τ‖ < 1 := by
  rw [q,v,rho,Complex.norm_exp,Real.exp_lt_one_iff]
  have := τ.im_pos
  simp
  positivity

variable {τ : ℍ} {z : ℂ}

lemma ok_q (τ : ℍ) : OK (q τ) (q τ) := by
  refine ⟨qnorm τ,fun n e ↦ ?_⟩
  have l := pow_lt_one₀ (norm_nonneg _) (qnorm τ) (n := n+1) (by omega)
  rw [← norm_pow,pow_succ,e,norm_one] at l
  exact lt_irrefl _ l

lemma ok_v (h : z ∉ lattice τ) : OK (q τ) (v z) := by
  refine ⟨qnorm τ,fun n e ↦ h ?_⟩
  rw [q,v,v,← Complex.exp_nat_mul,← Complex.exp_add, Complex.exp_eq_one_iff] at e
  obtain ⟨m,e⟩ := e
  refine mem_lattice.mpr ⟨-(n:ℤ),m,mul_left_cancel₀ rho_ne ?_⟩
  unfold rho at *
  push_cast
  linear_combination - e

lemma ok_w (h : z ∉ lattice τ) : OK (q τ) (q τ * v (-z)) :=
  (ok_v (by simpa)).next

def corr (τ : ℍ) := 1/12 - 2*phi false (q τ) (q τ)

def raw (τ : ℍ) (z : ℂ) :=
  phi false (q τ) (v z) + phi false (q τ) (q τ * v (-z)) + corr τ

private lemma sym (z) : v (-z) / (1-v (-z))^2 = v z / (1-v z)^2 := by
  rw [v_neg,show 1-(v z)⁻¹ = -(1-v z)/(v z) by field_simp [v_ne]; ring,
    div_pow,neg_sq,div_div_eq_mul_div]
  congr 1; field_simp [v_ne]

private lemma period (τ : ℍ) {w} (h : w ∈ lattice τ) : Function.Periodic (raw τ) w := by
  have a : Function.Periodic (raw τ) 1 := fun z ↦ by simp [raw,v_neg,v_add,v_one]
  have b : Function.Periodic (raw τ) (τ:ℂ) := by
    intro z
    have e : q τ * v (-(z + τ)) = v (-z) := by
      rw [q,← v_add]; congr 1; abel
    rw [raw,raw,e,phi_step (qnorm τ) (v (-z)),phi_step (qnorm τ) (v z),
      sym,v_add,mul_comm (v z)]
    unfold q; ring
  obtain ⟨m,n,rfl⟩ := mem_lattice.mp h
  simpa using (b.zsmul m).add_period (a.zsmul n)

lemma deriv_v (z) : HasDerivAt v (rho * v z) z := by
  rw [mul_comm]
  simpa [v] using! ((hasDerivAt_id' z).const_mul rho).cexp

private lemma av {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → ℂ} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun p ↦ v (f p)) x := (analyticAt_const.mul h).cexp

private lemma aq (τ : ℍ) (z : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ q (ofComplex p.1)) ((τ:ℂ),z) := by
  refine av (analyticAt_fst.congr ?_)
  exact (eventuallyEq_coe_comp_ofComplex τ.im_pos).symm.comp_tendsto (continuous_fst.tendsto ((τ:ℂ),z))

private lemma ac (τ : ℍ) (z : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ corr (ofComplex p.1)) ((τ:ℂ),z) :=
  analyticAt_const.sub (analyticAt_const.mul (analytic_phi _ (aq ..) (aq ..) (ok_q _)))

private lemma analytic_raw (h : z ∉ lattice τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ raw (ofComplex p.1) p.2) ((τ:ℂ),z) := by
  refine ((analytic_phi _ (aq τ z) (av analyticAt_snd) ?_).add
    (analytic_phi _ (aq τ z) ((aq τ z).mul (av analyticAt_snd.neg)) ?_)).add (ac ..)
  · simpa using ok_v h
  · simpa using ok_w h

private lemma principal_raw (τ : ℍ) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g ((τ:ℂ),0) ∧ (∀ u, g (u,0) = 0) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → ∀ u, raw (ofComplex u) z = 1/(rho*z)^2 + g (u,z) := by
  obtain ⟨f,a,e,h⟩ := principal
  have ar : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ rho*p.2) ((τ:ℂ),0) :=
    analyticAt_const.mul analyticAt_snd
  refine ⟨fun p ↦ f (rho*p.2) +
    phi false (q (ofComplex p.1)) (q (ofComplex p.1) * v p.2) +
    phi false (q (ofComplex p.1)) (q (ofComplex p.1) * v (-p.2)) + corr (ofComplex p.1),
    ?_,?_,?_⟩
  · refine (((AnalyticAt.comp ?_ ar).add
      (analytic_phi _ (aq τ _) ((aq τ _).mul (av analyticAt_snd)) ?_)).add
        (analytic_phi _ (aq τ _) ((aq τ _).mul (av analyticAt_snd.neg)) ?_)).add (ac ..)
    · simpa
    · simpa [v_zero] using ok_q τ
    · simpa [v_zero] using ok_q τ
  · simp [v_zero,e,corr]
    intro; ring
  · have t : Tendsto (rho * ·) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_const (y := rho) |>.mul continuous_id').tendsto (0:ℂ)
    filter_upwards [t.eventually h] with z hz n u
    rw [raw,phi_step (qnorm _) (v z)]
    unfold v
    rw [hz (mul_ne_zero rho_ne n)]
    ring

theorem x_formula (hz : z ∉ lattice τ) : x τ z = raw τ z := by
  classical
  let f (w) := if w ∈ lattice τ then 0 else x τ w - raw τ w
  have per (u v) (h : v ∈ lattice τ) : f (u+v) = f u := by
    simp only [f,add_mem_cancel_right h,period τ h u,x_eq (show u+v-u ∈ lattice τ by simpa)]
  have a : AnalyticAt ℂ f 0 := by
    obtain ⟨g,ag,e,h⟩ := principal_raw τ
    have b := ((pair τ).analyticAt_weierstrassPExcept 0).div analyticAt_const (pow_ne_zero 2 rho_ne)
    refine (b.sub (ag.comp (f := fun w ↦ ((τ:ℂ),w)) (analyticAt_const.prod analyticAt_id))).congr ?_
    filter_upwards [h,(pair τ).compl_lattice_sdiff_singleton_mem_nhds 0] with w hw nw
    change (pair τ).weierstrassPExcept 0 w / rho^2 - g (τ,w) = f w
    by_cases n : w = 0
    · simp [n,e,f]
    have k : w ∉ lattice τ := fun p ↦ nw ⟨p,n⟩
    have r := hw n τ
    simp only [ofComplex_apply] at r
    rw [show f w = _ from _root_.ite_eq_right k,r,x,← PeriodPair.weierstrassPExcept_add _ 0]
    simp; ring
  have d : Differentiable ℂ f := by
    intro w
    apply AnalyticAt.differentiableAt
    by_cases h : w ∈ lattice τ
    · have b : AnalyticAt ℂ f (w-w) := by simpa
      exact (b.comp (f := (· - w)) (analyticAt_id.sub analyticAt_const)).congr
        (Eventually.of_forall fun u ↦ by simpa using (per (u-w) w h).symm)
    · have r : AnalyticAt ℂ (raw τ) w := by
        have t : AnalyticAt ℂ (fun u ↦ raw (ofComplex (τ:ℂ)) u) w :=
          (analytic_raw h).comp (f := fun u ↦ ((τ:ℂ),u)) (analyticAt_const.prod analyticAt_id)
        simpa using t
      refine ((analytic_x h).sub r).congr ?_
      filter_upwards [(pair τ).isClosed_lattice.isOpen_compl.mem_nhds h] with u hu
      exact (_root_.ite_eq_right hu).symm
  have k := IsZLattice.isCompact_range_of_periodic (lattice τ) f d.continuous per
  simpa [f,hz,sub_eq_zero] using d.apply_eq_apply_of_bounded k.isBounded z 0

theorem y_formula (h : z ∉ lattice τ) : y τ z =
    (phi true (q τ) (v z) - phi true (q τ) (q τ * v (-z)))/2 := by
  have e : x τ =ᶠ[𝓝 z] raw τ := by
    filter_upwards [(pair τ).isClosed_lattice.isOpen_compl.mem_nhds h] with w hw
    exact x_formula hw
  have d := ((deriv_v (-z)).comp (h := (- ·)) z ((hasDerivAt_id' z).neg)).const_mul (q τ)
  have k := ((deriv_x h).congr_of_eventuallyEq e.symm).unique
    ((((deriv_phi (ok_v h)).comp z (deriv_v z)).add
      ((deriv_phi (ok_w h)).comp (h := fun w ↦ q τ * v (-w)) z d)).add_const (corr τ))
  unfold phi
  apply mul_left_cancel₀ rho_ne
  linear_combination k / 2

private lemma change_t (τ : ℍ) (z : ℂ) :
    Tendsto (fun p : ℂ × ℂ ↦ (ofComplex p.1,p.2)) (𝓝 ((τ:ℂ),z)) (𝓝 (τ,z)) := by
  have t : Tendsto ofComplex (𝓝 (τ:ℂ)) (𝓝 τ) := by
    exact isEmbedding_coe.tendsto_nhds_iff.mpr (tendsto_id.congr' (eventuallyEq_coe_comp_ofComplex τ.im_pos).symm)
  exact (t.comp (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto _)

theorem joint_x (h : z ∉ lattice τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ x (ofComplex p.1) p.2) ((τ:ℂ),z) :=
  (analytic_raw h).congr (((change_t τ z).eventually (near_not_mem h)).mono
    fun _ h ↦ (x_formula h).symm)

theorem joint_y (h : z ∉ lattice τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ y (ofComplex p.1) p.2) ((τ:ℂ),z) := by
  have n : (2:ℂ) ≠ 0 := by norm_num
  refine (((analytic_phi true (aq τ z) (av analyticAt_snd) (by simpa using ok_v h)).sub
    (analytic_phi true (aq τ z) ((aq τ z).mul (av analyticAt_snd.neg))
      (by simpa using ok_w h))).div analyticAt_const n).congr ?_
  filter_upwards [(change_t τ z).eventually (near_not_mem h)] with p hp
  exact (y_formula hp).symm

theorem pole (τ : ℍ) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g ((τ:ℂ),0) ∧ g ((τ:ℂ),0) = 0 ∧
      ∀ᶠ p in 𝓝 ((τ:ℂ),(0:ℂ)), x (ofComplex p.1) p.2 = 1/(rho*p.2)^2 + g p := by
  obtain ⟨g,a,e,h⟩ := principal_raw τ
  refine ⟨g,a,e _,?_⟩
  filter_upwards [(change_t τ 0).eventually (near_zero τ),
    (continuous_snd.tendsto ((τ:ℂ),(0:ℂ))).eventually h]
  rintro ⟨u,z⟩ k l
  change z ∈ lattice (ofComplex u) → z = 0 at k
  by_cases n : z = 0
  · subst z; simp [e,x_zero (zero_mem _)]
  exact (x_formula (mt k n)).trans (l n u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate
