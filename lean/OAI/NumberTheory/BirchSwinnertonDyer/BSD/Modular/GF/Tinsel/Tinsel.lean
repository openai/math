module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateAnalytic
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Theta products for a complex Tate parameter

One-sided products (`veil`), theta products (`fan`) and their Euler log
derivatives (`lveil`, `lfan`). And the identification
of a quotient of theta products with the abscissa difference (`clasp`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Tinsel

open BSD.Modular GF Ell.Tate
open UpperHalfPlane Filter Topology

/-! ## One-sided products -/

def veil (q x : ℂ) := ∏' n : ℕ, (1 - q^n * x)

section
variable {q x : ℂ}

lemma veil_zero (q) : veil q 0 = 1 := by simp [veil]

private lemma vsum (hq : ‖q‖ < 1) (x : ℂ) :
    Summable (fun n : ℕ => ‖-(q ^ n * x)‖) := by
  simpa using (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖x‖

lemma veil_prod (hq : ‖q‖ < 1) (x : ℂ) :
    HasProd (fun n : ℕ => 1 - q^n * x) (veil q x) :=
  (multipliable_one_add_of_summable (vsum hq x)).hasProd

lemma veil_ne (h : OK q x) : veil q x ≠ 0 :=
  tprod_one_add_ne_zero_of_summable (fun i => sub_ne_zero.mpr (h.2 i).symm) (vsum h.1 x)

lemma veil_step (hq : ‖q‖ < 1) (x) :
    veil q x = (1-x) * veil q (q*x) := by
  rw [veil,tprod_eq_zero_mul']
  · simp [pow_succ,mul_assoc,veil]
  · simpa [pow_succ,mul_assoc] using (veil_prod hq (q*x)).multipliable

lemma diff_veil (hq : ‖q‖ < 1) : Differentiable ℂ (veil q) := by
  intro x
  let b := ‖x‖ + 1
  have o : IsOpen {y : ℂ | ‖y‖ < b} := isOpen_lt continuous_norm continuous_const
  have h := ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right b).hasProdLocallyUniformlyOn_one_add (f := fun n y => -(q^n * y)) o
    (.of_forall fun n y hy => by
      rw [norm_neg,norm_mul,norm_pow]; gcongr; exact (show ‖y‖ < b from hy).le)
    (fun n => by fun_prop)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  exact (h.differentiableOn (.of_forall fun _ => by fun_prop) o).differentiableAt
    (o.mem_nhds (lt_add_one ‖x‖))

def lveil (q x : ℂ) := x * deriv (veil q) x / veil q x

lemma lveil_step (h : OK q x) :
    lveil q x = -x / (1-x) + lveil q (q*x) := by
  have d : HasDerivAt (veil q)
      ((-1) * veil q (q*x) + (1-x) * (deriv (veil q) (q*x) * (q*1))) x :=
    (((hasDerivAt_id' x).const_sub 1).mul
      ((diff_veil h.1 (q*x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul q))).congr_of_eventuallyEq
        (.of_forall (veil_step h.1))
  rw [lveil,lveil,d.deriv,veil_step h.1 x]
  have k := veil_ne h
  rw [veil_step h.1, mul_ne_zero_iff] at k
  generalize veil q (q*x) = y at k ⊢
  field_simp [k.1,k.2]

def fan (q x : ℂ) := veil q x * veil q (q * x⁻¹)
def lfan (q x : ℂ) := lveil q x - lveil q (q * x⁻¹)

end

section
variable {q x : ℂ}

lemma continuousAt_veil (hq : ‖q‖ < 1) :
    ContinuousAt (fun z : ℂ × ℂ => veil z.1 z.2) (q,x) := by
  obtain ⟨r,rq,r1⟩ := exists_between hq
  let R := ‖x‖ + 1
  have hp := ((summable_geometric_of_lt_one ((norm_nonneg _).trans rq.le) r1).mul_right R)
  have hs : IsOpen {z : ℂ × ℂ | ‖z.1‖ < r ∧ ‖z.2‖ < R} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have h := hp.hasProdLocallyUniformlyOn_one_add
    (f := fun n (z : ℂ × ℂ) => -(z.1^n * z.2)) hs
    (.of_forall fun n z hz => by
      rw [norm_neg,norm_mul,norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.1.le n)
        hz.2.le (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hz.1.le) n))
    (fun _ => by fun_prop)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  exact (h.continuousOn (.of_forall fun _ => by fun_prop)).continuousAt
    (hs.mem_nhds ⟨rq,lt_add_one _⟩)

lemma hasSum_lveil (h : OK q x) :
    HasSum (fun i : ℕ => -(q^i*x) / (1-q^i*x)) (lveil q x) := by
  have ho i : OK q (q^i*x) := ⟨h.1,fun j => by simpa [pow_add,mul_assoc] using h.2 (j+i)⟩

  have t : Tendsto (fun i : ℕ => q^i*x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.1).mul_const x
  have b : ∀ᶠ i : ℕ in atTop, ‖(1-q^i*x)⁻¹‖ < 2 :=
    (((t.const_sub 1).inv₀ (by simp)).norm).eventually (gt_mem_nhds (by simp))
  have s : Summable (fun i : ℕ => -(q^i*x) / (1-q^i*x)) := by
    refine ((vsum h.1 x).mul_right (2 : ℝ)).of_norm_bounded_eventually_nat ?_
    filter_upwards [b] with i hi
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_left hi.le (norm_nonneg _)
  suffices ∑' i : ℕ, -(q^i*x) / (1-q^i*x) = lveil q x from this ▸ s.hasSum
  have a : ContinuousAt (lveil q) 0 :=
    (continuousAt_id.mul ((diff_veil h.1).analyticAt _).deriv.continuousAt).div
      (((diff_veil h.1) _).continuousAt) (by simp [veil_zero])
  apply tendsto_nhds_unique s.hasSum.tendsto_sum_nat
  have l := (a.tendsto.comp t).const_sub (lveil q x)
  have : lveil q 0 = 0 := by simp [lveil]
  rw [this,sub_zero] at l
  refine l.congr fun n => ?_
  simp only [Function.comp_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,lveil_step (ho n),pow_succ',mul_assoc]
    abel

lemma fan_step (hq : ‖q‖ < 1) (nq : q ≠ 0) (nx : x ≠ 0) :
    fan q (q*x) = fan q x / (-x) := by
  rw [fan, show q * (q*x)⁻¹ = x⁻¹ by field_simp, veil_step hq (x⁻¹),
      fan,veil_step hq x]
  field_simp
  ring

lemma fan_translate (hq : ‖q‖ < 1) (nq : q ≠ 0) (nx : x ≠ 0) (n : ℕ) :
    fan q (q^n*x) = fan q x / ((-x)^n * q^(n.choose 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,fan_step hq nq (mul_ne_zero (pow_ne_zero _ nq) nx), ih,
      div_div, Nat.choose, Nat.choose_one_right,pow_succ,pow_add]
    ring

lemma lfan_step (nq : q ≠ 0) (nx : x ≠ 0) (h : OK q x)
    (k : OK q (x⁻¹)) : lfan q (q*x) = lfan q x - 1 := by
  rw [lfan,show q * (q*x)⁻¹ = x⁻¹ by field_simp,lveil_step k,lfan,lveil_step h]
  suffices -(x⁻¹) / (1-x⁻¹) + -x / (1-x) = 1 by linear_combination -(this)
  rw [show 1-x⁻¹ = -(1-x)/x by field_simp;ring]
  field_simp [h.ne]; ring

end

/-! ## Elliptic product -/

local notation "e" => Ell.Tate.v

variable (τ : ℍ)

def silk (w : ℂ) := fan (q τ) (e w)

lemma silk_eq (w) : silk τ w = veil (q τ) (e w) * veil (q τ) (q τ * e (-w)) := by
  rw [silk,fan,v_neg]

lemma silk_ne {w} (h : w ∉ Ell.lattice τ) : silk τ w ≠ 0 := by
  rw [silk_eq]
  exact mul_ne_zero (veil_ne (ok_v h)) (veil_ne (ok_w h))

lemma silk_deriv {w} (h : w ∉ Ell.lattice τ) :
    HasDerivAt (silk τ) (silk τ w * (rho * lfan (q τ) (e w))) w := by
  rw [funext (silk_eq τ)]
  convert! ((diff_veil (qnorm τ) _).hasDerivAt.comp w (deriv_v w)).mul
    ((diff_veil (qnorm τ) _).hasDerivAt.comp w ((deriv_v _).comp w
        (hasDerivAt_id' w).neg |>.const_mul (q τ))) using 1
  rw [lfan,lveil,lveil, ← v_neg]
  dsimp
  field_simp [veil_ne (ok_v h),veil_ne (ok_w h)]; ring

lemma a_silk (w) : AnalyticAt ℂ (silk τ) w := by
  rw [funext (silk_eq τ)]
  unfold Ell.Tate.v
  exact ((diff_veil (qnorm τ)).analyticAt _ |>.comp (by fun_prop)).mul
    ((diff_veil (qnorm τ)).analyticAt _ |>.comp (by fun_prop))

lemma silk_step (w) :
    silk τ (w+τ) = silk τ w / (-e w) := by
  rw [silk,v_add,mul_comm (e w)]
  exact fan_step (qnorm τ) (v_ne _) (v_ne w)

lemma lfan_add (w) (hw : w ∉ Ell.lattice τ) :
    lfan (q τ) (e (w+τ)) = lfan (q τ) (e w) - 1 := by
  rw [v_add,mul_comm]
  exact lfan_step (v_ne _) (v_ne _) (ok_v hw) (by rw [← v_neg]; exact ok_v (by simpa))

lemma silk_zero : silk τ 0 = 0 := by
  rw [silk_eq,v_zero,veil_step (qnorm τ) 1];simp

lemma silk_deriv_zero :
    HasDerivAt (silk τ) (-rho * (veil (q τ) (q τ))^2) 0 := by
  have t := (diff_veil (qnorm τ)).analyticAt
  have d₁ : DifferentiableAt ℂ (fun w => veil (q τ) (q τ * e w)) 0 :=
    ((t _).comp (by unfold Ell.Tate.v; fun_prop)).differentiableAt
  have d₂ : DifferentiableAt ℂ (fun w => veil (q τ) (q τ * e (-w))) 0 :=
    ((t _).comp (by unfold Ell.Tate.v; fun_prop)).differentiableAt
  have d := ((((deriv_v 0).const_sub 1).mul d₁.hasDerivAt).mul d₂.hasDerivAt).congr_of_eventuallyEq
    (f₁ := silk τ) (.of_forall fun w => by
      dsimp; rw [silk_eq,veil_step (qnorm τ) (e w)])
  simpa [v_zero,pow_two,mul_assoc] using d

lemma silk_neg (w) :
    silk τ (-w) = silk τ w / (-e w) := by
  rw [silk_eq,silk_eq,v_neg,neg_neg,veil_step (qnorm τ) ((e w)⁻¹),
    veil_step (qnorm τ) (e w)]
  field_simp [v_ne]; ring

lemma silk_periodic_one : Function.Periodic (silk τ) 1 := by
  intro w; simp [silk,v_add,v_one]

/-! ## Identification with differences of abscissas -/

private lemma periodic_constant {f : ℂ → ℂ}
    (a : ∀ w, w ∉ Ell.lattice τ → AnalyticAt ℂ f w)
    (per : ∀ u ∈ Ell.lattice τ, Function.Periodic f u)
    (even : ∀ w, f (-w) = f w)
    (b : AnalyticAt ℂ (fun w => w^2 * f w) 0)
    {t w} (ht : t ∉ Ell.lattice τ) (hw : w ∉ Ell.lattice τ) :
    f w = f t := by
  classical
  let g := dslope (fun w => w^2 * f w) 0
  let h := dslope g 0
  have ah : AnalyticAt ℂ h 0 := by
    obtain ⟨_,p⟩ := b
    exact ⟨_,p.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope⟩
  let F (z : ℂ) := if z ∈ Ell.lattice τ then h 0 else f z
  have aF : AnalyticAt ℂ F 0 := by
    have ah' : AnalyticAt ℂ (fun z => h (-z)) 0 :=
      ((neg_zero (G := ℂ)).symm ▸ ah).comp analyticAt_id.neg
    refine ((ah.add ah').div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)).congr ?_
    filter_upwards [(Ell.pair τ).compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases r : z = 0
    · simp [r,F]
    dsimp [F,h,g]
    rw [_root_.ite_eq_right (show _ ∉ Ell.lattice τ from fun n => hz ⟨n,r⟩)]
    simp [dslope_of_ne,r,even,slope]
    field_simp
    ring

  have p z u (hu : u ∈ Ell.lattice τ) : F (z+u) = F z := by
    simp only [F,add_mem_cancel_right hu,per u hu z]
  -- Same Liouville step as Tate.x_formula
  have d : Differentiable ℂ F := by
    intro z
    apply AnalyticAt.differentiableAt
    by_cases k : z ∈ Ell.lattice τ
    · have b : AnalyticAt ℂ F (z-z) := by simpa
      exact (b.comp (f := (· - z)) (analyticAt_id.sub analyticAt_const)).congr
        (.of_forall fun u => by simpa using (p (u-z) z k).symm)
    · refine (a z k).congr ?_
      filter_upwards [(Ell.pair τ).isClosed_lattice.isOpen_compl.mem_nhds k] with u hu
      exact (_root_.ite_eq_right hu).symm
  have k := IsZLattice.isCompact_range_of_periodic (Ell.lattice τ) F d.continuous p
  simpa [F,hw,ht] using d.apply_eq_apply_of_bounded k.isBounded w t

private def ratio (t w : ℂ) :=
  silk τ (w-t) * silk τ (w+t) / silk τ w ^ 2

private lemma pair_div (t w : ℂ) :
    (silk τ (w-t) / -e (w-t)) * (silk τ (w+t) / -e (w+t)) /
      (silk τ w / -e w)^2 = ratio τ t w := by
  rw [ratio,div_mul_div_comm,div_pow, show (-e (w-t)) * (-e (w+t)) = (-e w)^2 by
    rw [sub_eq_add_neg,v_add,v_add,v_neg]
    field_simp [v_ne]]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ (neg_ne_zero.mpr (v_ne _)))]

private lemma ratio_neg (t w : ℂ) : ratio τ t (-w) = ratio τ t w := by
  rw [ratio, show -w-t = -(w+t) by abel, show -w+t = -(w-t) by abel,
      silk_neg,silk_neg,silk_neg,mul_comm]
  exact pair_div ..

private lemma ratio_period (t : ℂ) {z : ℂ} (h : z ∈ Ell.lattice τ) :
    Function.Periodic (ratio τ t) z := by
  have a : Function.Periodic (ratio τ t) 1 := fun w => by
    unfold ratio
    rw [add_sub_right_comm,add_right_comm w]
    rw [silk_periodic_one,silk_periodic_one,silk_periodic_one]
  have b : Function.Periodic (ratio τ t) (τ : ℂ) := fun w => by
    rw [ratio,add_sub_right_comm,add_right_comm w,silk_step,silk_step,silk_step,pair_div]
  obtain ⟨m,n,rfl⟩ := Ell.mem_lattice.mp h
  simpa using (b.zsmul m).add_period (a.zsmul n)

lemma clasp {t w} (ht : t ∉ Ell.lattice τ) (hw : w ∉ Ell.lattice τ) :
    Ell.x τ w - Ell.x τ t =
      (-e t * veil (q τ) (q τ)^4 / silk τ t^2) *
      (silk τ (w-t) * silk τ (w+t) / silk τ w^2) := by
  let C := -e t * veil (q τ) (q τ)^4 / silk τ t^2
  change _ = C * ratio τ t w
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  have r : ratio τ t t = 0 := by simp [ratio,silk_zero]
  suffices Ell.x τ w - C * ratio τ t w = Ell.x τ t - C * ratio τ t t by simpa [r]
  have a z : AnalyticAt ℂ (fun w => silk τ (w-t) * silk τ (w+t)) z :=
    (AnalyticAt.comp (g := silk τ) (a_silk τ _) (analyticAt_id.sub analyticAt_const)).mul
      (AnalyticAt.comp (g := silk τ) (a_silk τ _) (analyticAt_id.add analyticAt_const))
  apply periodic_constant τ (f := fun w => Ell.x τ w - C * ratio τ t w) _ _ _ _ ht hw
  · exact fun z hz => (Ell.analytic_x hz).sub <| analyticAt_const.mul
      ((a z).div ((a_silk τ z).pow 2) (pow_ne_zero _ (silk_ne τ hz)))
  · intro z hz u; dsimp; rw [ratio_period τ _ hz u, Ell.x_eq (w := u) (show _ ∈ Ell.lattice τ by simpa)]
  · intro u; rw [Ell.x_neg,ratio_neg]

  · let s := dslope (silk τ) 0
    have s0 : s 0 = -rho * veil (q τ) (q τ)^2 := by
      unfold s; rw [dslope_same,(silk_deriv_zero τ).deriv]
    have as' : AnalyticAt ℂ s 0 := by
      obtain ⟨_,p⟩ := a_silk τ 0
      exact ⟨_,p.has_fpower_series_dslope_fslope⟩
    have n := veil_ne (ok_q τ)
    have ns : s 0 ≠ 0 := by simp [s0,n,rho_ne]
    have b := (Ell.pair τ).analyticAt_weierstrassPExcept 0
    refine ((show AnalyticAt ℂ
      (fun z => (z^2 * (Ell.pair τ).weierstrassPExcept 0 z + 1) / rho^2) 0 from
        (((analyticAt_id.pow 2).mul b).add analyticAt_const).div analyticAt_const
          (pow_ne_zero _ rho_ne)).sub
      (analyticAt_const (v := C) |>.mul ((a 0).div (as'.pow 2) (pow_ne_zero _ ns)))).congr ?_
    filter_upwards [as'.continuousAt.eventually_ne ns] with z nz
    dsimp
    by_cases hz : z = 0
    · subst z
      rw [s0,zero_sub,zero_add,silk_neg]
      unfold C
      field_simp [rho_ne,n,v_ne,silk_ne τ ht]
      ring
    · have t0 : silk τ z = z * s z := by
        simpa [s,silk_zero] using (sub_smul_dslope (silk τ) 0 z).symm
      rw [ratio,t0,Ell.x, ← PeriodPair.weierstrassPExcept_add _ 0]
      simp
      field_simp [rho_ne]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Tinsel
