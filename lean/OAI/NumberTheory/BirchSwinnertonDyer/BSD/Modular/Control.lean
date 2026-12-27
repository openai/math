module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Series

/-!
Growth control and slashing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane Filter
open Function.Periodic (qParam)
open scoped ModularForm MatrixGroups Manifold Topology

variable {w : ℝ} {f g : ℍ → ℂ} {a b : ℕ → ℂ}

namespace Controlled

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound (Poly)

theorem const (c : ℂ) : Controlled (fun _ => c) :=
  ⟨mdifferentiable_const,Poly.const _ _⟩

theorem add (hf : Controlled f) (hg : Controlled g) : Controlled (f+g) := by
  refine ⟨hf.holo.add hg.holo,(hf.growth.add hg.growth).of_le' (fun z => ?_)⟩
  rw [abs_norm]
  exact norm_add_le _ _

theorem neg (hf : Controlled f) : Controlled (-f) := by
  refine ⟨hf.holo.neg, ?_⟩
  simpa using hf.growth

theorem sub (hf : Controlled f) (hg : Controlled g) : Controlled (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem mul (hf : Controlled f) (hg : Controlled g) : Controlled (f*g) := by
  refine ⟨hf.holo.mul hg.holo,?_⟩
  simpa using hf.growth.mul hg.growth

theorem smul (hf : Controlled f) (c : ℂ) : Controlled (c • f) :=
  (const c).mul hf

theorem zero : Controlled 0 := const 0

theorem one : Controlled 1 := const 1

theorem pow (hf : Controlled f) (n : ℕ) : Controlled (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Controlled (F i)) : Controlled (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem coe : Controlled (fun z => (z:ℂ)) := by
  refine ⟨mdifferentiable_coe,(Poly.refl _).of_le' (fun z => ?_)⟩
  rw [abs_norm]
  exact le_add_of_nonneg_right (inv_nonneg.mpr z.im_pos.le)

theorem poly_inv_im : Poly radius (fun z => z.im⁻¹) :=
  (Poly.refl _).of_le' (fun z => by
    rw [abs_of_pos (inv_pos.mpr z.im_pos)]
    exact le_add_of_nonneg_left (norm_nonneg _))

variable (γ : GL (Fin 2) ℝ)

theorem controlled_denom : Controlled (fun z => denom γ z) :=
  ((const _).mul coe).add (const _)

theorem poly_inv_denom : Poly radius (fun z => ‖denom γ z‖⁻¹) := by
  by_cases h : γ.val 1 0 = 0
  · simp only [denom,h,Complex.ofReal_zero,zero_mul,zero_add]
    exact Poly.const _ _
  refine ((Poly.const _ |γ.val 1 0|⁻¹).mul poly_inv_im).of_le' (fun z => ?_)
  rw [abs_inv,abs_norm, ← mul_inv]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (mul_pos (abs_pos.mpr h) z.im_pos)
  simpa [denom,abs_mul,abs_of_pos z.im_pos] using Complex.abs_im_le_norm (denom γ z)

theorem poly_denom_zpow (k : ℤ) :
    Poly radius (fun z => ‖denom γ z‖ ^ k) := by
  cases k with
  | ofNat n =>
    exact (controlled_denom γ).growth.pow n
  | negSucc n =>
    simpa [zpow_negSucc,inv_pow] using (poly_inv_denom γ).pow (n+1)

theorem poly_radius_smul : Poly radius (fun z => radius (γ • z)) := by
  have u : Controlled (fun z => num γ z) := ((const _).mul coe).add (const _)
  unfold radius
  apply Poly.add
  · simp only [coe_smul,norm_σ,norm_mul,norm_inv,div_eq_mul_inv]
    exact u.growth.mul (poly_inv_denom γ)
  · simp only [im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,
      inv_inv, div_eq_mul_inv,mul_inv]
    exact ((Poly.const _ _).mul poly_inv_im).mul ((controlled_denom γ).growth.pow 2)

theorem slash (hf : Controlled f) (k : ℤ) (g : GL (Fin 2) ℝ) :
    Controlled (f ∣[k] g) := by
  refine ⟨hf.holo.slash _ _,?_⟩
  simp only [ModularForm.slash_def, norm_mul,norm_σ,norm_zpow]
  exact (((poly_radius_smul g).trans (hf.growth.comp (g • ·))).mul
    (Poly.const _ _)).mul (poly_denom_zpow g _)

theorem bound (hf : Controlled f) :
    ∃ n : ℕ, ∀ z, ‖f z‖ ≤ (2+radius z)^n := by
  obtain ⟨P,h⟩ := hf.growth
  obtain ⟨n,hP⟩ := P.power
  refine ⟨n,fun z => ?_⟩
  have h0 : 0 ≤ radius z := by unfold radius; have := z.im_pos; positivity
  exact (by simpa [abs_of_nonneg h0] using h z : ‖f z‖ ≤ P (radius z)).trans (hP _ h0)

end Controlled

theorem period_iff :
    Period w f ↔ Function.Periodic (f ∘ ofComplex) w := by
  refine ⟨Period.periodic, fun h z => ?_⟩
  have e := h (z:ℂ)
  rw [add_comm, ← coe_vadd] at e
  simpa [-coe_vadd] using e

theorem Period.int_mul (h : Period w f) (n : ℤ) : Period (n*w) f := by
  rw [period_iff]; push_cast; exact h.periodic.int_mul _

namespace Controlled

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound (Poly)

theorem vertical (hf : Controlled f) (hw : 0 < w) (hp : Period w f) :
    ∃ n : ℕ, ∀ z, ‖f z‖ ≤ (2+w+z.im+z.im⁻¹)^n := by
  obtain ⟨n,hn⟩ := hf.bound
  refine ⟨n, fun z => ?_⟩
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico hw z.re 0).exists
  let z' := (m*w) +ᵥ z
  have hr : z'.re ∈ Set.Ico 0 w := by
    simpa [z', add_comm] using hm
  have hi : z'.im = z.im := by simp [z']
  rw [← hp.int_mul m z]
  refine (hn z').trans ?_
  have h : ‖(z' : ℂ)‖ ≤ w + z.im := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [coe_re, coe_im,hi, abs_of_nonneg hr.1, abs_of_pos z.im_pos]
    gcongr; exact hr.2.le
  rw [radius,hi]
  have := z.im_pos
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

open scoped Real

theorem tendsto_mul_q (hf : Controlled f) (hw : 0 < w) (hp : Period w f) :
    Tendsto (fun z : ℍ => f z * qParam w z) atImInfty (𝓝 0) := by
  obtain ⟨n,h⟩ := hf.vertical hw hp
  let c := 2*π/w
  have hc : 0 < c := by unfold c; positivity
  have hi : Tendsto im atImInfty atTop := tendsto_comap
  have l := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (hi.const_mul_atTop hc)).const_mul (((4+w)/c)^n)
  rw [mul_zero] at l
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ l
  filter_upwards [hi.eventually (eventually_ge_atTop 1)] with z (hz : 1 ≤ z.im)
  rw [norm_norm,norm_mul,Function.Periodic.norm_qParam,coe_im]
  simp only [Function.comp_def]
  rw [← mul_assoc, ← mul_pow, ← mul_assoc, div_mul_cancel₀ _ hc.ne',
    show -2*π*z.im/w = -(c*z.im) by unfold c; ring]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (h z).trans ?_
  have := z.im_pos
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [inv_le_one_of_one_le₀ hz]) _


theorem bounded (hf : Controlled f) (hw : 0 < w) (hp : Period w f) :
    IsBoundedAtImInfty f := by
  let F (z : ℍ) := f z * qParam w z
  have h := hf.tendsto_mul_q hw hp
  have per : Period w F := by
    intro z
    unfold F
    rw [hp z,coe_vadd,qParam_add,qParam_width hw.ne',one_mul]
  have H := QSeries.of_bounded hw per (hf.holo.mul (mdifferentiable_qParam w))
    (h.isBigO_one ℝ)
  have h0 : qcoef w F 0 = 0 := tendsto_nhds_unique (H.limit hw) h
  suffices QSeries w f (fun n => qcoef w F (n+1)) from this.bounded hw
  intro z
  have hz := ((hasSum_nat_add_iff' 1).mpr (H z)).div_const (qParam w z)
  simp only [Finset.range_one,Finset.sum_singleton,h0,zero_mul,sub_zero] at hz
  have q : qParam w z ≠ 0 := Complex.exp_ne_zero _
  rw [show F z / qParam w z = f z from mul_div_cancel_right₀ _ q] at hz
  refine hz.congr_fun fun n => ?_
  rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ q]

theorem qseries (hf : Controlled f) (hw : 0 < w) (hp : Period w f) :
    QSeries w f (qcoef w f) :=
  QSeries.of_bounded hw hp hf.holo (hf.bounded hw hp)


theorem qcoef_le (hf : Controlled f) (hw : 0 < w) (hp : Period w f) (n)
    {t B : ℝ} (ht : 0 < t) (hb : ∀ z : ℍ, z.im = t → ‖f z‖ ≤ B) :
    ‖qcoef w f n‖ ≤ Real.exp (2*π*(n*t)/w) * B := by
  rw [qcoef,qExpansion_coeff_eq_intervalIntegral hw hp.periodic hf.holo
    (hf.bounded hw hp) n ht, norm_mul, norm_div, norm_one,
    Complex.norm_real,Real.norm_of_nonneg hw.le,
    one_div, inv_mul_le_iff₀ hw, mul_comm w]
  nth_rw 4 [show w = |w - 0| by rw [sub_zero,abs_of_pos hw]]

  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
  rw [norm_mul,norm_div,norm_one,norm_pow,Function.Periodic.norm_qParam,
    ← Real.exp_nat_mul,one_div, ← Real.exp_neg]
  have hx : ((x:ℂ) + t*(I:ℂ)).im = t := by simp
  rw [hx, show -((n:ℝ)*(-2*π*t/w)) = 2*π*(n*t)/w by ring]
  exact mul_le_mul_of_nonneg_left (hb _ hx) (Real.exp_pos _).le

theorem qcoef_growth (hf : Controlled f) (hw : 0 < w) (hp : Period w f) :
    PolyGrowth (qcoef w f) := by
  obtain ⟨k,hk⟩ := hf.vertical hw hp
  refine ((Poly.const _ (Real.exp (2*π*1/w))).mul
    (((Poly.const _ (4+w)).add (Poly.refl (fun n : ℕ => (n:ℝ)))).pow k)).of_le' ?_
  intro n
  rw [abs_norm]
  let t : ℝ := (1+n:ℝ)⁻¹
  have h1 : 0 < (1+n:ℝ) := by positivity
  have ht : 0 < t := by unfold t; positivity
  have hB (z) (hz : z.im = t) : ‖f z‖ ≤ (4+w+n)^k := by
    apply (hk z).trans
    rw [hz,show t⁻¹ = (1+n:ℝ) from inv_inv _]
    have : t ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (hf.qcoef_le hw hp n ht hB).trans ?_
  have : n*t ≤ (1:ℝ) := by
    rw [show t = (1+n:ℝ)⁻¹ from rfl,← div_eq_mul_inv,div_le_one h1]
    linarith
  gcongr

open Metric

theorem deriv (hf : Controlled f) :
    Controlled (fun z => deriv (f ∘ ofComplex) z) := by
  have hd := UpperHalfPlane.mdifferentiable_iff.mp hf.holo
  constructor
  · rw [UpperHalfPlane.mdifferentiable_iff]
    refine (hd.deriv isOpen_upperHalfPlaneSet).congr fun z hz => ?_
    rw [Function.comp_apply,ofComplex_apply_of_im_pos hz]
  obtain ⟨k,h⟩ := hf.bound
  refine ((((Poly.const _ 2).add ((Poly.const _ 2).mul (Poly.refl radius))).pow k).mul
    ((Poly.const _ 2).mul poly_inv_im)).of_le' fun z => ?_
  have hy := z.im_pos
  have hr := half_pos hy
  have hb {u : ℂ} (hu : u ∈ closedBall (z:ℂ) (z.im/2)) : z.im/2 ≤ u.im := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hu
    have := le_trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)) hu
    rw [Complex.sub_im,coe_im] at this
    linarith
  rw [abs_norm, show 2*z.im⁻¹ = (z.im/2)⁻¹ by rw [inv_div,div_eq_mul_inv],
    ← div_eq_mul_inv]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball (fun _ hu => lt_of_lt_of_le hr (hb hu))) ?_
  intro u hu
  have him := hb (sphere_subset_closedBall hu)
  have hpos := lt_of_lt_of_le hr him
  rw [Function.comp_apply,ofComplex_apply_of_im_pos hpos]
  refine (h _).trans ?_
  rw [radius,radius]
  change (2+(‖u‖+u.im⁻¹))^k ≤ _
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hi := (inv_le_inv₀ hpos hr).mpr him
  rw [inv_div,div_eq_mul_inv] at hi
  rw [mem_sphere,dist_comm,dist_eq_norm] at hu
  have hz : z.im ≤ ‖(z:ℂ)‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
  linarith [norm_le_norm_add_norm_sub (z:ℂ) u]

theorem normalizedDeriv (hf : Controlled f) :
    Controlled (fun z => (2*π*Complex.I)⁻¹ * _root_.deriv (f ∘ ofComplex) z) :=
  (const _).mul hf.deriv

end Controlled

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
