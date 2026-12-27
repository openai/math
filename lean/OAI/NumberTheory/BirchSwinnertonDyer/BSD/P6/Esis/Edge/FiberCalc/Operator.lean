module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A flat-coordinate differential operator

On the real row plane $(a,b)$ use $D=\partial_a-z\partial_b$,
a scalar multiple of d-bar for the complex coordinate $az+b$.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc

open Filter Set MeasureTheory Complex
open Real (pi)
open scoped Topology ComplexConjugate


variable {z : ℂ}

structure HasD (z : ℂ) (f : Row ℝ → ℂ) (x : Row ℝ) (y : ℂ) : Prop where
  diff : DifferentiableAt ℝ f x
  eqn : fderiv ℝ f x (Pi.single 0 1) - z * fderiv ℝ f x (Pi.single 1 1) = y

namespace HasD

variable {f g : Row ℝ → ℂ} {x : Row ℝ} {u v : ℂ}

lemma const (c : ℂ) : HasD z (fun _ => c) x 0 :=
  ⟨by fun_prop, by simp⟩

lemma add (h : HasD z f x u) (k : HasD z g x v) :
    HasD z (fun x => f x + g x) x (u + v) := by
  refine ⟨h.diff.add k.diff, ?_⟩
  rw [fderiv_fun_add h.diff k.diff, ← h.eqn, ← k.eqn]
  simp only [add_apply]
  ring

lemma sub (h : HasD z f x u) (k : HasD z g x v) :
    HasD z (fun x => f x - g x) x (u - v) := by
  refine ⟨h.diff.sub k.diff, ?_⟩
  rw [fderiv_fun_sub h.diff k.diff, ← h.eqn, ← k.eqn]
  simp only [sub_apply]
  ring

lemma mul (h : HasD z f x u) (k : HasD z g x v) :
    HasD z (fun x => f x * g x) x (u * g x + f x * v) := by
  refine ⟨h.diff.mul k.diff, ?_⟩
  rw [fderiv_fun_mul h.diff k.diff, ← h.eqn, ← k.eqn]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma sum {ι : Type*} {s : Finset ι} {F : ι → Row ℝ → ℂ} {d : ι → ℂ}
    (h : ∀ i ∈ s, HasD z (F i) x (d i)) :
    HasD z (fun x => ∑ i ∈ s, F i x) x (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (z := z) 0)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma congr (h : HasD z f x u) (e : g =ᶠ[𝓝 x] f) :
    HasD z g x u :=
  ⟨h.diff.congr_of_eventuallyEq e, by rw [e.fderiv_eq,h.eqn]⟩

lemma comp {φ : ℂ → ℂ} (h : HasD z f x u)
    (hφ : HasDerivAt φ v (f x)) : HasD z (fun x => φ (f x)) x (v*u) := by
  have e := (hφ.hasFDerivAt.restrictScalars ℝ).comp x h.diff.hasFDerivAt
  change HasFDerivAt (fun x => φ (f x)) _ x at e
  refine ⟨e.differentiableAt,?_⟩
  rw [e.fderiv, ← h.eqn]
  simp
  ring

lemma coord_sub (a : Row ℝ) : HasD z (fun x => coord z (x-a)) x 0 := by
  simp_rw [map_sub]
  simpa using sub (show HasD z (coord z) x 0 from
    ⟨by fun_prop, by rw [(coord z).fderiv]; simp [coord_apply]⟩)
    (const (coord z a))

lemma conj_coord_sub (a : Row ℝ) :
    HasD z (fun x => conj (coord z (x-a))) x (conj z-z) := by
  let L := conjCLE.toContinuousLinearMap.comp (coord z)
  change HasD z (fun x => L (x-a)) x _
  simp_rw [map_sub]
  simpa using sub (show HasD z L x (conj z-z) from
    ⟨by fun_prop, by rw [L.fderiv]; simp [L,coord_apply]⟩)
    (const (L a))

lemma comp_real {F : Row ℝ → ℝ} {φ : ℝ → ℂ} (h : HasD z (fun x => F x) x u)
    (hφ : HasDerivAt φ v (F x)) : HasD z (fun x => φ (F x)) x (v*u) := by
  have hd : DifferentiableAt ℝ F x := reCLM.differentiableAt.comp _ h.diff
  have c : HasFDerivAt (fun x => (F x : ℂ)) _ x := ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
  have e : HasFDerivAt (fun x => φ (F x)) _ x := hφ.hasFDerivAt.comp x hd.hasFDerivAt
  refine ⟨e.differentiableAt,?_⟩
  rw [e.fderiv,← h.eqn,c.fderiv]
  simp [real_smul]
  ring

lemma radial {φ : ℝ → ℂ} (a : Row ℝ)
    (h : HasDerivAt φ u (‖coord z (x-a)‖ ^ 2)) :
    HasD z (fun x => φ (‖coord z (x-a)‖ ^ 2)) x ((conj z-z)*u*coord z (x-a)) := by
  have a1 : HasD z (fun x => ((‖coord z (x-a)‖ ^ 2 : ℝ) : ℂ)) x
      (coord z (x-a)*(conj z-z)) := by
    push_cast
    simp_rw [← Complex.mul_conj']
    simpa using (coord_sub (z:=z) (x:=x) a).mul (conj_coord_sub a)
  rw [show _ * _ * _ = u * (coord z (x-a)*(conj z-z)) by ring]
  exact a1.comp_real h

end HasD

variable (hz : 0 < z.im)

def coordHomeo : Row ℝ ≃ₜ ℂ where
  toFun := coord z
  invFun := pair z
  left_inv := pair_coord hz
  right_inv := coord_pair hz
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

include hz in
lemma coord_integral (f : ℂ → ℝ) :
    ∫ x, f (coord z x) = z.im⁻¹ * ∫ w, f w := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![z.re, 1; z.im, 0]
  let m := M.toLin'
  have det : M.det = -z.im := by simp [M]
  have eq : ⇑(coord z) = measurableEquivPi.symm ∘ m := by
    funext x
    apply Complex.ext <;>
      simp [coord_apply,m,M,dotProduct,Fin.sum_univ_two] <;> ring
  have h : MeasurableEmbedding (coord z) := (coordHomeo hz).measurableEmbedding
  rw [← h.integral_map f]
  rw [eq, ← Measure.map_map measurableEquivPi.symm.measurable
    m.continuous_of_finiteDimensional.measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [det]; exact neg_ne_zero.mpr hz.ne'),
    Measure.map_smul _ measurableEquivPi.symm.measurable.aemeasurable,
    volume_preserving_equiv_pi.symm.map_eq, det, inv_neg, abs_neg,
    abs_of_pos (by positivity), integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]

/-- Bump as function of radius squared, supported inside the cutoff. -/
def bump (r t : ℝ) := Real.smoothTransition (2 - 3*t/r^2)

lemma bump_sd (r : ℝ) : ContDiff ℝ 1 (bump r) :=
  (@Real.smoothTransition.contDiff 1).comp (by fun_prop)

variable {r : ℝ}

lemma bump_small (hr : 0 < r) : bump r =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [gt_mem_nhds (show (0:ℝ) < r^2/3 by positivity)] with t ht
  exact Real.smoothTransition.one_of_one_le (by field_simp; linarith)

lemma bump_big (hr : 0 < r) {t : ℝ} (ht : r^2 ≤ t) :
    bump r =ᶠ[𝓝 t] fun _ => 0 := by
  have h : 2*r^2/3 < t := by nlinarith
  filter_upwards [lt_mem_nhds h] with u hu
  exact Real.smoothTransition.zero_of_nonpos (by field_simp; linarith)

lemma bump_d (r t : ℝ) : deriv (bump r) t ≤ 0 := by
  apply Antitone.deriv_nonpos
  intro x y h
  apply Real.smoothTransition.monotone
  gcongr

lemma bump_radial (hr : 0 < r) :
    ∫ w : ℂ, deriv (bump r) (‖w‖^2) = -Real.pi := by
  have i : ∫ y in Ioi (0:ℝ), y * deriv (bump r) (y^2) =
      0 - bump r (0^2) / 2 := by
    apply integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun y => bump r (y^2) / 2)
    · intro y _
      convert! ((((bump_sd r).differentiable (by simp) _).hasDerivAt).comp y
        (hasDerivAt_pow 2 y)).div_const 2 using 1
      ring
    · apply Integrable.integrableOn
      apply Continuous.integrable_of_hasCompactSupport
      · exact continuous_id'.mul (((bump_sd r).continuous_deriv le_rfl).comp (by fun_prop))
      apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -r) (b := r))
      intro y hy
      by_contra hn
      have h : r^2 ≤ y^2 := by
        rw [mem_Icc, ← abs_le, not_le] at hn
        simpa using pow_le_pow_left₀ hr.le hn.le 2
      exact hy (by dsimp only; rw [(bump_big hr h).deriv_eq]; simp)
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop r] with y hy
      rw [(bump_big hr (show r^2 ≤ y^2 by gcongr)).eq_of_nhds, zero_div]
  rw [integral_fun_norm_addHaar _ (fun t => deriv (bump r) (t^2))]
  simp [measureReal_def,Complex.volume_ball,i,
    (bump_small hr).eq_of_nhds]
  ring

def cut (z : ℂ) (a : Row ℝ) (r : ℝ) (x : Row ℝ) :=
  bump r (‖coord z (x-a)‖ ^ 2)

def dust (z : ℂ) (a : Row ℝ) (r : ℝ) (x : Row ℝ) :=
  deriv (bump r) (‖coord z (x-a)‖ ^ 2)

variable (a : Row ℝ)

lemma cut_cont (r : ℝ) : Continuous (cut z a r) :=
  (bump_sd r).continuous.comp (by fun_prop)

lemma dust_cont (r : ℝ) : Continuous (dust z a r) :=
  ((bump_sd r).continuous_deriv le_rfl).comp (by fun_prop)

lemma cut_norm (r : ℝ) (x) : |cut z a r x| ≤ 1 := by
  rw [abs_of_nonneg (show 0 ≤ cut z a r x from Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma dust_nonpos (r : ℝ) (x) : dust z a r x ≤ 0 := bump_d _ _

lemma cut_hasD (r : ℝ) (x) :
    HasD z (fun x => cut z a r x) x
      ((conj z-z)*dust z a r x*coord z (x-a)) :=
  HasD.radial a (((bump_sd r).differentiable (by simp) _).hasDerivAt.ofReal_comp)

include hz in
lemma dust_integral (hr : 0 < r) :
    ∫ x, dust z a r x = z.im⁻¹ * -Real.pi := by
  unfold dust
  rw [integral_sub_right_eq_self (fun x => deriv (bump r) (‖coord z x‖ ^ 2)) a,
    coord_integral hz (fun w => deriv (bump r) (‖w‖^2)),bump_radial hr]

lemma cut_center (hr : 0 < r) :
    cut z a r =ᶠ[𝓝 a] fun _ => 1 :=
  (bump_small hr).comp_tendsto (by
    have h : Continuous fun x => ‖coord z (x-a)‖ ^ 2 := by fun_prop
    simpa using h.tendsto a)

include hz in
lemma cut_support {U : Set (Row ℝ)} (hU : U ∈ 𝓝 a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∉ U, cut z a r x = 0 ∧ dust z a r x = 0 := by
  have h : (fun w => pair z w + a) ⁻¹' U ∈ 𝓝 (0:ℂ) :=
    (show Continuous fun w => pair z w + a by fun_prop).continuousAt (by simpa)
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT he] with r hr x hx
  have : ε ≤ ‖coord z (x-a)‖ := by
    by_contra! h'
    apply hx
    simpa [pair_coord hz] using hs (mem_ball_zero_iff.mpr h')
  have e := bump_big hr.1 (pow_le_pow_left₀ hr.1.le (hr.2.le.trans this) 2)
  exact ⟨e.eq_of_nhds,e.deriv_eq.trans (by simp)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc
