module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereSpin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular

/-!
# Casimir calculus on Spin

`rightDeriv i` is right-invariant: differentiate by multiplying on the
left. With our normalization the sum of squares is one quarter the
angular Laplacian on the three-sphere, or the angular Laplacian on the
two-sphere for the induced action.

* `fderiv_act_gen`: infinitesimal action on vectors, by a cross product.
* `casimir`: sum of squares formula. Compute at `one` with the
  ambient Hessian, then use right invariance.
* `angLap_act`: intertwining for the action, by `casimir`.
* Averaging with the normalized measures `areaProb`, in particular
  orbit map measure-preserving (`act_uniform`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

namespace Spin
open Extensions

open MeasureTheory _root_.Filter Topology
open scoped Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Generator -/

lemma fderiv_mul {a b : E → X 4} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : E) :
    fderiv ℝ (fun y => mul (a y) (b y)) x v =
      mul (fderiv ℝ a x v) (b x) + mul (a x) (fderiv ℝ b x v) := by
  rw [fderiv_comp₂ mul (diff_mul _) ha hb]
  exact congrArg₂ (· + ·)
    ((rightL (b x)).hasFDerivAt.fderiv_apply (x := a x) _)
    ((leftL (a x)).hasFDerivAt.fderiv_apply (x := b x) _)

lemma fderiv_act (v : X 4) (x : X 3) :
    fderiv ℝ (fun p => act p x) one v =
      (2 * v 0) • x + (2 : ℝ) • (X.tail v ⨯₃ x) := by
  have h : (fun p => act p x) =
      (fun p => X.tailL 3 (mul (rightL (X.cons 0 x) p) (conjL p))) := by
    funext p
    rw [rightL_apply, conjL_apply, conj_mul_cons, X.tailL_apply, X.tail_cons]
  rw [h, fderiv_clm, fderiv_mul,
    (rightL _).hasFDerivAt.fderiv_apply, conjL.hasFDerivAt.fderiv_apply]
  · simp only [rightL_apply, conjL_apply, conj_one', mul_one', one_mul', X.tailL_apply,
      X.tail_add, mul_tail, conj_tail, conj_head, X.tail_cons, X.cons_zero, zero_smul,
      map_neg]
    rw [cross_anticomm x]
    module
  all_goals fun_prop

variable (i : Fin 3)

lemma fderiv_act_gen (x : X 3) :
    fderiv ℝ (fun p => act p x) one (gen i) =
      rotVec (nextAxis i) (prevAxis i) x := by
  rw [fderiv_act, gen_head, mul_zero, zero_smul, zero_add, gen_tail, map_smul,
    LinearMap.smul_apply, axis_cross]
  module

lemma fderiv_actT_gen (x : X 4) :
    fderiv ℝ (fun p => actT p x) one (gen i) =
      rotVec (nextAxis i).succ (prevAxis i).succ x := by
  unfold actT
  rw [X.fderiv_cons (differentiableAt_const _) (by fun_prop), fderiv_act_gen, rotVec_succ]
  simp

/-- A generator curve with unit-speed action. -/
def step (t : ℝ) : X 4 :=
  Real.cos (t/2) • one + (2 * Real.sin (t/2)) • gen i

@[simp] lemma step_zero : step i 0 = one := by simp [step]

@[fun_prop] lemma contDiff_step {n : WithTop ℕ∞} : ContDiff ℝ n (step i) := by
  unfold step; fun_prop

@[fun_prop] lemma differentiable_step : Differentiable ℝ (step i) :=
  (contDiff_step (n := 1) i).differentiable (by trivial)

lemma step_mem (t : ℝ) : step i t ∈ shell 4 := by
  have d : gen i ⬝ᵥ one = 0 := by rw [dotProduct_comm, one_dot_gen]
  rw [mem_shell_iff_dot, step]
  simp only [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, one_dot_gen,
    d, dot_of_mem_shell one_mem, smul_zero, add_zero, zero_add]
  rw [gen, smul_dotProduct, dotProduct_smul, dot_of_mem_shell (axis_mem_shell _)]
  simp only [smul_eq_mul]
  linear_combination Real.sin_sq_add_cos_sq (t / 2)

lemma hasDerivAt_step (t : ℝ) :
    HasDerivAt (step i) (mul (gen i) (step i t)) t := by
  have h := (hasDerivAt_id' t).div_const 2
  unfold step
  convert! (h.cos.smul_const one).add ((h.sin.const_mul 2).smul_const (gen i)) using 1
  rw [mul_add', mul_smul', mul_smul', gen_sq, mul_one']
  module

lemma hasDerivAt_step_zero : HasDerivAt (step i) (gen i) 0 := by
  simpa using hasDerivAt_step i 0

/-! ## Right invariant fields -/

def rightDeriv (f : X 4 → E) (p : X 4) : E :=
  fderiv ℝ f p (mul (gen i) p)

lemma rightDeriv_one (f : X 4 → E) :
    rightDeriv i f one = fderiv ℝ f one (gen i) := by rw [rightDeriv, mul_one']

variable {f g : X 4 → E} {p q : X 4}

lemma rightDeriv_mul (hf : DifferentiableAt ℝ f (mul q p)) :
    rightDeriv i (fun r => f (mul r p)) q = rightDeriv i f (mul q p) := by
  rw [rightDeriv, rightDeriv, ← mul_assoc']
  exact fderiv_comp_clm (rightL p) hf _

lemma rightDeriv_eq (hf : DifferentiableAt ℝ f p) :
    rightDeriv i f p = fderiv ℝ (fun q => f (mul q p)) one (gen i) := by
  rw [← rightDeriv_one, rightDeriv_mul, one_mul']
  rwa [one_mul']

lemma deriv_step_mul (hf : DifferentiableAt ℝ f p) :
    deriv (fun t => f (mul (step i t) p)) 0 = rightDeriv i f p := by
  have h : HasDerivAt (fun t => mul (step i t) p) (mul (gen i) p) 0 :=
    (rightL p).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_step_zero i)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).deriv

lemma len_rightL (hp : p ∈ shell 4) (q : X 4) : len (rightL p q) = len q := by
  rw [rightL_apply, len_mul, len_of_mem_shell hp, mul_one]

lemma len_leftL (hp : p ∈ shell 4) (q : X 4) : len (leftL p q) = len q := by
  rw [leftL_apply, len_mul, len_of_mem_shell hp, one_mul]

lemma dot_mul_gen (hp : p ∈ shell 4) : p ⬝ᵥ mul (gen i) p = 0 := by
  simpa [rightL_apply] using dot_map_of_len (rightL p) (len_rightL hp) one (gen i)

lemma rightDeriv_local (h : f =ᶠ[𝓝 p] g) : rightDeriv i f p = rightDeriv i g p := by
  rw [rightDeriv, rightDeriv, h.fderiv_eq]

lemma rightDeriv_congr (hp : p ∈ shell 4) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (h : f =ᶠ[𝓝[shell 4] p] g) :
    rightDeriv i f p = rightDeriv i g p :=
  shell_fderiv_congr hp hf hg h (dot_mul_gen i hp)

lemma cAt_rightDeriv {k l : ℕ∞} (hf : CAt k f p) (hl : l + 1 ≤ k) :
    CAt l (rightDeriv i f) p :=
  (hf.fderiv_c hl).clm_apply (leftL _).contDiff.contDiffAt

lemma rightDeriv_rightDeriv_one (hf : CAt 2 f one) :
    rightDeriv i (rightDeriv i f) one =
      (1/4 : ℝ) • (pd i.succ (pd i.succ f) one - fderiv ℝ f one one) := by
  rw [rightDeriv_one, pd_pd_eq_fderiv _ _ hf]
  change fderiv ℝ (fun q => fderiv ℝ f q (leftL (gen i) q)) one (gen i) = _
  rw [fderiv_eval (hf.fderiv_c le_rfl).diff1 ((leftL _).differentiable _),
    (leftL _).hasFDerivAt.fderiv_apply]
  simp only [leftL_apply, mul_one', gen_sq]
  simp only [gen, map_smul, smul_apply]
  module

lemma casimir_one (hf : CAt 2 f one) :
    ∑ i, rightDeriv i (rightDeriv i f) one = (1/4 : ℝ) • angLap f one := by
  simp only [rightDeriv_rightDeriv_one _ hf, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [angLap_eq hf, len_one, one_pow, one_smul]
  conv_rhs => rw [Fin.sum_univ_succ, pd_pd_eq_fderiv _ _ hf, ← one_eq_axis]
  module

lemma casimir (hp : p ∈ shell 4) (hf : CAt 2 f p) :
    ∑ i, rightDeriv i (rightDeriv i f) p = (1/4 : ℝ) • angLap f p := by
  have h : CAt 2 f (rightL p one) := by rwa [rightL_apply, one_mul']
  have H := casimir_one (h.chain (rightL p).contDiff.contDiffAt)
  rw [angLap_map (rightL p) (len_rightL hp) h, rightL_apply, one_mul'] at H
  rw [← H]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightDeriv_eq i (cAt_rightDeriv i hf le_rfl).diff1, ← rightDeriv_one]
  apply rightDeriv_local
  exact (((rightL p).continuous.tendsto one).eventually (h.ev (by decide))).mono
    fun q hq => (rightDeriv_mul i (hq.diff (by decide))).symm

/-! ## Action on three-space -/

variable {f : X 3 → E} {x : X 3}

lemma rightDeriv_act (hf : DifferentiableAt ℝ f (act p x)) :
    rightDeriv i (fun p => f (act p x)) p =
      rot (nextAxis i) (prevAxis i) f (act p x) := by
  have d : DifferentiableAt ℝ (fun p => f (act p x)) p :=
    hf.comp p (show DifferentiableAt ℝ (fun p => act p x) p by fun_prop)
  rw [rightDeriv_eq i d]
  simp only [act_mul]
  rw [fderiv_chain (a := fun q => act q (act p x)) (by rwa [act_one]) (by fun_prop),
    act_one, fderiv_act_gen, rot_eq]

lemma sum_rot_cycle (f : X 3 → E) (x : X 3) :
    ∑ i, rot (nextAxis i) (prevAxis i) (rot (nextAxis i) (prevAxis i) f) x = angLap f x := by
  have h (i j : Fin 3) : rot i j (rot i j f) x = rot j i (rot j i f) x := by
    rw [rot_swap j i (rot i j f), funext (rot_swap j i f), rot_neg, neg_neg]
  have hn : nextAxis 0 = 1 ∧ nextAxis 1 = 2 ∧ nextAxis 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hp : prevAxis 0 = 2 ∧ prevAxis 1 = 0 ∧ prevAxis 2 = 1 := ⟨rfl, rfl, rfl⟩
  simp only [angLap, Fin.sum_univ_three, hn, hp, rot_self]
  rw [h 0 2, h 1 0, h 2 1]
  module

lemma angLap_act (hp : p ∈ shell 4) (hf : CAt 2 f (act p x)) :
    angLap (fun p => f (act p x)) p = (4 : ℝ) • angLap f (act p x) := by
  have g : CAt 2 (fun p => f (act p x)) p :=
    hf.chain (f := fun p => act p x) (by unfold CAt; fun_prop)
  apply smul_right_injective E (show (1/4 : ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [← casimir hp g, smul_smul, show (1/4 : ℝ)*4 = 1 by norm_num, one_smul, ← sum_rot_cycle]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← rightDeriv_act i (hf.rot (nextAxis i) (prevAxis i) le_rfl).diff1]
  refine rightDeriv_local i ?_
  have h : ContinuousAt (fun p => act p x) p :=
    (show DifferentiableAt ℝ (fun p => act p x) p by fun_prop).continuousAt
  exact (h.eventually (hf.ev (by decide))).mono fun q hq =>
    rightDeriv_act i (hq.diff (by decide))

end Spin

/-! ## Averaging -/

open MeasureTheory
open scoped ENNReal

/-- Round probability measure. -/
def areaProb (d : ℕ) : Measure (X d) := (area d Set.univ)⁻¹ • area d

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance [NeZero d] : IsProbabilityMeasure (areaProb d) := by
  constructor
  rw [areaProb, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (area_univ_pos (NeZero.pos d)).ne' (measure_ne_top _ _)]

lemma ae_areaProb (d : ℕ) : ∀ᵐ x ∂(areaProb d), x ∈ shell d := by
  rw [ae_iff, areaProb, Measure.smul_apply, ae_iff.mp (ae_area d), smul_zero]

lemma integral_areaProb (f : X d → E) :
    ∫ x, f x ∂(areaProb d) = ((area d).real Set.univ)⁻¹ • ∫ x, f x ∂(area d) := by
  rw [areaProb, integral_smul_measure, ENNReal.toReal_inv]
  rfl

lemma areaProb_preserving (U : X d →L[ℝ] X d) (hU : ∀ x, len (U x) = len x) :
    MeasurePreserving U (areaProb d) (areaProb d) := by
  refine ⟨U.continuous.measurable, ?_⟩
  rw [areaProb, Measure.map_smul _ U.continuous.aemeasurable, (area_preserving U hU).map_eq]

lemma integral_areaProb_comp (U : X d →L[ℝ] X d) (hU : ∀ x, len (U x) = len x)
    (f : X d → E) :
    ∫ x, f (U x) ∂(areaProb d) = ∫ x, f x ∂(areaProb d) := by
  rw [integral_areaProb, integral_areaProb, integral_area_comp U hU]

namespace Spin

variable {p : X 4} {x : X 3}

lemma integral_mul_left (hp : p ∈ shell 4) (f : X 4 → E) :
    ∫ q, f (mul p q) ∂(areaProb 4) = ∫ q, f q ∂(areaProb 4) :=
  integral_areaProb_comp (leftL p) (len_leftL hp) f

lemma integral_mul_right (hp : p ∈ shell 4) (f : X 4 → E) :
    ∫ q, f (mul q p) ∂(areaProb 4) = ∫ q, f q ∂(areaProb 4) :=
  integral_areaProb_comp (rightL p) (len_rightL hp) f

@[fun_prop] lemma continuous_mul_spin : Continuous (fun x : X 4 × X 4 => mul x.1 x.2) :=
  diff_mul.continuous

@[fun_prop] lemma continuous_act : Continuous (fun x : X 4 × X 3 => act x.1 x.2) :=
  diff_act.continuous

@[fun_prop] lemma continuous_actT : Continuous (fun x : X 4 × X 4 => actT x.1 x.2) :=
  diff_actT.continuous

lemma lintegral_act (hx : x ∈ shell 3) {f : X 3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f (act q x) ∂(areaProb 4) = ∫⁻ x, f x ∂(areaProb 3) := by
  have h (y) (hy : y ∈ shell 3) :
      ∫⁻ q, f (act q y) ∂(areaProb 4) = ∫⁻ q, f (act q x) ∂(areaProb 4) := by
    obtain ⟨p, hp, rfl⟩ := act_transitive hx hy
    simp only [← act_mul]
    exact (areaProb_preserving (rightL p) (len_rightL hp)).lintegral_comp
      (f := fun q => f (act q x)) (by fun_prop)
  calc
    _ = ∫⁻ _ : X 3, ∫⁻ q, f (act q x) ∂(areaProb 4) ∂(areaProb 3) := by simp
    _ = ∫⁻ y, ∫⁻ q, f (act q y) ∂(areaProb 4) ∂(areaProb 3) :=
      (lintegral_congr_ae ((ae_areaProb 3).mono h)).symm
    _ = ∫⁻ q, ∫⁻ y, f (act q y) ∂(areaProb 3) ∂(areaProb 4) :=
      lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)
    _ = ∫⁻ _ : X 4, ∫⁻ y, f y ∂(areaProb 3) ∂(areaProb 4) :=
      lintegral_congr_ae ((ae_areaProb 4).mono fun q hq =>
        (areaProb_preserving (actL q) (len_act_of_mem hq)).lintegral_comp hf)
    _ = _ := by simp

lemma act_uniform (hx : x ∈ shell 3) :
    MeasurePreserving (fun q => act q x) (areaProb 4) (areaProb 3) := by
  refine ⟨by fun_prop, ?_⟩
  ext s hs
  have hm : Measurable (s.indicator (1 : X 3 → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map hm (by fun_prop), lintegral_act hx hm]

lemma integral_act (hx : x ∈ shell 3) {f : X 3 → E}
    (hf : AEStronglyMeasurable f (areaProb 3)) :
    ∫ q, f (act q x) ∂(areaProb 4) = ∫ x, f x ∂(areaProb 3) := by
  rw [← (act_uniform hx).map_eq, integral_map (by fun_prop)]
  rwa [(act_uniform hx).map_eq]

end Spin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
