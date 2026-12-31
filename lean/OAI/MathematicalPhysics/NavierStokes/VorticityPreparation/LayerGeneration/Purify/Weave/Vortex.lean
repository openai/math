module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.GevreyEnvelopesInDesign
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.CompactKernelsForParametrix
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Profiles
import OAI.Analysis.VectorCalculus.Identities
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.FrozenKernel

/-!
# Designing the sorter

The input frequency is 0 or very high and snapped to a lattice.
This file implements sorting as a gear: evolution on the envelope,
with a declared matrix for constants. If the carrier is nonzero,
taking curl is one of its components. Produces the envelope at
twice the frequency, respecting an i-factor normalization (`coeff`).

The gear has a complex-number parameter: the supposed transmitted
amplitude from another row. One can thus analyze even a data packet's
evolution as linear (we'll determine the pilot trajectory before even
considering the data). Estimates on actual transmission are separate.

`sorting_near` approximates this operator by action of its matrix,
in the Gevrey sense of `Near`.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric _root_.MeasureTheory VortexLayer
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets}

def cis (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

lemma wave_as (k x) : wave k x = cis (k * x 0) := rfl

@[simp] lemma cis_zero : cis 0 = 1 := by simp [cis]

@[simp] lemma norm_cis (t) : ‖cis t‖ = 1 := by simp [cis]

lemma cis_add (s t) : cis (s + t) = cis s * cis t := by
  rw [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

lemma cis_neg (s) : cis (-s) = conj (cis s) := by
  rw [cis, cis, ← Complex.exp_conj]
  simp

@[scoped simp] lemma wave_zero (x) : wave 0 x = 1 := by simp [wave]

@[scoped simp] lemma norm_wave (k x) : ‖wave k x‖ = 1 := norm_cis _

lemma wave_neg (k x) : wave (-k) x = conj (wave k x) := by
  rw [wave_as, neg_mul, cis_neg]; rfl

lemma wave_add (k x y) : wave k (x + y) = wave k x * wave k y := by
  change cis (k * (x 0 + y 0)) = _
  rw [mul_add, cis_add]; rfl

lemma cis_dist (s) : ‖cis s - 1‖ ≤ |s| := by
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

@[fun_prop]
lemma continuous_cis : Continuous cis := by unfold cis; fun_prop

@[scoped fun_prop]
lemma continuous_wave (k) : Continuous (wave k) := by unfold wave; fun_prop

section
variable {𝕜 : Type} [RCLike 𝕜]

def elementary (i j : Fin 3) : Mat 3 3 𝕜 := outer (unitVec i) (unitVec j)

lemma norm_el (i j) : ‖elementary (𝕜 := 𝕜) i j‖ ≤ 1 :=
  (norm_outer_le ..).trans_eq (by simp)

@[simp] lemma elementary_apply (i j) (v : V 3 𝕜) :
    elementary i j v = v j • unitVec i := by
  rw [elementary, outer_apply, dot_unitVec_left]

end

/-- Which seat and parity. -/
structure Frame where
  parity : Bool
  seat : Bool

namespace Frame

def sign (f : Frame) := xor f.parity f.seat

def next (f : Frame) : Frame := ⟨!f.parity, f.seat⟩

/-- In the region of the seat: differential taking actual to reference. -/
def matrix (f : Frame) : Mat 3 3 :=
  if f.parity then 1 + face f.seat • elementary 0 1 else 1

lemma norm_matrix (f : Frame) : ‖f.matrix‖ ≤ 2 := by
  unfold matrix
  split
  · refine (norm_add_le ..).trans ?_
    rw [norm_one, norm_smul, Real.norm_eq_abs, face_abs, one_mul]
    exact (add_le_add le_rfl (norm_el _ _)).trans_eq (by norm_num)
  rw [norm_one]; norm_num

end Frame

/-! ## Diffusion rules

`yOnly = true` is the y heat; its gear does *not* include a phase in the
average since it is used on waves horizontal in x only.
-/

variable (p) in
def mistLaw : Bool → Sampler R3
  | false => ⟨volume, p.washK⟩
  | true => ⟨volume, p.snow⟩

lemma mist_good (p) (yOnly) : (mistLaw p yOnly).Good := by
  cases yOnly
  · exact ⟨p.scrub_nonneg, p.scrub_mass, fun hf => p.scrub_wash.integrable_smul hf.continuousOn⟩
  exact ⟨p.snow_nonneg, p.snow_mass, fun hf => p.snow_wash.integrable_smul hf.continuousOn⟩

def drift (p : TierBudgets) : Bool → R3 → R3
  | false => id
  | true => p.mistY

@[fun_prop]
lemma continuous_drift (p) (yOnly) : Continuous (drift p yOnly) := by
  cases yOnly <;> unfold drift <;> fun_prop

@[simp] lemma drift_y (p) (z) : drift p true z 0 = 0 := by simp [drift, TierBudgets.mistY_apply]

lemma drift_size {yOnly z} (h : (mistLaw p yOnly).wt z ≠ 0) :
    ‖drift p yOnly z‖ ≤ p.mist ∧
    |drift p yOnly z 0| ≤ (p.tierBudget 189999)⁻¹ := by
  cases yOnly with
  | false =>
    have hz := subset_tsupport p.washK h
    refine ⟨(mem_ball_zero_iff.mp (p.scrub_wash.supp hz)).le,
      (p.scrub_supp 0 hz).trans ?_⟩
    change _ / p.scrubK ≤ _
    payfund []
  | true =>
    rw [drift_y, abs_zero, drift, TierBudgets.mistY_apply, norm_smul, norm_unitVec, mul_one]
    constructor
    · have hz := mem_ball_zero_iff.mp (p.snow_wash.supp (subset_tsupport p.snow h))
      payfund [hz, PiLp.norm_apply_le z 1]
    payfund []

def mistGear (p : TierBudgets) (f : Frame) (k : ℝ) (yOnly : Bool) :=
  (mistLaw p yOnly).conv
    (fun z => wave k (drift p yOnly z) • (1 : Matrix3)) (f.matrix ∘ drift p yOnly)

abbrev wash (p : TierBudgets) (f : Frame) (k : ℝ) := mistGear p f k false

abbrev heat (p : TierBudgets) (f : Frame) := mistGear p f 0 true

section
variable (f : Frame)

lemma mist_actual (k yOnly) {F : Field} (hF : Differentiable ℝ F) (x) :
    (mistGear p f k yOnly).run F x = (mistLaw p yOnly).mean
      (fun z => wave k (drift p yOnly z) • F (x + f.matrix (drift p yOnly z))) :=
  (mist_good p yOnly).conv_actual (by fun_prop) (by fun_prop) hF x

lemma mist_mirror (k yOnly) :
    Mirrors (mistGear p f k yOnly) (mistGear p f (-k) yOnly) := by
  apply (mist_good p yOnly).mirrors (by fun_prop) (by fun_prop) (by fun_prop)
  intro z v
  change (_ : ℂ) • bar v = bar ((_ : ℂ) • v)
  rw [wave_neg, bar_smul]

lemma heat_mirror : Mirrors (heat p f) (heat p f) := by
  simpa only [neg_zero] using mist_mirror (p := p) f 0 true

lemma mist_zero (yOnly) : (mistGear p f 0 yOnly).matrix = 1 := by
  change (mistLaw p yOnly).mean _ = _
  simp only [wave_zero, one_smul]
  exact (mist_good p yOnly).const _

lemma mist_close {k} (hk : Snapped p k) (yOnly) :
    ‖(mistGear p f k yOnly).matrix - 1‖ ≤ p.κ ^ (-10 : ℝ) := by
  have g := mist_good p yOnly
  rw [← g.const 1]
  change ‖(mistLaw p yOnly).mean _ - _‖ ≤ _
  rw [← g.sub (by fun_prop) continuous_const]
  apply g.norm
  intro z hz
  nth_rw 2 [← one_smul ℂ (1 : Matrix3)]
  rw [← sub_smul, norm_smul, norm_one, mul_one]
  apply (cis_dist _).trans
  payfund [hk.hi, (drift_size hz).2]

lemma mist_bound (k yOnly) : ‖(mistGear p f k yOnly).matrix‖ ≤ 1 :=
  (mist_good p yOnly).norm (fun _ _ => by rw [norm_smul, norm_one, mul_one, norm_wave])

lemma mist_near (s : Scale p) (low : Prop) (k yOnly) :
    Near s low (mistGear p f k yOnly) 1 (mistGear p f k yOnly).matrix
      (2 * p.mist * s.price) := by
  have hd z (hz : (mistLaw p yOnly).wt z ≠ 0) :
      ‖f.matrix (drift p yOnly z)‖ ≤ 2 * p.mist :=
    (f.matrix.le_opNorm _).trans
      (mul_le_mul f.norm_matrix (drift_size hz).1 (norm_nonneg _) (by norm_num))
  refine (mist_good p yOnly).near (by fun_prop) (by fun_prop) s ?_
    (fun z hz => (hd z hz).trans (by payfund [])) (by payfund []) ?_
  · intro _ z v hv
    change _ * v 0 = 0
    rw [hv, mul_zero]
  intro z hz
  rw [norm_smul, norm_one, mul_one, norm_wave, one_mul]
  exact hd z hz

end

/-! ## Horizontal carrier curl -/

def coeff (k : ℝ) : ℂ := if k = 0 then 1 else Complex.I / (k : ℂ)

@[simp] lemma coeff_zero : coeff 0 = 1 := ite_eq_left rfl

lemma coeff_neg (k : ℝ) : coeff (-k) = conj (coeff k) := by
  by_cases h : k = 0
  · simp [h]
  simp [coeff, h, div_neg, neg_div]

lemma coeff_norm {k : ℝ} (h : k ≠ 0) : ‖coeff k‖ = 1 / |k| := by simp [coeff, h]

lemma coeff_small {k} (hk : Snapped p k) (hne : k ≠ 0) :
    ‖coeff k‖ ≤ p.κ ^ (-2.999 : ℝ) := by rw [coeff_norm hne]; payfund [hk.lo hne]

lemma coeff_bound {k} (hk : Snapped p k) : ‖coeff k‖ ≤ 1 := by
  by_cases h : k = 0
  · simp [h]
  payfund [coeff_small hk h]

lemma coeff_phase {k : ℝ} (hne : k ≠ 0) :
    coeff k * (Complex.I * k) = -1 := by
  rw [coeff, ite_eq_right hne, div_mul_eq_mul_div, ← mul_assoc, Complex.I_mul_I,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hne)]

def edge (k : ℝ) : Matrix3 := if k = 0 then 0 else -curlCoeff 0

lemma norm_edge (k) : ‖edge k‖ ≤ 1 := by
  rw [edge]
  split
  · norm_num
  rw [norm_neg]; exact curl_op.le _

@[scoped simp] lemma bar_unitVec (i) : bar (unitVec i) = unitVec i := by ext; simp

lemma bar_curlCoeff (i) (v) : bar (curlCoeff i v) = curlCoeff i (bar v) := by
  unfold bar
  rw [curlCoeff_apply, conjVec_cross, bar_unitVec, curlCoeff_apply]

lemma bar_edge (k v) : bar (edge k v) = edge (-k) (bar v) := by
  rw [edge, edge]
  simp only [neg_eq_zero]
  split
  · exact bar.map_zero
  rw [neg_apply, map_neg, bar_curlCoeff]; rfl

/-- Curl coefficient applied to a reference derivative. Cf. `diffCLM`
for the contraction without a frame change. -/
def rotor (f : Frame) : (R3 →L[ℝ] C3) →L[ℝ] C3 :=
  ∑ i, ((curlCoeff i).restrictScalars ℝ).comp
    (ContinuousLinearMap.apply ℝ C3 (f.matrix (unitVec i)))

lemma rotor_apply (f : Frame) (D) :
    rotor f D = ∑ i, curlCoeff i (D (f.matrix (unitVec i))) := by
  rw [rotor, sum_apply]
  rfl

-- Avoid expensive coercion unfolding while working with this sum of CLMs.
attribute [local irreducible] rotor

lemma rotor_bound (f : Frame) : ‖rotor f‖ ≤ 6 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro D
  rw [rotor_apply]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, ‖D‖ * 2 := Finset.sum_le_sum fun i _ => by
      pay [(curl_op (𝕜 := ℂ)).le i, f.norm_matrix, norm_unitVec (𝕜 := ℝ) i]
    _ = _ := by simp; ring

lemma rotor_bar (f D) : rotor f (bar.comp D) = bar (rotor f D) := by
  rw [rotor_apply, rotor_apply, map_sum]
  simp_rw [bar_curlCoeff]
  rfl

/-- Curl at carrier k in reference coordinates (see `curl_packet`). -/
def vortex (f : Frame) (k : ℝ) : Gear where
  matrix := edge k
  run := (Gear.byMatrix (edge k)).run + {
    toFun := fun F x => coeff k • rotor f (fderiv ℝ (polish F) x)
    map_add' := by
      intro F G
      funext x
      rw [map_add, fderiv_add (polish_diff F x) (polish_diff G x), map_add, smul_add]
      rfl
    map_smul' := by
      intro t F
      funext x
      rw [map_smul, fderiv_const_smul (polish_diff F x), map_smul, smul_comm]
      rfl
  }

lemma vortex_def (f k F x) :
    (vortex f k).run F x = edge k (F x) + coeff k • rotor f (fderiv ℝ (polish F) x) :=
  rfl

lemma vortex_actual (f k) {F} (hF : Differentiable ℝ F) (x) :
    (vortex f k).run F x = edge k (F x) + coeff k • rotor f (fderiv ℝ F x) := by
  rw [vortex_def, polish_eq hF]

lemma vortex_mirror (f k) : Mirrors (vortex f k) (vortex f (-k)) where
  run F := by
    funext x
    simp only [Function.comp_apply, vortex_def, polish_bar]
    rw [fderiv_comp x bar.differentiableAt (polish_diff F x), bar.fderiv, rotor_bar,
      map_add, bar_smul, bar_edge, coeff_neg]
  matrix v := (bar_edge k v).symm

lemma vortex_near (f : Frame) (k) (s : Scale p) {low : Prop} (h : ¬ low) :
    Near s low (vortex f k) 1 (vortex f k).matrix (6 * ‖coeff k‖ * s.price) where
  time := zero_le_one
  err := by payfund []
  constant v := by
    funext x
    rw [vortex_actual _ _ (differentiable_const v), fderiv_const_apply,
      map_zero, smul_zero, add_zero]; rfl
  advance {K n F A} hF hn ht := by
    refine ⟨?_, fun a => (h a).elim⟩
    have e : (vortex f k).run F - (vortex f k).matrix ∘ F =
        (coeff k • (1 : Matrix3)) ∘ (rotor f ∘ fderiv ℝ F) := by
      funext x
      change (vortex f k).run F x - edge k (F x) = _
      rw [vortex_actual _ _ hF.cloth.diff, add_sub_cancel_left]
      rfl
    rw [e]
    have hs := hF.step hn ((le_add_of_nonneg_right zero_le_one).trans ht)
    refine ((hs.map (rotor f)).post _).relax ?_
    rw [norm_smul, norm_one]
    payfund [rotor_bound f, hF.nn]

/-! ### Curl identity -/

def imaginary (L : R3 →L[ℝ] ℝ) := Complex.I • Complex.ofRealCLM.comp L

lemma cis_has (L : R3 →L[ℝ] ℝ) (x) :
    HasFDerivAt (fun y => cis (L y)) (cis (L x) • imaginary L) x :=
  (imaginary L).hasFDerivAt.cexp

def waveFreq (k : ℝ) : R3 →L[ℝ] ℝ := k • EuclideanSpace.proj 0

lemma wave_has (k x) :
    HasFDerivAt (wave k) (wave k x • imaginary (waveFreq k)) x :=
  cis_has (waveFreq k) x

lemma grad_wave (k x) :
    grad (wave k) x = (wave k x * (Complex.I * k)) • unitVec 0 := by
  ext i
  change fderiv ℝ (wave k) x (unitVec i) = _ * unitVec 0 i
  rw [(wave_has k x).fderiv]
  change wave k x * (Complex.I * ↑(k * (unitVec i : R3) 0)) = _
  by_cases h : i = 0
  · simp [h]
  simp [h, Ne.symm h]

lemma coeff_edge (k v) :
    (coeff k * (Complex.I * k)) • cross (unitVec 0) v = edge k v := by
  by_cases h : k = 0
  · simp [h, edge]
  rw [edge, ite_eq_right h, coeff_phase h, neg_one_smul]; rfl

lemma curl_packet {f : Frame} {w : R3 → R3} {F : Field}
    (k : ℝ) (x : R3) (hF : Differentiable ℝ F)
    (hd : HasFDerivAt (F ∘ w) ((fderiv ℝ F (w x)).comp f.matrix) x) :
    curl (fun y => (coeff k * wave k y) • F (w y)) x =
      wave k x • (vortex f k).run F (w x) := by
  have hrot : curl (F ∘ w) x = rotor f (fderiv ℝ F (w x)) := by
    rw [rotor_apply, curl_op.apply]
    simp only [partialDeriv, hd.fderiv]; rfl
  simp_rw [mul_smul]
  change curl (fun y => coeff k • wave k y • (F ∘ w) y) x = _
  rw [curl_op.const_smul, curl_smul (wave_has k x).differentiableAt hd.differentiableAt,
    grad_wave, cross_smul_left, hrot, vortex_actual _ _ hF]
  rw [smul_add, smul_add, ← coeff_edge, Function.comp_apply, mul_smul,
    smul_comm (coeff k) (wave k x), ← mul_smul (coeff k) (Complex.I * k),
    smul_comm (coeff k) (wave k x)]

/-! ## Sorting

All formulas here in reference coordinates; coupling will be proved
separately, including matching the nominal communication pressure.
-/

/-- Rotor shear through the tilt. -/
def bend (f : Frame) : Matrix3 :=
  1 - (face f.sign : ℂ) • elementary 0 1

/-- Vortex received (high frequency); output modulated at tilted phase. -/
def hear (p : TierBudgets) (f : Frame) (k : ℝ) :=
  (Gear.byMatrix (bend f)).comp <|
  (heat p f).comp <| (vortex f k).comp (wash p f k)

/-- Unnormalized diagonal axis, in the orientation to send to `f`. -/
def diagonal (f : Frame) : C3 :=
  (face f.sign : ℂ) • unitVec 0 + unitVec 1

def kick (f : Frame) (d : ℂ) : Matrix3 :=
  d • crossCLM ℂ (diagonal f)

/-- Final heats. -/
def finish (p : TierBudgets) (f : Frame) (k : ℝ) :=
  (heat p f).comp (wash p f k)

/-- One doubling for a *constant* normalized incoming pressure coefficient d
(from the other seat). The low case (k=0) uses the `Transverse` invariant;
then no change of vector is needed through the tilt. -/
def sorting (p : TierBudgets) (f : Frame) (k : ℝ) (d : ℂ) :=
  (heat p f.next).comp (
    if k = 0 then finish p f 0
    else (Gear.byMatrix (kick f d)).comp (hear p f k))

lemma bend_bound (f) : ‖bend f‖ ≤ 2 := by
  rw [bend]
  refine (norm_sub_le ..).trans ?_
  rw [norm_one, norm_smul, Complex.norm_real, Real.norm_eq_abs, face_abs, one_mul]
  exact (add_le_add le_rfl (norm_el ..)).trans_eq (by norm_num)

lemma diagonal_bound (f) : ‖diagonal f‖ ≤ 2 := by
  rw [diagonal]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_unitVec, norm_unitVec, Complex.norm_real, Real.norm_eq_abs,
    face_abs]
  norm_num

lemma kick_bound (f d) : ‖kick f d‖ ≤ ‖d‖ * 2 := by
  rw [kick, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((crossCLM ℂ).le_opNorm _).trans ?_
  exact (mul_le_mul norm_crossCLM_le (diagonal_bound f) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

lemma bend_apply (f v) :
    bend f v = v - (face f.sign : ℂ) • v 1 • unitVec 0 := by
  rw [← elementary_apply]; rfl

lemma bar_bend (f v) : bend f (bar v) = bar (bend f v) := by
  rw [bend_apply, bend_apply, map_sub, bar_smul, bar_smul, bar_unitVec, Complex.conj_ofReal]
  rfl

lemma kick_apply (f d v) : kick f d v = d • cross (diagonal f) v := rfl

lemma bar_kick (f d v) : kick f (conj d) (bar v) = bar (kick f d v) := by
  have h : bar (diagonal f) = diagonal f := by
    rw [diagonal, map_add, bar_smul, bar_unitVec, bar_unitVec, Complex.conj_ofReal]
  rw [kick_apply, kick_apply, bar_smul]
  rw [bar, conjVec_cross, h]

lemma kick_y (f d v) :
    kick f d v 1 = -(d * face f.sign) * v 2 := by
  rw [kick_apply]
  change d * ((diagonal f) 2 * v 0 - (diagonal f) 0 * v 2) = _
  simp [diagonal, mul_assoc]

section
variable (f : Frame) (s : Scale p)

lemma hear_mirror (k) : Mirrors (hear p f k) (hear p f (-k)) :=
  (Mirrors.byMatrix (bar_bend f)).comp <|
  (heat_mirror f).comp ((vortex_mirror f k).comp (mist_mirror f k _))

lemma finish_mirror (k) : Mirrors (finish p f k) (finish p f (-k)) :=
  (heat_mirror f).comp (mist_mirror f k _)

lemma sorting_mirror (k d) : Mirrors (sorting p f k d) (sorting p f (-k) (conj d)) := by
  unfold sorting
  apply Mirrors.comp (heat_mirror _)
  simp only [neg_eq_zero]
  split
  · simpa only [neg_zero] using finish_mirror (p := p) f 0
  exact (Mirrors.byMatrix (bar_kick f d)).comp (hear_mirror f k)

lemma heat_mat : (heat p f).matrix = 1 := mist_zero f _

lemma finish_mat (k) : (finish p f k).matrix = (wash p f k).matrix :=
  show (heat p f).matrix * _ = _ by rw [heat_mat, one_mul]

lemma hear_mat (k) :
    (hear p f k).matrix = bend f * (edge k * (wash p f k).matrix) :=
  show bend f * ((heat p f).matrix * _) = _ by rw [heat_mat, one_mul]; rfl

lemma sorting_zero (d) : (sorting p f 0 d).matrix = 1 := by
  rw [sorting, ite_eq_left rfl]
  change (heat p f.next).matrix * _ = _
  rw [heat_mat, one_mul, finish_mat]
  exact mist_zero f _

lemma sorting_high {k} (hne : k ≠ 0) (d) :
    (sorting p f k d).matrix = kick f d * (hear p f k).matrix := by
  rw [sorting, ite_eq_right hne]
  change (heat p f.next).matrix * _ = _
  rw [heat_mat, one_mul]; rfl

lemma hear_bound (k) : ‖(hear p f k).matrix‖ ≤ 2 := by
  rw [hear_mat]
  pay [bend_bound f, norm_edge k, mist_bound (p := p) f k false]

lemma sorting_bound (k) {d} (h : ‖d‖ ≤ 4) : ‖(sorting p f k d).matrix‖ ≤ 16 := by
  by_cases hne : k = 0
  · rw [hne, sorting_zero, norm_one]
    norm_num
  rw [sorting_high f hne]
  pay [kick_bound f d, hear_bound (p := p) f k, h]

lemma hear_z {k} (hne : k ≠ 0) (v) :
    (hear p f k).matrix v 2 = - ((wash p f k).matrix v) 1 := by
  rw [hear_mat]
  suffices ∀ w : C3, (bend f (edge k w)) 2 = - w 1 from this _
  intro w
  rw [edge, ite_eq_right hne, bend_apply]
  simp [cross]

lemma finish_near (low k) :
    Near s low (finish p f k) 2 (finish p f k).matrix (64 * p.mist * s.price) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  apply ((mist_near f s low 0 true).comp (mist_near f s low k false)).relax
  payfund [mist_bound (p := p) f k false, mist_bound (p := p) f 0 true]

lemma hear_near {k low} (hk : Snapped p k) (hne : k ≠ 0) (hl : ¬ low) :
    Near s low (hear p f k) 3 (hear p f k).matrix (65536 * p.mist * s.price) := by
  rw [show (3 : ℝ) = 1 + 1 + 1 + 0 by norm_num]
  apply ((Near.byMatrix (bend f) (fun a => (hl a).elim)).comp
    ((mist_near f s low 0 true).comp
      ((vortex_near f k s hl).comp (mist_near f s low k false)))).relax
  have h : ‖(vortex f k).matrix‖ ≤ 1 := norm_edge k
  payfund [mist_bound (p := p) f k false, mist_bound (p := p) f 0 true,
    bend_bound f, h, coeff_small hk hne]

lemma sorting_near {k low} (hk : Snapped p k) (hl : low → k = 0) {d} (hd : ‖d‖ ≤ 4) :
    Near s low (sorting p f k d) 4 (sorting p f k d).matrix (1e12 * p.mist * s.price) := by
  rw [sorting]
  split
  · apply (((mist_near f.next s low 0 true).comp (finish_near f s low 0)).pad
      (by norm_num : (2 : ℝ) + 1 ≤ 4)).relax
    rw [finish_mat]
    payfund [mist_bound (p := p) f.next 0 true, mist_bound (p := p) f 0 false]
  rename_i hne
  have h : ¬ low := mt hl hne
  rw [show (4 : ℝ) = 3 + 0 + 1 by norm_num]
  apply ((mist_near f.next s low 0 true).comp
    ((Near.byMatrix (kick f d) (fun a => (h a).elim)).comp (hear_near f s hk hne h))).relax
  payfund [mist_bound (p := p) f.next 0 true, hear_bound (p := p) f k, kick_bound f d, hd]

end

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
