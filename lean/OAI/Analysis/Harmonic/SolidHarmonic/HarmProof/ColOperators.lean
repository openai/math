module

public import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.ColEvaluation
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import OAI.Analysis.VectorCalculus.Basic
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.VectorRepresentatives

/-! # Operators on Col harmonic velocity jets

Transfer operators (translations, scalings) and rotations, with
representatives and bounds. We apply the tools in `ColEvaluation`,
in particular the descent of growth bounds for smooth families of
linear maps (`PolyJet`).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

noncomputable section

namespace SolidHarmonic.HarmProof

open AsymptoticField Set Filter
open scoped ContDiff FastNormed FastVector FastRealJet FastCol FastVJet
open VJet

/-! ## Transfers -/

section

/-! ### Scale operator at standard level -/

variable {d : ℕ}

public theorem poly_scale (d) : PolyJet d (scale (d := d)) := by
  apply Dilation.bound
  apply dilation_clm
  · refine contDiff_clm_apply_iff.mpr fun j => contDiff_pi.mpr fun i => ?_
    simp only [scale_apply]
    exact (contDiff_id.pow _).smul contDiff_const
  intro r hr
  refine ⟨.id .., scale r, ?_, fun t j => (scale_scale j r t).symm⟩
  apply (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
  exact scale_ge d hr

/-! ### General lemmas -/

variable [Scale]

local notation "J" => Col (VJet d)

section

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X (fun _ => E)]
    [ModelNorm X (fun _ => E)] {L : E → VJet d →L[ℝ] VJet d} {k : ℕ}

theorem PolyJet.represents_action (h : PolyJet k L)
    {x' : ℕ → E} {x : X} {j' : ℕ → VJet d} {j : J}
    (hx : Represents x' x) (hj : Represents j' j) :
    Represents (fun i => L (x' i) (j' i)) (action J L x j) :=
  (h.rep.repOn trivial hx).actCLM _ hj

theorem PolyJet.regular_action (h : PolyJet k L) :
    Regular (fun z : X × J => action J L z.1 z.2) :=
  (action_smooth h.rep SMRepOn.id.fst SMRepOn.id.snd (mapsTo_univ _ _)).regOn

theorem PolyJet.jetNorm_action (h : PolyJet k L)
    {R A : ℝ} {x : X} {j : J} (hx : max 1 ‖x‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {j' | ‖j'‖ ≤ A})
      (fun z => action J L z.1 z.2) (x, j) (R ^ k * A) :=
  action_jetNorm (jetNorm_fst ((le_max_right ..).trans hx)) (jetNorm_snd hj) (h.cjet hx)

end

/-! ### Representatives -/

theorem eq_action {L : R3 → VJet d →L[ℝ] VJet d} (h : PolyJet d L) (p : AsymptoticVector3) :
    actCLM J J (DCol.lift fun i => L (WithLp.toLp 2 (reprSeq p i))) =
      action J L (CEu.ofVc p) := by
  unfold action
  have hr := h.rep.repOn trivial (Rep.toEuclid (represents_reprSeq p))
  rw [(DCol.represents_lift hr.poly).eq hr]

public theorem ctranslate_action [Translation] (p : AsymptoticVector3) :
    ctranslate p = action J translate (CEu.ofVc p) :=
  eq_action (poly_translate d) p

public theorem ctranslateOut_action [HarmShift] (p : AsymptoticVector3) :
    ctranslateOut p = action J translateOut (CEu.ofVc p) :=
  eq_action (poly_translateOut d) p

section

variable {j' : ℕ → VJet d} {j : Col (VJet d)} {r' : ℕ → ℝ}
  {r : 𝓡} {p' : ℕ → R3} {p : AsymptoticVector3}

theorem scaleRep (hr : Represents r' r) (hj : Represents j' j) :
    Represents (fun i => scale (r' i) (j' i)) (cscale r j) :=
  (poly_scale d).represents_action hr hj

theorem translateRep [Translation] (hp : VRep p' p) (hj : Represents j' j) :
    Represents (fun i => translate (p' i) (j' i)) (ctranslate p j) := by
  rw [ctranslate_action]
  exact (poly_translate d).represents_action (Rep.toEuclid hp) hj

end

theorem shiftRep [Translation] [HarmShift] : ColShiftRep where
  represents_ccut e _ _ hj := (represents_fixed (cut e)).actCLM _ hj
  represents_cscale := scaleRep
  represents_cscaleOut hr hj hne := by
    simp only [scaleOut_eq, cscaleOut, smul_apply]
    exact ((hr.inv hne).pow 3).smul (scaleRep (hr.inv hne) hj)
  represents_ctranslate := translateRep
  represents_ctranslateOut hp hj := by
    rw [ctranslateOut_action]
    exact (poly_translateOut _).represents_action (Rep.toEuclid hp) hj
  represents_cdown hn hp hj hne :=
    (hn.inv hne).smul (scaleRep (hn.inv hne) (translateRep hp hj))

/-! ### Algebra -/

section

variable [ColShiftRep]

theorem scale_comp (j : J) (r s) :
    cscale s (cscale r j) = cscale (r * s) j := by
  have hj := represents_reprSeq j
  have hr := represents_reprSeq r
  have hs := represents_reprSeq s
  exact (represents_cscale hs (represents_cscale hr hj)).eq_of_eq (represents_cscale (hr.mul hs) hj)
    (.of_forall fun _ => scale_scale ..)

theorem scale_one_eq (j : J) : cscale 1 j = j :=
  (represents_cscale Represents.one (represents_reprSeq j)).eq_of_eq (represents_reprSeq j)
    (.of_forall fun _ => scale_one _)

variable [ColFunctions]

theorem eval_scale_ceq (j : J) (r x) : ceval (cscale r j) x = ceval j (r • x) := by
  have hj := represents_reprSeq j
  have hr := represents_reprSeq r
  have hx := vrep_seq x
  exact (represents_ceval (represents_cscale hr hj) hx).eq_of_eq (represents_ceval hj (hx.smul hr))
    (.of_forall fun _ => eval_scale ..)

theorem outer_scale_ceq (j : J) {r} (hr : 0 < r) (x) :
    couter (cscaleOut r j) x = couter j (r • x) := by
  by_cases hx : x = 0
  · simp [hx, couter]
  have hj := represents_reprSeq j
  have rr := represents_reprSeq r
  have rx := vrep_seq x
  exact (represents_couter (represents_cscaleOut rr hj hr.ne') rx hx).eq_of_eq
    (represents_couter hj (rx.smul rr) (smul_ne_zero hr.ne' hx))
    ((Represents.zero.lt rr hr).mono fun _ hi => outer_scaleOut _ hi _)

theorem eval_translate_ceq [Translation] (j : J) (p x) :
    ceval (ctranslate p j) x = ceval j (p + x) := by
  have hj := represents_reprSeq j
  have hp := vrep_seq p
  have hx := vrep_seq x
  exact (represents_ceval (represents_ctranslate hp hj) hx).eq_of_eq (represents_ceval hj (hp.add hx))
    (.of_forall fun _ => eval_translate ..)

theorem shiftAlgebra [Translation] : ColShiftAlgebra where
  ceval_ccut j e h := by
    funext x
    have hj := represents_reprSeq j
    have hx := vrep_seq x
    exact (represents_ceval (represents_ccut e hj) hx).eq_of_eq (represents_ceval hj hx)
      (.of_forall fun _ => congrFun (eval_cut _ h) _)
  couter_ccut j e h := by
    funext x
    by_cases hx : x = 0
    · simp [hx, couter]
    have hj := represents_reprSeq j
    have rx := vrep_seq x
    exact (represents_couter (represents_ccut e hj) rx hx).eq_of_eq (represents_couter hj rx hx)
      (.of_forall fun _ => congrFun (outer_cut _ h) _)
  ceval_cscale := eval_scale_ceq
  couter_cscaleOut := outer_scale_ceq
  ceval_ctranslate := eval_translate_ceq
  ceval_cdown j n p x := by
    rw [cdown, smul_apply, ContinuousLinearMap.comp_apply, ceval_smul,
      eval_scale_ceq, eval_translate_ceq]
  cscale_cscale := scale_comp
  cscaleOut_cscaleOut j r s := by
    simp only [cscaleOut, smul_apply, map_smul, scale_comp, smul_smul]
    rw [← mul_pow, mul_inv]
  cscale_one := scale_one_eq
  cscaleOut_one j := by simp [cscaleOut, scale_one_eq]
  ccut_self j :=
    (represents_ccut _ (represents_reprSeq j)).eq_of_eq (represents_reprSeq j)
      (.of_forall fun _ => cut_self _)
  ccut_ccut j h :=
    (represents_ccut _ (represents_ccut _ (represents_reprSeq j))).eq_of_eq
      (represents_ccut _ (represents_reprSeq j)) (.of_forall fun _ => cut_cut _ h)
  ccut_cscale j e r :=
    (represents_ccut e (represents_cscale (represents_reprSeq r) (represents_reprSeq j))).eq_of_eq
      (represents_cscale (represents_reprSeq r) (represents_ccut e (represents_reprSeq j)))
      (.of_forall fun _ => cut_scale ..)

end

/-! ### Bounds -/

theorem scale_norm (d) (r) : ‖cscale (d := d) r‖ ≤ (max 1 ‖r‖) ^ d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j =>
    ((poly_scale d).jetNorm_action (x := r) (j := j) le_rfl le_rfl).norm

theorem scaleOut_norm (d) (r) :
    ‖cscaleOut (d := d) r‖ ≤ ‖r‖⁻¹ ^ 3 * (max 1 ‖r‖⁻¹) ^ d := by
  rw [cscaleOut, norm_smul, norm_pow, norm_inv, ← norm_inv]
  exact mul_le_mul_of_nonneg_left (scale_norm ..) (by positivity)

omit [Scale] in
theorem norm_high (j : VJet d) (e : ℕ) {r : ℝ} (hr : ‖r‖ ≤ 1) :
    ‖scale r (j - cut d (cut e j))‖ ≤ ‖r‖ ^ (e + 1) * ‖j‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [scale_apply, norm_smul, norm_pow, Pi.sub_apply, cut_apply]
  split
  · rw [cut_apply, dite_eq_left i.isLt, sub_self, norm_zero, mul_zero]
    positivity
  · rw [sub_zero]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hr (by omega))
      (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)

theorem cnorm_high [ColShiftRep] {j : J} {e : ℕ} {r : 𝓡} (hj : ccut e j = 0)
    (hr : ‖r‖ ≤ 1) : ‖cscale r j‖ ≤ ‖r‖ ^ (e + 1) * ‖j‖ := by
  rcases hr.eq_or_lt with h | h
  · refine ((cscale r).le_opNorm j).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa [h] using scale_norm d r
  have rj := represents_reprSeq j
  have rr := represents_reprSeq r
  have rh := rj.sub (represents_ccut d (represents_ccut e rj))
  rw [hj, map_zero, sub_zero] at rh
  have hev := rr.eventually_lt (r := 0) (by simpa)
  have hh := (represents_cscale rr rh).cmag.le ((rr.cmag.pow (e + 1)).mul rj.cmag)
    (hev.mono fun _ hi => norm_high _ _ (by simpa using hi.le))
  simpa only [norm_mul, norm_pow, norm_cmag] using norm_mono_cmag hh

section

variable {p : AsymptoticVector3} {j : Col (VJet d)} {R A : ℝ}

theorem jetNorm_translate [Translation] (hp : max 1 ‖p‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => ctranslate z.1 z.2) (p, j) (R ^ d * A) := by
  simp only [ctranslate_action]
  exact action_jetNorm (jetNorm_ofVc (jetNorm_fst ((le_max_right ..).trans hp))) (jetNorm_snd hj)
    ((poly_translate d).cjet hp)

theorem jetNorm_down [Translation] {n : 𝓡} (hn : 1 ≤ ‖n‖) (hp : max 1 ‖p‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => cdown n z.1 z.2) (p, j) (‖n‖⁻¹ * R ^ d * A) := by
  rw [mul_assoc, ← norm_inv]
  have h := jetNorm_translate hp hj
  refine (JetBound.const n⁻¹).smul ((h.clm (cscale n⁻¹)).mono
    (mul_le_of_le_one_left h.nonneg ?_))
  simpa [max_eq_left (inv_le_one_of_one_le₀ hn)] using scale_norm d n⁻¹

theorem jetNorm_up [HarmShift] {n : 𝓡} (hn : 1 ≤ ‖n‖) (hp : max 1 ‖p‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => cup n z.1 z.2) (p, j) (‖n‖⁻¹ ^ 2 * R ^ d * A) := by
  have he : ‖n‖⁻¹ ^ 2 * R ^ d * A = ‖n‖ * (R ^ d * (‖n‖⁻¹ ^ 3 * A)) := by
    have := one_pos.trans_le hn
    field_simp
  rw [he]
  simp only [cup, smul_apply, ContinuousLinearMap.comp_apply, ctranslateOut_action]
  refine (JetBound.const n).smul ?_
  refine action_jetNorm (jetNorm_ofVc (jetNorm_fst ((le_max_right ..).trans hp)).neg)
    (((jetNorm_snd hj).clm (cscaleOut n)).mono ?_)
    ((poly_translateOut d).cjet (show max 1 ‖-p‖ ≤ R from by rwa [norm_neg]))
  refine mul_le_mul_of_nonneg_right ?_ ((norm_nonneg _).trans hj)
  simpa [max_eq_left (inv_le_one_of_one_le₀ hn)] using scaleOut_norm d n

end

theorem regular_actor {L : R3 → VJet d →L[ℝ] VJet d} (h : PolyJet d L) :
    Regular (fun z : AsymptoticVector3 × J => action J L (CEu.ofVc z.1) z.2) :=
  RegularOn.comp (f := fun z : AsymptoticVector3 × J => (CEu.ofVc z.1, z.2)) h.regular_action
    ((CEu.ofVc_smooth.regOn.comp RegularOn.id.fst (mapsTo_univ _ _)).prod RegularOn.id.snd)
    (mapsTo_univ _ _)

theorem regular_translate [Translation] (d) :
    Regular (fun z : AsymptoticVector3 × Col (VJet d) => ctranslate z.1 z.2) := by
  simp only [ctranslate_action]
  exact regular_actor (poly_translate d)

theorem regular_translateOut [HarmShift] (d) :
    Regular (fun z : AsymptoticVector3 × Col (VJet d) => ctranslateOut z.1 z.2) := by
  simp only [ctranslateOut_action]
  exact regular_actor (poly_translateOut d)

theorem shiftBounds [Translation] [HarmShift] [ColShiftRep] : ColShiftBounds where
  norm_ccut_le _ _ := (norm_actCLM ..).trans_le (norm_fixed_le _)
  norm_cscale_le := scale_norm
  norm_cscaleOut_le := scaleOut_norm
  regular_ctranslate := regular_translate
  regular_ctranslateOut := regular_translateOut
  regular_cdown d n :=
    (RegularOn.const n⁻¹).smul (RegularOn.clm (regular_translate d) (cscale n⁻¹))
  regular_cup d n :=
    (RegularOn.const n).smul (RegularOn.comp (f := fun z : AsymptoticVector3 × Col (VJet d) =>
      (-z.1, cscaleOut n z.2)) (regular_translateOut d)
      (RegularOn.id.fst.neg.prod (RegularOn.id.snd.clm _)) (mapsTo_univ _ _))
  cjet_ctranslate := jetNorm_translate
  cjet_ctranslateOut hp hj := by
    simp only [ctranslateOut_action]
    exact action_jetNorm (jetNorm_ofVc (jetNorm_fst ((le_max_right ..).trans hp))) (jetNorm_snd hj)
      ((poly_translateOut _).cjet hp)
  cjet_cdown hn _ _ _ _ := jetNorm_down hn
  cjet_cup hn _ _ _ _ := jetNorm_up hn
  norm_cscale_small := cnorm_high
  regular_cscale d := (poly_scale d).regular_action
  cjet_cscale hr hj := (poly_scale _).jetNorm_action hr hj

end

/-! ## Rotation -/

section

open Matrix
open scoped Matrix.Norms.Elementwise
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {Q : Mat₃} {k d : ℕ}

/-! ### Trace-free condition and explicit formulas -/

def pull (Q : Mat₃) (m : Solid k) : R3 [×k]→L[ℝ] ℝ :=
  m.tensor.compContinuousLinearMap (fun _ => matEquiv Qᵀ)

theorem pull_eq (Q : Mat₃) (m : Solid k) (v) :
    pull Q m v = m.tensor (matEquiv Qᵀ ∘ v) := rfl

theorem unit_expansion (Q : Mat₃) (i) :
    matEquiv Qᵀ (unitVec i) = ∑ j, Q i j • unitVec j := by
  refine (sum_unitVec _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (· • unitVec j) (mentry_matEquiv Qᵀ j i)

theorem trace_rot (h : Qᵀ * Q = 1) (B : R3 →L[ℝ] R3 →L[ℝ] ℝ) :
    ∑ i, B (matEquiv Qᵀ (unitVec i)) (matEquiv Qᵀ (unitVec i)) =
      ∑ j, B (unitVec j) (unitVec j) := by
  have diag (j k) : ∑ i, Q i j * Q i k = if j = k then 1 else 0 := by
    change (Qᵀ * Q) j k = _
    rw [h, Matrix.one_apply]
  simp only [unit_expansion, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, diag]
  simp

theorem pull_mem (h : Qᵀ * Q = 1) (m : Solid k) :
    pull Q m ∈ solidSub k := by
  constructor
  · intro v σ
    exact m.tensor_perm (matEquiv Qᵀ ∘ v) σ
  match k with
  | 0 | 1 => trivial
  | n + 2 =>
    intro v
    simp only [pull_eq, Fin.comp_snoc]
    simp only [← ContinuousMultilinearMap.curryRight_apply]
    rw [trace_rot h]
    simpa only [ContinuousMultilinearMap.curryRight_apply] using
      m.tensor_trace (matEquiv Qᵀ ∘ v)

theorem rotate_tensor (h : Qᵀ * Q = 1) (m : Solid k) :
    (m.rotate Q).tensor = pull Q m :=
  Solid.tensor_project (pull_mem h m)

theorem rotate_grad (h : Qᵀ * Q = 1) (m : Solid (k + 1)) (x) :
    (m.rotate Q).grad x = matEquiv Q (m.grad (matEquiv Qᵀ x)) := by
  ext i
  change _ = ∑ j, Q i j * m.grad (matEquiv Qᵀ x) j
  simp only [Solid.grad_eq, rotate_tensor h, pull_eq, Fin.comp_snoc]
  simp only [← ContinuousMultilinearMap.curryRight_apply, unit_expansion, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem rotate_apply (Q : Mat₃) (j : VJet d) (i) :
    rotate Q j i = Solid.rotate Q (j i) := rfl

theorem rotateProof : Rotate where
  tensor_rotate h m v := by rw [rotate_tensor h]; exact pull_eq _ _ _
  eval_rotate h j x := by
    simp only [eval_eq_sum, rotate_apply, rotate_grad h, map_sum]

/-! ### Smooth dependence -/

theorem pull_smul (m : Solid k) (r : ℝ) (Q : Mat₃) :
    pull (r • Q) m = r ^ k • pull Q m := by
  ext v
  rw [_root_.smul_apply, pull_eq, pull_eq, transpose_smul, map_smul]
  simp [Function.comp_def, ContinuousMultilinearMap.map_smul_univ]

theorem rotate_smul (m : Solid k) (r : ℝ) (Q : Mat₃) :
    m.rotate (r • Q) = r ^ k • m.rotate Q := by
  change Solid.project (pull _ m) = _
  rw [pull_smul, map_smul]
  rfl

theorem smooth_rotate (m : Solid k) :
    ContDiff ℝ ∞ (fun Q : Mat₃ => m.rotate Q) := by
  let L := m.tensor.compContinuousLinearMapLRight (E := fun _ => R3)
  have h : ContDiff ℝ ∞ L := contDiff_iff_contDiffAt.mpr fun _ => L.analyticAt.contDiffAt
  let T : Mat₃ →ₗ[ℝ] R3 →L[ℝ] R3 := ((transposeLinearEquiv ..).trans matEquiv).toLinearMap
  have h' := h.comp (contDiff_pi.mpr fun _ => T.toContinuousLinearMap.contDiff)
  exact Solid.project.contDiff.comp h'

public theorem poly_rotate (d) : PolyJet (d + 1) (rotate (d := d)) := by
  apply Dilation.bound
  apply dilation_clm
  · exact contDiff_clm_apply_iff.mpr fun j => contDiff_pi.mpr fun i => smooth_rotate (j i)
  intro r hr
  refine ⟨r • scale r, .id .., ?_, ?_⟩
  · refine (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
    have hr0 := one_pos.trans_le hr
    rw [norm_smul, Real.norm_of_nonneg hr0.le, pow_succ']
    exact mul_le_mul_of_nonneg_left (scale_ge d hr) hr0.le
  · intro Q j
    funext i
    rw [rotate_apply, rotate_smul]
    change _ = r • scale r (rotate Q j) i
    rw [scale_apply, rotate_apply, smul_smul, pow_succ']

/-! ### Choosing orthogonal representatives -/

open scoped RealInnerProductSpace

variable [Scale]

theorem col_dot {Q : AsymptoticMatrix3} (h : Qᵀ * Q = 1) (j k) :
    Q.col j ⬝ᵥ Q.col k = if j = k then 1 else 0 :=
  show (Qᵀ * Q) j k = _ from by rw [h, Matrix.one_apply]

open InnerProductSpace

section

variable {Q : AsymptoticMatrix3} (h : Qᵀ * Q = 1)
include h

theorem col_len (j) : clen (Q.col j) = 1 :=
  (sq_eq_sq₀ (clen_nonneg _) zero_le_one).mp (by simp [sq_clen, col_dot h])

theorem ortho_norm : ‖Q‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun j k =>
    (norm_le_pi_norm (Q.col k) j).trans_eq (by rw [← norm_clen, col_len h, norm_one])

/-- Taking Gram-Schmidt of representatives of the columns does not
change their classes; hence we may lift a Col rotation to rotations. -/
theorem ortho_represents : ∃ P : ℕ → Mat₃, Represents P Q ∧ ∀ i, (P i)ᵀ * P i = 1 := by
  choose v hv using fun j => VRep.exists_rep (Q.col j)
  let f i j := v j i
  let g i := gramSchmidt ℝ (f i)
  have hg j : VRep (fun i => g i j) (Q.col j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have ht (k : ↥(Finset.Iio j)) : Represents (fun i =>
          (⟪g i k, f i j⟫ / ‖g i k‖ ^ 2) • g i k) (0 : CEu 3) := by
        have lt : k.val < j := Finset.mem_Iio.mp k.property
        have hk := ih k lt
        simp only [← dot_eq_inner]
        have r := ((hk.dot (hv j)).div hk.norm_sq (by simp [col_dot h])).smul (Rep.toEuclid hk)
        rwa [col_dot h, ite_eq_right lt.ne, zero_div, zero_smul] at r
      have r := (Rep.toEuclid (hv j)).sub (Represents.sum ht (Finset.Iio j).attach)
      simp only [Finset.sum_const_zero, sub_zero] at r
      refine r.congr (.of_forall fun i => sub_eq_iff_eq_add.mpr ?_)
      rw [Finset.sum_attach _ (fun k => (⟪g i k, f i j⟫ / ‖g i k‖ ^ 2) • g i k)]
      exact gramSchmidt_def'' ℝ (f i) j
  let b i : OrthonormalBasis (Fin 3) ℝ R3 := gramSchmidtOrthonormalBasis (by simp) (f i)
  have hb j : VRep (fun i => b i j) (Q.col j) := by
    have hz : Q.col j ≠ 0 := clen_pos.mp (by rw [col_len h]; positivity)
    have hn := (hg j).clen
    rw [col_len h] at hn
    have hr : VRep (fun i => gramSchmidtNormed ℝ (f i) j) (Q.col j) := by
      simpa only [inv_one, one_smul] using! (hg j).smul (hn.inv one_ne_zero)
    exact hr.congr (((Rep.toEuclid hr).ev_ne_zero hz).mono fun _ hi =>
      (gramSchmidtOrthonormalBasis_apply _ hi).symm)
  refine ⟨fun i => Matrix.of fun j k => b i k j, fun j k => hb k j, fun i => ?_⟩
  ext j k
  rw [Matrix.one_apply, ← (b i).inner_eq_ite, ← dot_eq_inner]
  rfl

end

/-! ### Transfer -/

theorem represents_rotate {Q : AsymptoticMatrix3} {P : ℕ → Mat₃} (hp : Represents P Q)
    {j : Col (VJet d)} {j' : ℕ → VJet d} (hj : Represents j' j) :
    Represents (fun i => rotate (P i) (j' i)) (crotate Q j) :=
  (poly_rotate d).represents_action hp hj

variable [ColFunctions]

theorem eval_crotate {Q : AsymptoticMatrix3} (h : Qᵀ * Q = 1) (j : Col (VJet d)) (x) :
    ceval (crotate Q j) x = Q *ᵥ ceval j (Qᵀ *ᵥ x) := by
  obtain ⟨P, hp, ho⟩ := ortho_represents h
  have hx := vrep_seq x
  have hj := represents_reprSeq j
  have ht : Represents (fun i => (P i)ᵀ) Qᵀ := fun j k => hp.matEntry k j
  have hy : VRep (fun i => matEquiv (P i)ᵀ (WithLp.toLp 2 (reprSeq x i))) (Qᵀ *ᵥ x) :=
    ht.mulVec hx
  exact (represents_ceval (represents_rotate hp hj) hx).eq_of_eq (hp.mulVec (represents_ceval hj hy))
    (.of_forall fun i => rotateProof.eval_rotate (ho i) _ _)

theorem colRotate : ColRotate where
  represents_crotate hp hj := represents_rotate hp hj
  regular_crotate d := (poly_rotate d).regular_action
  cjet_crotate hQ hj := by
    simpa using! (poly_rotate _).jetNorm_action (max_le le_rfl hQ) hj
  norm_crotate d Q h := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro j
    simpa using! ((poly_rotate d).jetNorm_action (max_le le_rfl (ortho_norm h))
      (show ‖j‖ ≤ ‖j‖ from le_rfl)).norm
  ceval_crotate := eval_crotate

end

/-! ## Links -/

public theorem colShift [HarmTheory] [HarmCol] [HarmShift] : HarmColShift where
  rep := shiftRep
  algebra := by
    intro _
    have := shiftRep
    exact shiftAlgebra
  bounds := by
    intro _
    have := shiftRep
    exact shiftBounds

public theorem colAlgebra [HarmTheory] [HarmCol] : HarmColAlgebra where
  potential := colPotential
  rotate := rotateProof
  crotate := colRotate

end SolidHarmonic.HarmProof

end

end OAI.Analysis.Harmonic
