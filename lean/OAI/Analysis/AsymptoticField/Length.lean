module

public import OAI.Analysis.AsymptoticField.VectorRepresentation
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.Tropical.Trop.Attr

/-!
# Length and radial potentials

Real Colombeau vectors (`AsymptoticVector d`):
* Euclidean length `clen`, Cauchy-Schwarz, differentiation;
* max norm (`cmag`, magnitude);
* outward inverse-square force and (negative) Jacobian;
* regularized Newtonian potential.

Both lengths take values in `𝓡`; their sharp norm is the sharp norm of the vector.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set
open scoped FastNormed FastCol Matrix

/-! ## Euclidean length -/

section

variable [Scale] {d : ℕ}

lemma clen_nonneg (x : AsymptoticVector d) : 0 ≤ clen x := csqrt_nonneg _

@[simp] lemma clen_zero : clen (0 : AsymptoticVector d) = 0 := by simp [clen]

lemma sq_clen (x : AsymptoticVector d) : clen x ^ 2 = x ⬝ᵥ x :=
  sq_csqrt (asymptoticVector_dot_self_nonneg x)

@[simp] lemma norm_clen (x : AsymptoticVector d) : ‖clen x‖ = ‖x‖ := by
  rw [clen, norm_csqrt (asymptoticVector_dot_self_nonneg x), norm_dotProduct_self,
    Real.sqrt_sq (norm_nonneg x)]

@[simp] lemma clen_eq_zero {x : AsymptoticVector d} : clen x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_clen, norm_eq_zero]

@[simp] lemma clen_pos {x : AsymptoticVector d} : 0 < clen x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (clen_nonneg x), ne_comm, Ne, clen_eq_zero]

@[simp] lemma clen_neg (x : AsymptoticVector d) : clen (-x) = clen x := by simp [clen]

lemma clen_smul (r : 𝓡) (x : AsymptoticVector d) : clen (r • x) = |r| * clen x := by
  apply (sq_eq_sq₀ (clen_nonneg _) (mul_nonneg (abs_nonneg _) (clen_nonneg _))).mp
  rw [mul_pow, sq_abs, sq_clen, sq_clen, smul_dotProduct, dotProduct_smul, sq]
  exact (mul_assoc _ _ _).symm

/-- Cauchy-Schwarz for Euclidean length. -/
lemma abs_dot_le_clen (x y : AsymptoticVector d) : |x ⬝ᵥ y| ≤ clen x * clen y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (clen_nonneg _) (clen_nonneg _))
  rw [sq_abs, mul_pow, sq_clen, sq_clen]
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma clen_cross (x y : AsymptoticVector3) (h : x ⬝ᵥ y = 0) :
    clen (x ⨯₃ y) = clen x * clen y := by
  refine (sq_eq_sq₀ (clen_nonneg _) (mul_nonneg (clen_nonneg _) (clen_nonneg _))).mp ?_
  rw [mul_pow, sq_clen, sq_clen, sq_clen, cross_dot_cross, h, zero_mul, sub_zero]

lemma VRep.clen {x : RepresentativeSequence (V d)} {a : AsymptoticVector d} (h : VRep x a) :
    Represents (fun i => ‖x i‖) (clen a) := by
  simpa [AsymptoticField.clen] using h.norm_sq.csqrt

lemma clen_add_le (x y : AsymptoticVector d) : clen (x + y) ≤ clen x + clen y := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  obtain ⟨_, hy⟩ := VRep.exists_rep y
  exact (hx.add hy).clen.le (hx.clen.add hy.clen)
    (Filter.Eventually.of_forall fun _ => norm_add_le ..)

lemma clen_sub_le (x y : AsymptoticVector d) : clen (x - y) ≤ clen x + clen y := by
  simpa [sub_eq_add_neg] using clen_add_le x (-y)

lemma abs_clen_sub_clen_le (x y : AsymptoticVector d) : |clen x - clen y| ≤ clen (x - y) := by
  obtain ⟨_, hx⟩ := VRep.exists_rep x
  obtain ⟨_, hy⟩ := VRep.exists_rep y
  exact (hx.clen.sub hy.clen).abs.le (hx.sub hy).clen
    (Filter.Eventually.of_forall fun _ => abs_norm_sub_norm_le ..)

lemma norm_clen_sub_le (x y : AsymptoticVector d) : ‖clen x - clen y‖ ≤ ‖x - y‖ := by
  simpa only [norm_abs_eq_norm, norm_clen] using
    AsymptoticField.norm_mono (abs_nonneg _) (abs_clen_sub_clen_le x y)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {f : X → AsymptoticVector d} {x : X} {S : Set X}

lemma NearlyInternalOn.clen (hf : NearlyInternalOn f S) : NearlyInternalOn (fun y => clen (f y)) S :=
  (hf.dot hf).csqrt

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

lemma RegularOn.clen (hf : RegularOn f S) (h : ∀ x ∈ S, f x ≠ 0) :
    RegularOn (fun y => clen (f y)) S :=
  (hf.dot hf).csqrt (fun x hx => asymptoticVector_dot_self_pos (h x hx))

lemma RegularAt.clen (hf : RegularAt f x) (h : f x ≠ 0) : RegularAt (fun y => clen (f y)) x :=
  (hf.dot hf).csqrt (asymptoticVector_dot_self_pos h)

lemma HasRegularDerivAlongAt.csqrt {f : X → 𝓡} {v : X} {df : 𝓡}
    (hf : HasRegularDerivAlongAt x v f df) (h : 0 < f x) :
    HasRegularDerivAlongAt x v (fun y => csqrt (f y)) (df / (2 * csqrt (f x))) := by
  refine (hf.after _ (regularAt_csqrt h)).of_eq ?_
  rw [dirDerivWithin_univ, fderiv_eq_smul_deriv,
    (hasDerivAt_csqrt h).deriv, smul_eq_mul, div_eq_mul_inv]

lemma HasRegularDerivAlongAt.clen {w v : X} {df : AsymptoticVector d}
    (hf : HasRegularDerivAlongAt w v f df) (hn : f w ≠ 0) :
    HasRegularDerivAlongAt w v (fun w => clen (f w)) ((f w ⬝ᵥ df) / clen (f w)) := by
  refine ((hf.dot hf).csqrt (asymptoticVector_dot_self_pos hn)).of_eq ?_
  rw [dotProduct_comm df (f w), ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  rfl

lemma JetBound.clen {A : ℝ} (hf : JetBound S f x A) (h : f x ≠ 0) (hA : A ≤ ‖f x‖) :
    JetBound S (fun y => clen (f y)) x A := by
  obtain rfl := hA.antisymm hf.norm
  rw [← norm_clen]
  exact (hf.dot hf).csqrt (asymptoticVector_dot_self_pos h) (by simp [norm_dotProduct_self, sq])

end

lemma ni_clen : NearlyInternal (clen (d := d)) := NearlyInternalOn.id.clen

lemma continuous_clen : Continuous (clen (d := d)) :=
  continuousOn_univ.mp ni_clen.continuousOn

lemma regularAt_clen {x : AsymptoticVector d} (hx : x ≠ 0) : RegularAt clen x := RegularAt.id.clen hx

lemma regularOn_clen : RegularOn (clen (d := d)) {0}ᶜ := RegularOn.id.clen fun _ hx => hx

lemma cjet_clen {x : AsymptoticVector d} (hx : x ≠ 0) : JetBound {v | ‖v‖ ≤ ‖x‖} clen x ‖x‖ :=
  (JetBound.id le_rfl (fun _ h => h)).clen hx le_rfl

lemma dirDerivWithin_clen {x : AsymptoticVector d} (hx : x ≠ 0)
    (v) : dirDerivWithin univ v clen x = (x ⬝ᵥ v) / clen x :=
  (HasRegularDerivAlongAt.id.clen hx).eqn

/-! ## Box vs. Euclidean -/

theorem cmag_exists (x : AsymptoticVector d) [Nonempty (Fin d)] : ∃ i, cmag x = |x i| := by
  simpa only [cmag_real] using cmag_pi_max x

theorem abs_le_cmag (x : AsymptoticVector d) (i : Fin d) : |x i| ≤ cmag x := by
  simpa only [cmag_real] using cmag_apply_le x i

theorem cmag_le_iff_of_nonempty {x : AsymptoticVector d} [Nonempty (Fin d)] {r : 𝓡} :
    cmag x ≤ r ↔ ∀ i, |x i| ≤ r := by
  obtain ⟨i, he⟩ := cmag_exists x
  exact ⟨fun h j => (abs_le_cmag x j).trans h, fun h => he.trans_le (h i)⟩

theorem abs_le_clen (x : AsymptoticVector d) (i : Fin d) : |x i| ≤ clen x := by
  rw [← sq_le_sq₀ (abs_nonneg _) (clen_nonneg _), sq_abs, sq_clen, sq]
  exact component_le_dot_sq x i

theorem cmag_le_clen (x : AsymptoticVector d) : cmag x ≤ clen x := by
  cases isEmpty_or_nonempty (Fin d)
  · simp [Subsingleton.elim x 0]
  exact cmag_le_iff_of_nonempty.mpr (abs_le_clen x)

theorem clen_le_two_mul_cmag (x : AsymptoticVector3) : clen x ≤ 2 * cmag x := by
  rw [← sq_le_sq₀ (clen_nonneg _) (mul_nonneg zero_le_two (cmag_nonneg _)),
    sq_clen, dotProduct, mul_pow]
  have h i : x i * x i ≤ cmag x ^ 2 := by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_cmag _ _) _
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (show (3 : 𝓡) ≤ 2 ^ 2 by norm_num)
    (sq_nonneg (cmag x))

end

/-! ## Force -/

variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {w v : X} {S D : Set X}

variable {f : X → AsymptoticVector3} {df : AsymptoticVector3} {A : ℝ}

omit [Scale] in
private theorem cube_cancel (x : ℝ) : (x ^ 3)⁻¹ * x = (x ^ 2)⁻¹ := by
  by_cases h : x = 0
  · simp [h]
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

@[trop_rule] lemma norm_colForce (x : AsymptoticVector3) :
    ‖colForce x‖ = (‖x‖ ^ 2)⁻¹ := by
  rw [colForce, norm_smul, norm_inv, norm_pow, norm_clen, cube_cancel]

@[fun_prop] lemma reg_colForce (hf : RegularOn f S) (hn : ∀ w ∈ S, f w ≠ 0) :
    RegularOn (fun w => colForce (f w)) S :=
  (((hf.clen hn).pow _).inv (fun w hw => pow_ne_zero _ (clen_pos.mpr (hn w hw)).ne')).smul hf

@[jet_rule] lemma jetNorm_colForce (hf : JetBound D f w A) (hn : f w ≠ 0) (hA : A ≤ ‖f w‖) :
    JetBound D (fun w => colForce (f w)) w (‖f w‖ ^ 2)⁻¹ :=
  let h := hf.mono hA
  let hi := ((h.clen hn le_rfl).pow 3).inv (pow_ne_zero _ (clen_pos.mpr hn).ne') (by simp)
  (hi.smul h).mono (cube_cancel _).le

lemma HasRegularDerivAlongAt.colForce (hf : HasRegularDerivAlongAt w v f df) (hn : f w ≠ 0) :
    HasRegularDerivAlongAt w v (fun w => colForce (f w)) (-(colHessian (f w) *ᵥ df)) := by
  have hl := (clen_pos.mpr hn).ne'
  refine ((((hf.clen hn).pow 3).inv (pow_ne_zero _ hl)).smul hf).of_eq ?_
  rw [colHessian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  match_scalars <;> simp only [show 3 - 1 = 2 from rfl, one_div, neg_neg]
  field_simp

end

lemma trace_colHessian (x : AsymptoticVector3) : (colHessian x).trace = 0 := by
  rw [colHessian, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_vecMulVec, Matrix.trace_one, ← sq_clen]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  by_cases hx : clen x = 0
  · simp [hx]
  field_simp
  ring

lemma symm_colHessian (x : AsymptoticVector3) : (colHessian x)ᵀ = colHessian x := by
  simp [colHessian, Matrix.transpose_vecMulVec]

end AsymptoticField

/-! ## Soft potential -/

namespace AsymptoticField.MovingDomain.Plummer

open AsymptoticField Set
open scoped FastCol Matrix

variable [Scale]

/-- Soft inverse length. -/
def rad (d : 𝓡) (x : AsymptoticVector3) : 𝓡 :=
  (csqrt (x ⬝ᵥ x + d ^ 2))⁻¹

theorem quad_norm (d : 𝓡) (x : AsymptoticVector3) :
    ‖x ⬝ᵥ x + d ^ 2‖ = max ‖x‖ ‖d‖ ^ 2 := by
  rw [norm_add_of_nonneg (asymptoticVector_dot_self_nonneg _)
    (sq_nonneg _), norm_dotProduct_self, norm_pow]
  rcases le_total ‖x‖ ‖d‖ with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]

theorem norm_rad (d : 𝓡) (x : AsymptoticVector3) : ‖rad d x‖ = (max ‖x‖ ‖d‖)⁻¹ := by
  rw [rad, norm_inv, norm_csqrt
    (add_nonneg (asymptoticVector_dot_self_nonneg _) (sq_nonneg _)), quad_norm,
    Real.sqrt_sq (by positivity)]

variable {d : 𝓡} {x : AsymptoticVector3}

theorem quad_pos (h : x ≠ 0 ∨ d ≠ 0) : 0 < x ⬝ᵥ x + d ^ 2 := by
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (asymptoticVector_dot_self_pos h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (asymptoticVector_dot_self_nonneg _) (sq_pos_of_ne_zero h)

theorem regularOn_pair : RegularOn (Function.uncurry rad) {q | q.2 ≠ 0 ∨ q.1 ≠ 0} :=
  (((RegularOn.id.snd.dot RegularOn.id.snd).add (RegularOn.id.fst.pow 2)).csqrt
    (fun _ h => quad_pos h)).inv
    (fun _ h => (csqrt_pos.mpr (quad_pos h)).ne')

theorem regularOn_rad (d : 𝓡) : RegularOn (rad d) {x | x ≠ 0 ∨ d ≠ 0} :=
  regularOn_pair.comp (f := fun x => (d, x)) ((RegularOn.const d).prod RegularOn.id) (fun _ h => h)

theorem regular_rad (hd : 0 < d) : Regular (rad d) :=
  (regularOn_rad d).mono (fun _ _ => Or.inr hd.ne')

theorem regularAt_rad (h : x ≠ 0 ∨ d ≠ 0) : RegularAt (rad d) x := by
  refine (regularOn_rad d).regAt ?_
  exact (isOpen_ne_fun continuous_id continuous_const |>.union isOpen_const).mem_nhds h

end AsymptoticField.MovingDomain.Plummer

end

end OAI.Analysis
