module

public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.MatrixNorm
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.JetTactic
public import OAI.Analysis.AsymptoticField.Step
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import OAI.LinearAlgebra.CrossProduct.Adjugate

/-!
# Dot, cross, cutoff

* Dot square detects the sup norm on `AsymptoticVector d`: no cancellation in a sum of
  squares. Dot and cross are regular bilinear operations; no dimension
  factors in the norm and jet estimates, by ultrametricity.
* `rCut`, `exists_ballCut`: a sharp jet-scale cutoff on a metric ball of
  `AsymptoticVector d`, identically one on the open ball, supported in the closed ball.
  We *cannot* simply use indicators of clopens: we want regularity, not just
  metric smoothness. Instead use smooth step on the ordered field, applied
  to a function of the dot square.
* `exists_ballClip`: regularly clip to a closed ball, fixing its open ball.

See `Vector` for grad/div/curl/Laplacian; `Length` for Euclidean length.
-/

open OAI.Analysis.NormEstimates OAI.LinearAlgebra.CrossProduct

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open scoped FastNormed FastCol Matrix

variable [Scale] {d : ℕ}

/-! ## Dot positivity -/

lemma component_le_dot_sq {ι : Type*} [Fintype ι] (x : ι → 𝓡) (i : ι) :
    x i * x i ≤ x ⬝ᵥ x :=
  Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma norm_dot_self {ι : Type*} [Fintype ι] (v : ι → 𝓡) : ‖v ⬝ᵥ v‖ = ‖v‖ * ‖v‖ := by
  refine (norm_dotProduct_ultra ..).antisymm ?_
  rw [← sq, ← Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _), sq, ← norm_mul]
  exact norm_mono (mul_self_nonneg _) (component_le_dot_sq v i)

lemma norm_dotProduct_le (x y : AsymptoticVector d) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_dotProduct_ultra ..

lemma norm_dotProduct_self (x : AsymptoticVector d) : ‖x ⬝ᵥ x‖ = ‖x‖ ^ 2 :=
  (norm_dot_self x).trans (sq _).symm

lemma asymptoticVector_dot_self_nonneg (x : AsymptoticVector d) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma asymptoticVector_dot_self_pos {x : AsymptoticVector d} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine (asymptoticVector_dot_self_nonneg x).lt_of_ne' ?_
  rwa [← norm_ne_zero_iff, norm_dotProduct_self, pow_ne_zero_iff (by decide), norm_ne_zero_iff]

/-! ## Calculus rules -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {x v : X} {S P : Set X} {A B : ℝ}

section
variable {f g : X → AsymptoticVector d} {df dg : AsymptoticVector d}

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
@[fun_prop] lemma NearlyInternalOn.dot (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => f x ⬝ᵥ g x) S := by unfold dotProduct; fun_prop

@[fun_prop] lemma RegularOn.dot (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun x => f x ⬝ᵥ g x) S := by unfold dotProduct; fun_prop

@[fun_prop] lemma RegularAt.dot (hf : RegularAt f x) (hg : RegularAt g x) :
    RegularAt (fun x => f x ⬝ᵥ g x) x := by unfold dotProduct; fun_prop

@[jet_rule] lemma JetBound.dot (hf : JetBound P f x A) (hg : JetBound P g x B) :
    JetBound P (fun x => f x ⬝ᵥ g x) x (A * B) :=
  JetBound.sum (F := fun i y => f y i * g y i) (mul_nonneg hf.nonneg hg.nonneg)
    (fun i _ => (hf.apply i).mul (hg.apply i))

def dotBiLinear : AsymptoticVector d →L[𝓡] AsymptoticVector d →L[𝓡] 𝓡 :=
  (dotProductBilin 𝓡 𝓡).mkContinuous₂ 1 fun x y => by
    rw [one_mul]
    exact norm_dotProduct_le x y

lemma dotBiLinear_apply (x y : AsymptoticVector d) : dotBiLinear x y = x ⬝ᵥ y := rfl

lemma CDR.dirDerivWithin_dot (hf : CDR f S x) (hg : CDR g S x) (v : X) :
    dirDerivWithin S v (fun y => f y ⬝ᵥ g y) x =
      dirDerivWithin S v f x ⬝ᵥ g x + f x ⬝ᵥ dirDerivWithin S v g x := by
  change dirDerivWithin S v (fun y => dotBiLinear (f y) (g y)) x = _
  rw [dirDerivWithin, dotBiLinear.fderivWithin_of_bilinear hf.diff hg.diff (hf.unique _ hf.mem)]
  exact add_comm _ _

@[jet_rule] lemma HasRegularDerivAlongAt.dot (hf : HasRegularDerivAlongAt x v f df)
    (hg : HasRegularDerivAlongAt x v g dg) :
    HasRegularDerivAlongAt x v (fun y => f y ⬝ᵥ g y) (df ⬝ᵥ g x + f x ⬝ᵥ dg) :=
  ⟨hf.reg.dot hg.reg, by rw [hf.reg.cdr.dirDerivWithin_dot hg.reg.cdr, hf.eqn, hg.eqn]⟩

end

section
variable {f g : X → AsymptoticVector3} {df dg : AsymptoticVector3}

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
@[fun_prop] lemma NearlyInternalOn.cross (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => f x ⨯₃ g x) S := by
  refine .pi fun i => ?_
  simp only [CrossMatrix.cross_product_apply]
  fun_prop

@[fun_prop] lemma RegularOn.cross (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun x => f x ⨯₃ g x) S := by
  refine .pi fun i => ?_
  simp only [CrossMatrix.cross_product_apply]
  fun_prop

@[fun_prop] lemma RegularAt.cross (hf : RegularAt f x) (hg : RegularAt g x) :
    RegularAt (fun x => f x ⨯₃ g x) x := by
  refine .pi fun i => ?_
  simp only [CrossMatrix.cross_product_apply]
  fun_prop

@[jet_rule] lemma JetBound.cross (hf : JetBound P f x A) (hg : JetBound P g x B) :
    JetBound P (fun x => f x ⨯₃ g x) x (A * B) := by
  refine .pi (mul_nonneg hf.nonneg hg.nonneg) fun i => ?_
  simp only [CrossMatrix.cross_product_apply]
  jets
  exact max_le le_rfl le_rfl

lemma norm_crossProduct_le (x y : AsymptoticVector3) : ‖x ⨯₃ y‖ ≤ ‖x‖ * ‖y‖ :=
  ((JetBound.const (P := ∅) (x := (0 : 𝓡)) x).cross (.const y)).norm

def crossBiLinear : AsymptoticVector3 →L[𝓡] AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  crossProduct.mkContinuous₂ 1 fun x y => by
    rw [one_mul]
    exact norm_crossProduct_le x y

lemma crossBiLinear_apply (x y : AsymptoticVector3) : crossBiLinear x y = x ⨯₃ y := rfl

lemma CDR.dirDerivWithin_cross (hf : CDR f S x) (hg : CDR g S x) (v : X) :
    dirDerivWithin S v (fun y => f y ⨯₃ g y) x =
      dirDerivWithin S v f x ⨯₃ g x + f x ⨯₃ dirDerivWithin S v g x := by
  change dirDerivWithin S v (fun y => crossBiLinear (f y) (g y)) x = _
  rw [dirDerivWithin, crossBiLinear.fderivWithin_of_bilinear hf.diff hg.diff (hf.unique _ hf.mem)]
  exact add_comm _ _

@[jet_rule] lemma HasRegularDerivAlongAt.cross (hf : HasRegularDerivAlongAt x v f df)
    (hg : HasRegularDerivAlongAt x v g dg) :
    HasRegularDerivAlongAt x v (fun y => f y ⨯₃ g y) (df ⨯₃ g x + f x ⨯₃ dg) :=
  ⟨hf.reg.cross hg.reg, by rw [hf.reg.cdr.dirDerivWithin_cross hg.reg.cdr, hf.eqn, hg.eqn]⟩

end

end

lemma norm_cross_sub_cross_le (x y u v : AsymptoticVector3) :
    ‖x ⨯₃ y - u ⨯₃ v‖ ≤ max (‖x - u‖ * ‖y‖) (‖u‖ * ‖y - v‖) := by
  rw [← sub_add_sub_cancel _ (u ⨯₃ y), ← map_sub, ← LinearMap.sub_apply, ← map_sub]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le_max (norm_crossProduct_le ..) (norm_crossProduct_le ..))

/-! ## Radial cutoff on the unit scale -/

section

/-- Radial cutoff. `rCut 2 1` is one on the open unit ball (sharp norm)
and zero outside the closed. -/
def rCut (A B : 𝓡) (x : AsymptoticVector d) : 𝓡 :=
  cstep (A - B * (x ⬝ᵥ x))

theorem regular_rCut (A B : 𝓡) : Regular (rCut (d := d) A B) := by
  unfold rCut
  fun_prop

variable {A B : 𝓡} {x : AsymptoticVector d}

theorem rCut_one (hx : B * (x ⬝ᵥ x) ≤ A - 1) : rCut A B x = 1 :=
  cstep_one_of_one_le (le_sub_comm.mp hx)

theorem rCut_zero (hx : A ≤ B * (x ⬝ᵥ x)) : rCut A B x = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr hx)

theorem rCut_one_of_lt (hn : ‖B‖ = 1) (hx : ‖x‖ < 1) : rCut 2 B x = 1 := by
  apply rCut_one
  rw [← one_add_one_eq_two, add_sub_cancel_right]
  refine (col_lt zero_le_one ?_).le
  rw [norm_mul, hn, one_mul, norm_dotProduct_self, norm_one]
  exact pow_lt_one₀ (norm_nonneg _) hx (by decide)

theorem rCut_zero_norm (hA : ‖A‖ ≤ 1) (hB : 0 < B) (hn : ‖B‖ = 1) (hx : 1 < ‖x‖) :
    rCut A B x = 0 := by
  apply rCut_zero
  refine (col_lt (mul_nonneg hB.le (asymptoticVector_dot_self_nonneg x)) (hA.trans_lt ?_)).le
  rw [norm_mul, hn, one_mul, norm_dotProduct_self]
  exact one_lt_pow₀ hx (by decide)

theorem cjet_rCut (hA : ‖A‖ ≤ 1) (hB : 0 < B) (hn : ‖B‖ = 1) (x : AsymptoticVector d) :
    JetBound {v | ‖v‖ ≤ 1} (rCut A B) x 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · apply (cjet_cstep _).comp_ball
    have h : JetBound {v | ‖v‖ ≤ 1} (fun y => y) x 1 := JetBound.id hx fun _ => id
    exact ((JetBound.const _).sub ((JetBound.const _).mul (h.dot h))).mono
      (max_le hA (by rw [hn, one_mul, one_mul]))
  · apply ((JetBound.const (0 : 𝓡)).mono (by simp)).congr
    exact (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono
      fun _ hy => rCut_zero_norm hA hB hn hy

end

/-! ## Testing at arbitrary scales -/

open Set Metric

section

/-- A cutoff at radius `r > 0`, for testing on balls. -/
structure BallTest (x : AsymptoticVector d) (r : ℝ) (φ : AsymptoticVector d → 𝓡) : Prop where
  reg : Regular φ
  jetNorm : ∀ y, JetBound {v | ‖v‖ ≤ r} φ y 1
  zero : ∀ y, r < ‖y - x‖ → φ y = 0

/-- A test function that masks off a closed ball. -/
structure BallMask (x : AsymptoticVector d) (r : ℝ)
    (φ : AsymptoticVector d → 𝓡) : Prop extends BallTest x r φ where
  nonneg (y) : 0 ≤ φ y
  near {y} (h : ‖y - x‖ < r) : φ y = 1

variable {x : AsymptoticVector d} {r : ℝ} {φ : AsymptoticVector d → 𝓡}

theorem BallTest.small (hp : BallTest x r φ) {y} (hy : φ y ≠ 0) : ‖y - x‖ ≤ r :=
  le_of_not_gt fun h => hy (hp.zero y h)

theorem BallTest.cost (hp : BallTest x r φ) (y) : ‖φ y‖ ≤ 1 :=
  (hp.jetNorm y).norm

theorem BallTest.size (hp : BallTest 0 r φ) {y} (hy : φ y ≠ 0) : ‖y‖ ≤ r := by
  simpa using hp.small hy

theorem BallTest.vanishes (hp : BallTest 0 r φ) {y} (hy : r < ‖y‖) : φ y = 0 :=
  hp.zero y (by simpa)

theorem BallMask.one (hp : BallMask 0 r φ) {y} (hy : ‖y‖ < r) : φ y = 1 :=
  hp.near (by simpa)

theorem BallTest.mul (hp : BallTest x r φ) {ψ y s} (hq : BallTest y s ψ) (hle : r ≤ s) :
    BallTest x r (fun z => φ z * ψ z) where
  reg := hp.reg.mul hq.reg
  jetNorm z := ((hp.jetNorm z).mul ((hq.jetNorm z).mono_set
    (fun _ hv => le_trans hv hle))).mono (one_mul _).le
  zero z hz := mul_eq_zero_of_left (hp.zero z hz) _

end

theorem exists_ballMask (x : AsymptoticVector d) {r} (hr : 0 < r) : ∃ φ, BallMask x r φ := by
  obtain ⟨a, ha⟩ := exists_norm_col_eq (inv_pos.mpr hr)
  let L := a • ContinuousLinearMap.id 𝓡 (AsymptoticVector d)
  have hL (v) : ‖L v‖ = ‖v‖ / r :=
    (norm_smul a v).trans (by rw [ha, inv_mul_eq_div])
  have h (y) : ‖-L x + L y‖ = ‖y - x‖ / r := by
    rw [add_comm, ← sub_eq_add_neg, ← L.map_sub, hL]
  refine ⟨fun y => rCut 2 1 (-L x + L y), {
    reg := (regular_rCut _ _).after (by fun_prop)
    jetNorm := fun y => ?_
    zero := fun y hy => ?_
    nonneg := fun _ => cstep_nonneg _
    near := fun {y} hy => ?_ }⟩
  · refine (cjet_rCut (norm_ofNat_col 2).le one_pos norm_one _).comp_affine _ _ fun v hv => ?_
    show ‖L v‖ ≤ 1
    rwa [hL, div_le_one hr]
  · apply rCut_zero_norm (norm_ofNat_col 2).le one_pos norm_one
    rwa [h, one_lt_div hr]
  · apply rCut_one_of_lt norm_one
    rwa [h, div_lt_one hr]

/-- Regular scale-r cutoff. -/
theorem exists_ballCut (x : AsymptoticVector d) {r : ℝ} (hr : 0 < r) :
    ∃ χ : AsymptoticVector d → 𝓡, Regular χ ∧ (∀ y, JetBound {v | ‖v‖ ≤ r} χ y 1) ∧
      Function.support χ ⊆ closedBall x r ∧ ∀ y ∈ ball x r, χ y = 1 := by
  obtain ⟨φ, hp⟩ := exists_ballMask x hr
  exact ⟨φ, hp.reg, hp.jetNorm, fun _ h => mem_closedBall_iff_norm.mpr (hp.small h),
    fun _ h => hp.near (mem_ball_iff_norm.mp h)⟩

/-! ## Clipping -/

/-- Clip to a closed ball about zero, fixing the open ball. -/
theorem exists_ballClip_zero {r : ℝ} (hr : 0 < r) :
    ∃ g : AsymptoticVector d → AsymptoticVector d, Regular g ∧ (∀ x, JetBound {v | ‖v‖ ≤ r} g x r) ∧
      ∀ x, ‖x‖ < r → g x = x := by
  obtain ⟨φ, hp⟩ := exists_ballMask (0 : AsymptoticVector d) hr
  refine ⟨fun x => φ x • x, hp.reg.smul .id, fun x => ?_,
    fun x hx => by simp only [hp.one hx, one_smul]⟩
  rcases le_or_gt ‖x‖ r with h | h
  · exact ((hp.jetNorm x).smul (.id h fun _ hv => hv)).mono (one_mul _).le
  · refine ((JetBound.const 0).mono (norm_zero.trans_le hr.le)).congr
      ((continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono fun y hy => ?_)
    simp only [hp.vanishes hy, zero_smul]

/-- Clip to a closed ball, fixing the open ball. -/
theorem exists_ballClip (x : AsymptoticVector d) {r} (hr : 0 < r) :
    ∃ z, Regular z ∧ (∀ y, z y ∈ closedBall x r) ∧ ∀ y ∈ ball x r, z y = y := by
  obtain ⟨g, hg, hj, he⟩ := exists_ballClip_zero (d := d) hr
  refine ⟨fun y => g (y - x) + x, by fun_prop, fun y => ?_, fun y hy => ?_⟩
  · rw [mem_closedBall_iff_norm, add_sub_cancel_right]
    exact (hj _).norm
  · simp only [he _ (mem_ball_iff_norm.mp hy), sub_add_cancel]

end AsymptoticField

end

end OAI.Analysis
