module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quadratic.CompactlySupportedParametrixKernel
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Module
import OAI.Analysis.VectorCalculus.Solenoidal
import OAI.Analysis.VectorCalculus.Identities

/-! # Laplacian and curl identities on a straight column

Given compactly supported impulse I, build a potential for a
straight-column frame (horizontal inverse rows depending on slice).
Record how the two operators evaluate exactly in the model:

* `Column.lap_phi` recovers the impulse, small mollification
  minus broad mollification;
* `Column.rot_phi` gives the kernel representation in terms of
  the vertical component of curl I.

Also, stability estimates for these operators in perturbed frames.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Quadratic

open _root_.MeasureTheory Set Filter Topology
open scoped ContDiff FastVector

def conv (f g : R2 → ℝ) (x : R2) := ∫ y, f y * g (x - y)

section Convolution
variable {f g h : R2 → ℝ}

theorem conv_comm (f g) : conv f g = conv g f := by
  funext x
  unfold conv
  rw [← integral_sub_left_eq_self _ _ x]
  simp_rw [sub_sub_cancel, mul_comm]

theorem conv_smooth (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hg : Continuous g) : ContDiff ℝ ∞ (conv f g) :=
  hcf.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf hg.locallyIntegrable

theorem conv_pd (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (i) : partialDeriv i (conv f g) = conv (partialDeriv i f) g :=
  partialDeriv_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (hf.of_le (by simp)) hcf hg.locallyIntegrable i

theorem conv_int (hf : Continuous f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (x) : Integrable (fun y => f y * g (x - y)) :=
  (hf.mul (hg.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hcf.mul_right

theorem conv_sub (hf : Continuous f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (hh : Continuous h) (x) :
    conv f (g - h) x = conv f g x - conv f h x := by
  unfold conv
  simp_rw [Pi.sub_apply, mul_sub]
  exact integral_sub (conv_int hf hcf hg x) (conv_int hf hcf hh x)

theorem conv_trace (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (hg : Continuous g) (p : Pair) (x) :
    p.traceOp (conv f g) x = conv (p.traceOp f) g x := by
  have hs (i) : ContDiff ℝ ∞ (partialDeriv i f) := contDiff_partialDeriv hf i (by simp)
  unfold Pair.traceOp
  simp_rw [conv_pd hf hcf hg, conv_pd (hs _) (hasCompactSupport_partialDeriv hcf _) hg, conv]
  simp_rw [← integral_const_mul]
  have hi (c : ℝ) (i j) := (conv_int
    (contDiff_partialDeriv (hs j) i (m := ∞) (by simp)).continuous
    (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hcf j) i) hg x).const_mul c
  rw [← integral_add' (hi ..) (hi ..),
      ← integral_add' ((hi ..).add (hi ..)) (hi ..),
      ← integral_add' (((hi ..).add (hi ..)).add (hi ..)) (hi ..)]
  congr 1
  ext
  simp only [Pi.add_apply]
  ring

end Convolution

namespace Pair

variable (p : Pair)

def mix (a b : ℝ) := a • p.1 + b • p.2

/-- Leading-order column pullback of velocity. -/
def project (x : R3) : R3 := !₂[dot p.1 x, dot p.2 x, 0]

/-- Scaled physical derivative on the column. -/
def diff {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin 3) (f : R2 → E) (x : R2) :=
  p.1 j • partialDeriv 0 f x + p.2 j • partialDeriv 1 f x

def rot (f : R2 → R3) (x) := ∑ j, cross (unitVec j) (p.diff j f x)
def lap (f : R2 → R3) (x) := ∑ j, p.diff j (p.diff j f) x

private theorem rot_eq (f : R2 → R3) (x) :
    p.rot f x = cross p.1 (partialDeriv 0 f x) + cross p.2 (partialDeriv 1 f x) := by
  rw [← curlSym, ← curlSym p.2, diffSym_apply, diffSym_apply]
  simp only [rot, diff, cross_add_right, cross_smul_right, Finset.sum_add_distrib, curlCoeff_apply]

section
variable {u v : R2 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)

private theorem pd_mul_vec (hu : ContDiff ℝ ∞ u) (i) (a : R3) (x) :
    partialDeriv i (fun y => u y • a) x = partialDeriv i u x • a := by
  simp [partialDeriv_smul i (hu.differentiable (by simp) x) (differentiableAt_const a)]

include hu hv
private theorem pd_mix (i x) :
    partialDeriv i (fun y => p.mix (u y) (v y)) x = p.mix
      (partialDeriv i u x) (partialDeriv i v x) := by
  unfold mix
  rw [partialDeriv_add, pd_mul_vec hu, pd_mul_vec hv]
  · exact (hu.smul contDiff_const).differentiable (by simp) x
  · exact (hv.smul contDiff_const).differentiable (by simp) x

private theorem rot_mix (x) :
    p.rot (fun y => p.mix (u y) (v y)) x =
      (partialDeriv 0 v x - partialDeriv 1 u x) • cross p.1 p.2 := by
  rw [rot_eq, p.pd_mix hu hv, p.pd_mix hu hv]
  simp only [mix, cross_add_right, cross_smul_right, cross_self_eq_zero, smul_zero]
  rw [cross_skew p.2]
  module

private theorem diff_mix (j) :
    p.diff j (fun y => p.mix (u y) (v y)) =
      fun y => p.mix (p.diff j u y) (p.diff j v y) := by
  funext x
  unfold diff
  rw [p.pd_mix hu hv, p.pd_mix hu hv]
  simp only [mix, smul_eq_mul]
  module

omit hv in
private theorem smooth_diff (j) : ContDiff ℝ ∞ (p.diff j u) :=
  ((contDiff_const (c := p.1 j)).fun_smul (contDiff_partialDeriv hu 0 (m := ∞) (by simp))).add
    ((contDiff_const (c := p.2 j)).fun_smul (contDiff_partialDeriv hu 1 (m := ∞) (by simp)))

omit hv in
private theorem scalar_lap (x) :
    ∑ j, p.diff j (p.diff j u) x = p.traceOp u x := by
  have hd (i j) : partialDeriv i (p.diff j u) x =
      p.1 j • partialDeriv i (partialDeriv 0 u) x + p.2 j • partialDeriv i (partialDeriv 1 u) x := by
    have hs (a : ℝ) (k) : DifferentiableAt ℝ (fun y => a • partialDeriv k u y) x :=
      (contDiff_const.fun_smul (contDiff_partialDeriv hu k (m := ∞)
        (by simp))).differentiable (by simp) x
    unfold diff
    rw [partialDeriv_add _ (hs ..) (hs ..), partialDeriv_const_smul, partialDeriv_const_smul]
  unfold diff at hd ⊢
  simp_rw [hd, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul]
  rw [← dot, ← dot, ← dot, ← dot, dot_comm p.2]
  unfold traceOp a b c
  ring

private theorem lap_mix (x) :
    p.lap (fun y => p.mix (u y) (v y)) x =
      p.mix (p.traceOp u x) (p.traceOp v x) := by
  simp_rw [lap, p.diff_mix hu hv, p.diff_mix (p.smooth_diff hu _) (p.smooth_diff hv _),
    mix, Finset.sum_add_distrib, ← Finset.sum_smul, scalar_lap p hu, scalar_lap p hv]

end

private theorem rot_sky {w : R2 → ℝ} (hw : ContDiff ℝ ∞ w) (x) :
    p.project (p.rot (fun y => w y • cross p.1 p.2) x) =
      !₂[p.D * partialDeriv 1 w x, -p.D * partialDeriv 0 w x, 0] := by
  rw [rot_eq, pd_mul_vec hw, pd_mul_vec hw]
  have aux (a b c : R3) : dot a (cross b c) = dot c (cross a b) :=
    (dot_cross a b c).trans (dot_cross _ _ _)
  unfold project
  simp_rw [cross_smul_right, dot_add_right, dot_smul_right]
  rw [aux p.1 p.1, aux p.1 p.2, aux p.2 p.1, aux p.2 p.2]
  rw [cross_skew p.2 p.1, p.D_eq]
  simp [dot_self, mul_comm]

/-- Vector Newton potential model on a slice with horizontal impulse (u, v). -/
def potential (r R : ℝ) (u v : R2 → ℝ) (x) :=
  p.mix (conv (p.green r R) u x) (conv (p.green r R) v x)

variable {u v : R2 → ℝ} {r R : ℝ}
  (h : 0 < p.D) (hr : 0 < r) (hR : r ≤ R)

include h hr hR

theorem lap_potential (hu : Continuous u) (hv : Continuous v) (x) :
    -(p.lap (p.potential r R u v) x) =
      p.mix (conv (p.bump r - p.bump R) u x) (conv (p.bump r - p.bump R) v x) := by
  have hs := p.smooth_green r R h
  have hc := p.compact_green r R hr hR h
  have hm : p.traceOp (p.green r R) = -(p.bump r - p.bump R) := by
    ext y; exact neg_eq_iff_eq_neg.mp (p.trace_green _ _ _)
  unfold potential
  rw [p.lap_mix (conv_smooth hs hc hu) (conv_smooth hs hc hv),
      conv_trace hs hc hu, conv_trace hs hc hv, hm]
  simp only [mix, conv, Pi.neg_apply, neg_mul, integral_neg, neg_smul]
  abel

theorem rot2_potential {w : R2 → ℝ} (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v)
      (hw : w = partialDeriv 0 v - partialDeriv 1 u) (x) :
    p.project (p.rot (p.rot (p.potential r R u v)) x) =
      !₂[p.D * conv (partialDeriv 1 (p.green r R)) w x, -p.D *
        conv (partialDeriv 0 (p.green r R)) w x, 0] := by
  have hs := p.smooth_green r R h
  have hc := p.compact_green r R hr hR h
  have du := (contDiff_partialDeriv hu 1 (m := ∞) (by simp)).continuous
  have dv := (contDiff_partialDeriv hv 0 (m := ∞) (by simp)).continuous
  have cw : Continuous w := hw ▸ dv.sub du
  have hsky :
      p.rot (p.potential r R u v) =
      fun y => conv (p.green r R) w y • cross p.1 p.2 := by
    unfold potential
    funext y
    rw [p.rot_mix (conv_smooth hs hc hu.continuous) (conv_smooth hs hc hv.continuous),
        hw, conv_sub hs.continuous hc dv du, conv_comm _ u, conv_comm _ v,
        conv_pd hu hcu hs.continuous, conv_pd hv hcv hs.continuous,
        conv_comm (partialDeriv 0 v), conv_comm (partialDeriv 1 u)]
  rw [hsky, p.rot_sky (conv_smooth hs hc cw)]
  simp_rw [conv_pd hs hc cw]

end Pair

/-! ## Horizontal slices -/

-- Analogous to the coordinates used in I.Layer but independent here.
def hor : R3 →L[ℝ] R2 := LinearMap.toContinuousLinearMap {
  toFun := fun x => !₂[x 0, x 1]
  map_add' := by intro x y; ext i; fin_cases i <;> simp
  map_smul' := by intro c x; ext i; fin_cases i <;> simp
}

def up : R2 →L[ℝ] R3 := LinearMap.toContinuousLinearMap {
  toFun := fun x => !₂[x 0, x 1, 0]
  map_add' := by intro x y; ext i; fin_cases i <;> simp
  map_smul' := by intro c x; ext i; fin_cases i <;> simp
}

def pt (z : ℝ) (x : R2) : R3 := up x + z • unitVec 2

theorem pt_eq (z x) : pt z x = !₂[x 0, x 1, z] := by
  ext i
  fin_cases i <;> simp [pt, up]

@[simp] theorem hor_pt (z x) : hor (pt z x) = x := by
  ext i; fin_cases i <;> simp [hor, pt_eq]

@[simp] theorem pt_z (z x) : pt z x 2 = z := by simp [pt_eq]

@[simp] theorem pt_hor (x : R3) : pt (x 2) (hor x) = x := by
  ext i; fin_cases i <;> simp [pt_eq, hor]

@[simp] theorem norm_up (x : R2) : ‖up x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← dot_self, ← dot_self]
  simp [dot, Fin.sum_univ_three, Fin.sum_univ_two, up]

theorem norm_hor (x) : ‖hor x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← dot_self, ← dot_self]
  simpa [dot, Fin.sum_univ_three, Fin.sum_univ_two, hor] using mul_self_nonneg (x 2)

theorem smooth_pt (z) : ContDiff ℝ ∞ (pt z) := up.contDiff.add contDiff_const

def slice {E} (z : ℝ) (f : R3 → E) : R2 → E := f ∘ pt z

def compo (z : ℝ) (j : Fin 3) (f : R3 → R3) (x : R2) : ℝ := f (pt z x) j

theorem smooth_compo {f : R3 → R3} (hf : ContDiff ℝ ∞ f) (z j) :
    ContDiff ℝ ∞ (compo z j f) :=
  ((EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff.comp (hf.comp (smooth_pt z)))

theorem compact_compo {f : R3 → R3} (hf : HasCompactSupport f) (z j) :
    HasCompactSupport (compo z j f) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.image hor.continuous)
  intro x hx
  refine ⟨pt z x, subset_tsupport _ ?_, hor_pt z x⟩
  intro h
  exact hx (by simp [compo, h])

theorem pd_slice {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : Differentiable ℝ f) (i : Fin 2) (z x) :
    partialDeriv i (slice z f) x = partialDeriv i.castSucc f (pt z x) := by
  have h : up (unitVec i) = unitVec i.castSucc := by
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [partialDeriv, partialDeriv, ← h]
  have dpt : HasFDerivAt (pt z) up x := up.hasFDerivAt.add_const _
  rw [slice, ((hf _).hasFDerivAt.comp x dpt).fderiv]
  rfl

theorem curl_compo {f : R3 → R3} (hf : Differentiable ℝ f) (z) :
    compo z 2 (curl f) = partialDeriv 0 (compo z 1 f) - partialDeriv 1 (compo z 0 f) := by
  funext x
  have hs : DifferentiableAt ℝ (slice z f) x :=
    (hf _).comp x ((smooth_pt z).differentiable (by simp) _)
  change _ = partialDeriv 0 (fun y => slice z f y 1) x - partialDeriv 1 (fun y => slice z f y 0) x
  rw [partialDeriv_val 0 hs, partialDeriv_val 1 hs, pd_slice hf, pd_slice hf]
  rfl

/-! ## Column operators on cell coordinates -/

namespace Column

abbrev Directions := Fin 3 → R3 → R3

def D (X : Directions) (j : Fin 3) (f : R3 → R3) (x : R3) :=
  fderiv ℝ f x (X j x)

def rot (X : Directions) (f : R3 → R3) (x : R3) :=
  ∑ j, cross (unitVec j) (D X j f x)

def lap (X : Directions) (f : R3 → R3) (x : R3) :=
  ∑ j, D X j (D X j f) x

theorem smooth_D {X : Directions} (hX : ∀ j, ContDiff ℝ ∞ (X j))
    {f} (hf : ContDiff ℝ ∞ f) (j) : ContDiff ℝ ∞ (D X j f) :=
  (hf.fderiv_right (by simp)).clm_apply (hX j)

theorem smooth_rot {X : Directions} (hX : ∀ j, ContDiff ℝ ∞ (X j))
    {f} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rot X f) :=
  ContDiff.sum fun j _ =>
    ((crossCLM ℝ (unitVec j)).contDiff).comp (smooth_D hX hf j)

def flat (p : ℝ → Pair) : Directions :=
  fun j x => (p (x 2)).project (unitVec j)

theorem smooth_flat {p} (hp : ContDiff ℝ ∞ p) (j) : ContDiff ℝ ∞ (flat p j) := by
  have v := hp.comp (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact contDiff_dot v.fst contDiff_const
  · exact contDiff_dot v.snd contDiff_const
  · exact contDiff_const

variable {p : ℝ → Pair}

theorem slice_D {f} (hf : ContDiff ℝ ∞ f) (j z) :
    slice z (D (flat p) j f) = (p z).diff j (slice z f) := by
  funext x
  change fderiv ℝ f (pt z x) (flat p j (pt z x)) = _
  rw [Pair.diff, fderiv_eq_sum_partialDeriv, pd_slice (hf.differentiable (by simp)),
      pd_slice (hf.differentiable (by simp))]
  simp [Fin.sum_univ_three, flat, Pair.project]

theorem slice_rot {f} (hf : ContDiff ℝ ∞ f) (z) :
    slice z (rot (flat p) f) = (p z).rot (slice z f) := by
  funext x
  simp only [Pair.rot, ← slice_D hf]
  rfl

theorem slice_lap (hp : ContDiff ℝ ∞ p) {f} (hf : ContDiff ℝ ∞ f) (z) :
    slice z (lap (flat p) f) = (p z).lap (slice z f) := by
  funext x
  simp_rw [Pair.lap, ← slice_D hf, ← slice_D (smooth_D (smooth_flat hp) hf _)]
  rfl

/-- Vector parametrix in cell coordinates. -/
def phi (p : ℝ → Pair) (r R : ℝ) (I : R3 → R3) (x : R3) : R3 :=
  (p (x 2)).potential r R (compo (x 2) 0 I) (compo (x 2) 1 I) (hor x)

theorem slice_phi (r R I z) :
    slice z (phi p r R I) =
      (p z).potential r R (compo z 0 I) (compo z 1 I) := by
  funext x
  simp [slice, phi]

variable {r R : ℝ} {I : R3 → R3} (hp : ContDiff ℝ ∞ p)
  (h : ∀ z, 0 < (p z).D) (hr : 0 < r) (hR : r ≤ R) (hI : ContDiff ℝ ∞ I)
  (hs : ContDiff ℝ ∞ (phi p r R I))

include hp h hr hR hI hs

theorem lap_phi (z x) :
    let b := (p z).bump r - (p z).bump R;
    -(lap (flat p) (phi p r R I) (pt z x)) =
      (p z).mix (conv b (compo z 0 I) x) (conv b (compo z 1 I) x) := by
  change -(slice z (lap _ (phi p r R I)) x) = _
  rw [slice_lap hp hs, slice_phi]
  exact (p z).lap_potential (h z) hr hR (smooth_compo hI z 0).continuous
    (smooth_compo hI z 1).continuous x

theorem rot_phi (hc : HasCompactSupport I) (z x) :
    let w := compo z 2 (curl I)
    let k := (p z).green r R
    (p z).project (rot (flat p) (rot (flat p) (phi p r R I)) (pt z x)) =
      !₂[(p z).D * conv (partialDeriv 1 k) w x, -(p z).D * conv (partialDeriv 0 k) w x, 0] := by
  change (p z).project (slice z (rot _ _) x) = _
  rw [slice_rot (smooth_rot (smooth_flat hp) hs), slice_rot hs, slice_phi]
  exact (p z).rot2_potential (h z) hr hR (smooth_compo hI z 0)
    (compact_compo hc z 0) (smooth_compo hI z 1) (compact_compo hc z 1)
    (curl_compo (hI.differentiable (by simp)) z) x

end Column

/-! ## Pulled-back vector calculus operator estimates

For a matrix field `M` describing the physical directions in cell
coordinates (or their column model), we use the column curl
and Laplacian of vector fields. We record jet estimates with
stability under perturbations.
-/

namespace Column

/-- Directions described by a matrix field. -/
def dirs (M : R3 → Mat 3 3) : Directions := fun i x => M x (unitVec i)

def curl2 (M : R3 → Mat 3 3) (f : R3 → R3) :=
  rot (dirs M) (rot (dirs M) f)

def pulled (M : R3 → Mat 3 3) (f : R3 → R3) (x : R3) :=
  M x (curl2 M f x)

/-- Impulse in this frame. -/
def covector (M : R3 → Mat 3 3) (I : R3 → R3) (x : R3) :=
  transp (M x) (I x)

/-- Paired jets with relative error δ. -/
structure Nearby (δ : ℝ) (k : ℕ) (r : ℝ) (x : R3)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : R3 → E) (A : ℝ) : Prop where
  left : JetBoundAt k 1 r f x A
  right : JetBoundAt k 1 r g x A
  err : JetBoundAt k 1 r (f - g) x (δ * A)
  nonneg : 0 ≤ δ

namespace Nearby

variable {δ : ℝ} {k : ℕ} {r : ℝ} {x : R3} {A B : ℝ}
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : R3 → E}

lemma refl (h : JetBoundAt k 1 r f x A) (hd : 0 ≤ δ) :
    Nearby δ k r x f f A :=
  ⟨h, h, by rw [sub_self]; exact JetBoundAt.zero.weaken (mul_nonneg hd h.nonneg), hd⟩

private lemma order (h : Nearby δ (k + 1) r x f g A) : Nearby δ k r x f g A :=
  ⟨h.left.order k.le_succ, h.right.order k.le_succ, h.err.order k.le_succ, h.nonneg⟩

private lemma map (h : Nearby δ k r x f g A) (L : E →L[ℝ] F) (hl : ‖L‖ ≤ 1) :
    Nearby δ k r x (fun y => L (f y)) (fun y => L (g y)) A := by
  have go {u : R3 → E} {C} (hu : JetBoundAt k 1 r u x C) :
      JetBoundAt k 1 r (fun y => L (u y)) x C :=
    hu.map_of_le_one L hl
  exact ⟨go h.left, go h.right, by simpa only [Pi.sub_apply, map_sub] using! go h.err,
    h.nonneg⟩

private lemma sum {u v : Fin 3 → R3 → E} (h : ∀ i, Nearby δ k r x (u i) (v i) A) :
    Nearby δ k r x (fun y => ∑ i, u i y) (fun y => ∑ i, v i y) (3 * A) := by
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num]
  refine ⟨.sum_fin fun i => (h i).left, .sum_fin fun i => (h i).right, ?_, (h 0).nonneg⟩
  rw [mul_left_comm]
  simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using! JetBoundAt.sum_fin (fun i => (h i).err)

private lemma apply {u v : R3 → E →L[ℝ] F} (hu : Nearby δ k r x u v A)
    (hf : Nearby δ k r x f g B) :
    Nearby δ k r x (fun y => u y (f y)) (fun y => v y (g y)) (2 * (A * B)) := by
  have hle : A * B ≤ 2 * (A * B) :=
    le_mul_of_one_le_left (mul_nonneg hu.left.nonneg hf.left.nonneg) (by norm_num)
  refine ⟨(hu.left.clm_apply hf.left).weaken hle,
    (hu.right.clm_apply hf.right).weaken hle, ?_, hu.nonneg⟩
  refine ((((hu.err.clm_apply hf.left).add
    (hu.right.clm_apply hf.err)).weaken (by apply le_of_eq; ring)).congr ?_)
  exact Eventually.of_forall fun y => by
    simp only [Pi.sub_apply, sub_apply, map_sub, sub_add_sub_cancel]

private lemma deriv (h : Nearby δ (k + 1) r x f g A) (hr : 0 < r) :
    Nearby δ k r x (fderiv ℝ f) (fderiv ℝ g) (pdCost k 1 r * A) := by
  refine ⟨h.left.fderiv hr, h.right.fderiv hr, ?_, h.nonneg⟩
  rw [mul_left_comm]
  refine (h.err.fderiv hr).congr ?_
  have h1 := (h.left.smooth.eventually (by simp))
  have h2 := (h.right.smooth.eventually (by simp))
  filter_upwards [h1, h2] with y a b
  exact (fderiv_sub (a.differentiableAt (by simp)) (b.differentiableAt (by simp))).symm

end

variable {M N : R3 → Mat 3 3} {f g : R3 → R3}

private lemma columns (h : Nearby δ k r x M N A) (j) :
    Nearby δ k r x (dirs M j) (dirs N j) A :=
  h.map _ (norm_apply_unitVec_le ℝ R3 j)

lemma covec (h : Nearby δ k r x M N A) (hf : Nearby δ k r x f g B) :
    Nearby δ k r x (covector M f) (covector N g) (2 * (A * B)) :=
  (h.map _ norm_transpCLM_le).apply hf

abbrev price (k : ℕ) (r A B : ℝ) := 2 * ((pdCost k 1 r * B) * A)
abbrev rotPrice (k : ℕ) (r A B : ℝ) := 3 * price k r A B

private lemma colD (h : Nearby δ (k + 1) r x M N A)
    (hf : Nearby δ (k + 1) r x f g B) (hr : 0 < r) (j) :
    Nearby δ k r x (D (dirs M) j f) (D (dirs N) j g) (price k r A B) :=
  (hf.deriv hr).apply (h.order.columns j)

private lemma rotation (h : Nearby δ (k + 1) r x M N A)
    (hf : Nearby δ (k + 1) r x f g B) (hr : 0 < r) :
    Nearby δ k r x (rot (dirs M) f) (rot (dirs N) g) (rotPrice k r A B) :=
  sum fun j => (h.colD hf hr j).map _ ((curl_op (𝕜 := ℝ)).le j)

lemma laplacian (h : Nearby δ (k + 2) r x M N A)
    (hf : Nearby δ (k + 2) r x f g B) (hr : 0 < r) :
    Nearby δ k r x (lap (dirs M) f) (lap (dirs N) g)
      (3 * price k r A (price (k + 1) r A B)) :=
  sum fun j => h.order.colD (h.colD hf hr j) hr j

lemma pull (h : Nearby δ (k + 2) r x M N A)
    (hf : Nearby δ (k + 2) r x f g B) (hr : 0 < r) :
    Nearby δ k r x (pulled M f) (pulled N g)
      (2 * (A * rotPrice k r A (rotPrice (k + 1) r A B))) :=
  h.order.order.apply (h.order.rotation (h.rotation hf hr) hr)

end Nearby

lemma lap_zero {x f} (h : f =ᶠ[𝓝 x] 0) (X) : lap X f x = 0 := by
  unfold lap
  apply Finset.sum_eq_zero
  intro j _
  have hd : D X j f =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp [D, hy.fderiv_eq]
  rw [D, hd.fderiv_eq]
  simp

end Column

end VorticityPreparation.Quadratic

end

end OAI.MathematicalPhysics.NavierStokes
