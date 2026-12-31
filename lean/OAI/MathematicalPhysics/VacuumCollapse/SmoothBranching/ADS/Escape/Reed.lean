module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APITail

/-!
# Positivity on the polarization space

This is our version of ADS. We use a differentiated
reduction identity to obtain an analog, without
needing spectral projections to extend from the characteristic cone.

The main result here is `Match.polarity`. Suppose we have a `Beacon`
(escape certificate with positivity on the actual scalar roots).
If the matrix pencil `Nib` matches the principal symbol of the wave
reduction, we get `Polarity` (positivity bound for this matrix pencil in
all directions with nonzero time component, with fine error costs at
the wall). See `Escape.API.Beacon`, `Escape.API.Tail` for terminology.
The file takes some geometric and rate facts as hypotheses.

The key calculation:

* Near the cone, the algebra gives
  `K U = l V` with `l` scalar, and `1 = U V† + R K`, `K` hermitian.
  Normalize the frequency.
* `w K` (directional derivative) is the form whose positivity we study.
  For positivity on characteristics we want `w l` positive. Off them,
  take an adjusted vector `θ` such that `θ l` is positive instead.
  We can do this since `l` has constant temporal slope: take
  `θ` to be `w` at the corresponding point on the characteristic.
  This adjustment is of size `O(l)` times the cost for `w`.
* Differentiate `K U = l V` along `θ`. Then
  `(w K) U = (θ l) V - K (θ U) + O(l)`, with costs.
  Substitute this in the quadratic form via reconstruction.
  Terms with `l V†` can be charged against `K` since `l V† = U† K`.
  So `w K` in the form becomes the positive `(θ l) V V†` modulo
  errors linear in the equation defect, as desired.

Organization:

* `Reduction.deficit`: the linear algebra inequality with costs.
* `Gust`, `wind_cost`, `wind_move`: sizes of the field `w` and
  of the change when adjusting it.
* `shell`: the adjusted frequency.
* `Focus`: organizes zooming at one scale, to differentiate the reduction
  and get `Focus.Good.linear`. This is a pointwise calculation.
* `Sharp`: bounds at a `Focus`, leading to `Sharp.reduction`.
* `Atlas`, `Disp`, `Resources`: additional hypotheses.
* `Match.polarity`: apply these results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Reed

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Action Micro Ultra RM Years
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section Reduction

variable {I J : Type} [Fintype I] [Fintype J]

lemma b_mul {L : Type} [Fintype L] :
    IsBoundedBilinearMap ℝ
      (Function.uncurry (HMul.hMul : Matrix I J ℂ → Matrix J L ℂ → Matrix I L ℂ)) :=
  isBoundedBilinearMap_of_linear (mulLinearMap (l := I) (m := J) (n := L) (A := ℂ) ℝ)

lemma b_vec :
    IsBoundedBilinearMap ℝ
      (Function.uncurry (Matrix.mulVec : Matrix I J ℂ → (J → ℂ) → I → ℂ)) :=
  isBoundedBilinearMap_of_linear (Matrix.mulVecBilin (m := I) (n := J) (A := ℂ) ℝ ℝ)

lemma b_dot :
    IsBoundedBilinearMap ℝ
      (Function.uncurry (dotProduct : (I → ℂ) → (I → ℂ) → ℂ)) :=
  isBoundedBilinearMap_of_linear (dotProductBilin (m := I) (A := ℂ) ℝ ℝ)

lemma b_bound {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [Module ℝ X] [Module ℝ Y] [Module ℝ Z]
    {f : X → Y → Z} (hf : IsBoundedBilinearMap ℝ (Function.uncurry f))
    (x : Hy X) (y : Hy Y) :
    ‖f x y‖ ≲ ‖x‖ * ‖y‖ := by
  obtain ⟨C, hc, h⟩ := hf.bound
  refine ⟨C, hc, .of_forall ?_⟩
  intro i
  dsimp only
  rw [abs_norm, abs_mul, abs_norm, abs_norm, ← mul_assoc]
  exact h x y

lemma bmul {L : Type} [Fintype L] (a : Hy (Matrix I J ℂ)) (b : Hy (Matrix J L ℂ)) :
    ‖a * b‖ ≲ ‖a‖ * ‖b‖ := b_bound b_mul a b

lemma bvec (a : Hy (Matrix I J ℂ)) (v : Hy (J → ℂ)) :
    ‖a *ᵥ v‖ ≲ ‖a‖ * ‖v‖ := b_bound b_vec a v

def realpair (x y : I → ℂ) := (star x ⬝ᵥ y).re

lemma bpair (x y : Hy (I → ℂ)) :
    realpair x y ≲ ‖x‖ * ‖y‖ := by
  have h := b_bound b_dot (star x) y
  unfold realpair
  simp_rw [norm_star] at h
  have t : Ev (|(star x ⬝ᵥ y).re| ≤ ‖star x ⬝ᵥ y‖) :=
    .of_forall (Complex.abs_re_le_norm _)
  ugrow [t, h]

lemma pair_mv (x : I → ℂ) (M : Matrix I J ℂ) (y : J → ℂ) :
    realpair x (M *ᵥ y) = realpair (Mᴴ *ᵥ x) y := by
  unfold realpair
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

lemma pair_add (x y z : I → ℂ) :
    realpair x (y + z) = realpair x y + realpair x z := by
  unfold realpair; rw [dotProduct_add, Complex.add_re]

lemma pair_sub (x y z : I → ℂ) :
    realpair x (y - z) = realpair x y - realpair x z := by
  unfold realpair; rw [dotProduct_sub, Complex.sub_re]

lemma pair_smul (x y : I → ℂ) (r : ℝ) :
    realpair x (r • y) = r * realpair x y := by
  unfold realpair; rw [dotProduct_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma pair_norm (x : I → ℂ) : ‖x‖ ^ 2 ≤ realpair x x := by
  have h : realpair x x = ∑ i, ‖x i‖ ^ 2 := by
    rw [realpair, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_comm, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h]
  apply (Real.le_sqrt (norm_nonneg x) (Finset.sum_nonneg (fun i _ => sq_nonneg _))).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  exact fun i => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

variable [DecidableEq I]

private lemma decompose
    {K R : Matrix I I ℂ} {U V : Matrix I J ℂ}
    (recEq : U * Vᴴ + R * K = 1) (x : I → ℂ) :
    U *ᵥ (Vᴴ *ᵥ x) + R *ᵥ (K *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, recEq, Matrix.one_mulVec]

private lemma decompose_pair
    {K R : Matrix I I ℂ} {U V : Matrix I J ℂ}
    (recEq : U * Vᴴ + R * K = 1) (herm : Kᴴ = K)
    (DK : Matrix I I ℂ) (DU : Matrix I J ℂ) (dl : ℝ) (x : I → ℂ) :
    let h := Vᴴ *ᵥ x
    realpair x (DK *ᵥ x) - dl * realpair h h =
      realpair x ((DK * U + K * DU - dl • V) *ᵥ h) -
      realpair (K *ᵥ x) (DU *ᵥ h) +
      realpair x (DK *ᵥ (R *ᵥ (K *ᵥ x))) := by
  dsimp only
  conv_lhs =>
    lhs; rhs; rhs; rw [← decompose recEq x]
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pair_add, pair_sub, pair_add,
    pair_smul, pair_mv x V, pair_mv x K, herm]
  abel

/-- Linear algebra for reducing the positivity question to a scalar one.
`A` is the cost size (our requested margin); `G` is a smaller size,
the amount desired in the final lower bound modulo error. We keep the
error linear in the principal equation defect. -/
structure Reduction (b : Budget) (A G : Hy ℝ) (K DK R : Hy (Matrix I I ℂ))
    (U V : Hy (Matrix I J ℂ)) : Prop where
  recEq : Ev (U * Vᴴ + R * K = 1)
  herm : Ev (Kᴴ = K)
  u : ‖U‖ ≲ 1
  v : ‖V‖ ≲ 1
  r : ‖R‖ ≲ 1
  dk : ‖DK‖ ≲[b] A
  small : G ≲ A
  /-- If the half-wave columns are present, we can lift a scalar `l`
  and a direction derivative. The latter can be adjusted for positivity as
  long as this costs `O(A*l)` in the differentiated identity. -/
  lift (hne : ¬ Ev (V = 0)) :
    ∃ (l dl : Hy ℝ) (DU : Hy (Matrix I J ℂ)),
      Ev (K * U = l • V) ∧
      (‖DU‖ ≲[b] A) ∧
      (‖DK * U + K * DU - dl • V‖ ≲[b] A * l) ∧
      Ev (0 ≤ dl) ∧ (G ≺₀ dl)

variable {b : Budget} {A G : Hy ℝ} {K DK R : Hy (Matrix I I ℂ)}
  {U V : Hy (Matrix I J ℂ)}
variable (red : Reduction b A G K DK R U V)

namespace Reduction

include red

lemma asc (x : Hy (I → ℂ)) (hx : ¬ ‖x‖ ≲ ‖K *ᵥ x‖) :
    ‖x‖ ≲ ‖Vᴴ *ᵥ x‖ := by
  have e : Ev (‖x‖ ≤ ‖U *ᵥ (Vᴴ *ᵥ x)‖ + ‖R *ᵥ (K *ᵥ x)‖) := by
    filter_upwards [red.recEq] with i hi
    exact (congrArg norm (decompose hi x)).symm.le.trans (norm_add_le ..)
  ugrow [e, bvec U (Vᴴ *ᵥ x), bvec R (K *ᵥ x), red.u, red.r, hx]

lemma nz (x : Hy (I → ℂ)) (hx : ¬ ‖x‖ ≲ ‖K *ᵥ x‖) : ¬ Ev (V = 0) := by
  intro he
  have e : Ev (‖Vᴴ *ᵥ x‖ = 0) := he.mono (fun e => by rw [e]; simp)
  apply hx
  ugrow [red.asc x hx, e]

lemma contr (x : Hy (I → ℂ)) (l : Hy ℝ) (symm : Ev (K * U = l • V)) :
    l * ‖Vᴴ *ᵥ x‖ ≲ ‖K *ᵥ x‖ := by
  have e : Ev (‖Uᴴ *ᵥ (K *ᵥ x)‖ = |l| * ‖Vᴴ *ᵥ x‖) := by
    filter_upwards [symm, red.herm] with i hi hr
    rw [Matrix.mulVec_mulVec]
    rw [← hr, ← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs]
  have a := bvec Uᴴ (K *ᵥ x)
  simp_rw [Matrix.norm_conjTranspose] at a
  ugrow [a, e, red.u]

lemma lifted (x : Hy (I → ℂ)) (hx : ¬ ‖x‖ ≲ ‖K *ᵥ x‖) :
    ∃ r : Hy ℝ, Ev (G * ‖x‖ ^ 2 ≤ r) ∧
      realpair x (DK *ᵥ x) - r ≲[b] A * ‖x‖ * ‖K *ᵥ x‖ := by
  obtain ⟨l, d, T, hs, ht, he, pos, gt⟩ := red.lift (red.nz x hx)
  let y : Hy (J → ℂ) := Vᴴ *ᵥ x
  let E : Hy (Matrix I J ℂ) := DK * U + K * T - d • V
  refine ⟨d * realpair y y, ?_, ?_⟩
  · have h : Ev (‖y‖ ^ 2 ≤ realpair y y) := .of_forall (pair_norm y)
    ugrow [gt, pos, red.asc x hx, h]
  have ay := bvec Vᴴ x
  simp_rw [Matrix.norm_conjTranspose] at ay
  have a : realpair x (E *ᵥ y) ≲[b] A * ‖x‖ * ‖K *ᵥ x‖ := by
    ugrow [bpair x (E *ᵥ y), bvec E y, he, red.contr x l hs]

  have g : realpair (K *ᵥ x) (T *ᵥ y) ≲[b] A * ‖x‖ * ‖K *ᵥ x‖ := by
    ugrow [bpair (K *ᵥ x) (T *ᵥ y), bvec T y, ht, ay, red.v]
  have w : realpair x (DK *ᵥ (R *ᵥ (K *ᵥ x))) ≲[b] A * ‖x‖ * ‖K *ᵥ x‖ := by
    ugrow [bpair x (DK *ᵥ (R *ᵥ (K *ᵥ x))), bvec DK (R *ᵥ (K *ᵥ x)),
      bvec R (K *ᵥ x), red.dk, red.r]
  have e : Ev (realpair x (DK *ᵥ x) - d * realpair y y =
    realpair x (E *ᵥ y) - realpair (K *ᵥ x) (T *ᵥ y) +
      realpair x (DK *ᵥ (R *ᵥ (K *ᵥ x)))) := by
    filter_upwards [red.recEq, red.herm] with i hi hk
    exact decompose_pair hi hk DK T d x
  ugrow [a, g, w, e]

lemma deficit (x : Hy (I → ℂ)) :
    max (G * ‖x‖ ^ 2 - realpair x (DK *ᵥ x)) 0 ≲[b] A * ‖x‖ * ‖K *ᵥ x‖ := by
  obtain ⟨r, f, e⟩ :
      ∃ r : Hy ℝ, Ev (G * ‖x‖ ^ 2 ≤ r) ∧
      realpair x (DK *ᵥ x) - r ≲[b] A * ‖x‖ * ‖K *ᵥ x‖ := by
    by_cases hx : ‖x‖ ≲ ‖K *ᵥ x‖
    · refine ⟨G * ‖x‖ ^ 2, .of_forall le_rfl, ?_⟩
      ugrow [bpair x (DK *ᵥ x), bvec DK x, red.dk, red.small, hx]
    exact red.lifted x hx
  have w : Ev (0 ≤ max (G * ‖x‖ ^ 2 - realpair x (DK *ᵥ x)) 0 ∧
      max (G * ‖x‖ ^ 2 - realpair x (DK *ᵥ x)) 0 ≤ |realpair x (DK *ᵥ x) - r|) := by
    filter_upwards [f] with i hi
    refine ⟨le_max_right .., max_le ?_ (abs_nonneg _)⟩
    rw [abs_sub_comm]
    exact (sub_le_sub_right hi _).trans (le_abs_self _)
  ugrow [w, e]

end Reduction
end Reduction

open _root_.Filter Topology

section Variation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma variation {b : Budget} {x y : Hy E} {f : Hy (E → F)} {A : Hy ℝ}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ (‖fderiv ℝ f z‖ ≲[b] A)) :
    ‖f y - f x‖ ≲[b] A * ‖y - x‖ := by
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  obtain ⟨C, bC, _, hu⟩ := b.uniform (fun z => z ∈ segment ℝ x y) (fun z => ‖fderiv ℝ f z‖)
    (fun _ => A) (fun z hz => (h z hz).2)
  have e : Ev (‖f y - f x‖ ≤ C * |A| * ‖y - x‖) := by
    filter_upwards [hd, hu] with i d w
    exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le d
      (fun z hz => (le_abs_self _).trans (w z hz))
      (left_mem_segment ..) (right_mem_segment ..)
  ugrow [e, b.bound_one.mpr bC]

private lemma reset_scale {f : E → F} {x : E} {t : ℝ} (ht : t ≠ 0)
    (hf : ContDiffAt ℝ ((1:ℕ) : WithTop ℕ∞) (fun h => f (x + t • h)) 0) :
    HasFDerivAt f (t⁻¹ • fderiv ℝ (fun h => f (x + t • h)) 0) x := by
  rw [Nat.cast_one] at hf
  let g (y : E) := t⁻¹ • (y - x)
  have hg : HasFDerivAt g (t⁻¹ • .id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const x).const_smul _
  have he : g x = 0 := by dsimp only [g]; rw [sub_self, smul_zero]
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  rw [← he] at h
  have d := h.comp x hg
  have inv : (fun h => f (x + t • h)) ∘ g = f := by
    funext y; dsimp only [Function.comp_apply, g]
    rw [smul_inv_smul₀ ht, add_sub_cancel]
  rw [inv, he, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at d
  exact d

lemma jet_scale {b : Budget} {f : Hy (E → F)} {x : Hy E} {t A : Hy ℝ} (ht : Ev (t ≠ 0))
    (hf : AllJetAt b A (fun h => f (x + t • h)) 0) :
    Ev (DifferentiableAt ℝ f x) ∧ (‖fderiv ℝ f x‖ ≲[b] A / t) := by
  let T : Hy (E →L[ℝ] F) := fderiv ℝ (fun h => f (x + t • h)) 0
  have d : Ev (HasFDerivAt f (t⁻¹ • T) x) := by
    filter_upwards [ht, (hf 1).cd] with i hi ci
    exact reset_scale hi ci
  refine ⟨d.mono fun h => h.differentiableAt, ?_⟩
  have e : Ev (‖fderiv ℝ f x‖ = |t⁻¹| * ‖T‖) := by
    filter_upwards [d] with i h
    rw [h.fderiv, norm_smul, Real.norm_eq_abs]
  ugrow [e, hf.fderiv.val]

lemma jet_val {b : Budget} {f : Hy (E → F)} {x : Hy E} {t A : Hy ℝ}
    (hf : AllJetAt b A (fun h => f (x + t • h)) 0) :
    ‖f x‖ ≲[b] A := by
  have v := hf.val
  simpa only [smul_zero, add_zero] using v

end Variation

section Gust

private lemma rescale2 {q : PS 4 → ℝ} {x p : V 4} {t : ℝ} (ht : t ≠ 0)
    (hq : ContDiffAt ℝ 1 (fun h : PS 4 => q (x + h.1, p + t • h.2)) 0) :
    ContDiffAt ℝ 1 q (x, p) := by
  let g (z : PS 4) : PS 4 := (z.1 - x, t⁻¹ • (z.2 - p))
  have hg : ContDiffAt ℝ 1 g (x, p) :=
    (contDiffAt_id.fst.sub contDiffAt_const).prodMk
      (contDiffAt_const.fun_smul (contDiffAt_id.snd.sub contDiffAt_const))
  have he : g (x, p) = 0 := by
    dsimp only [g]; rw [sub_self, sub_self, smul_zero]; rfl
  have inv : (fun h : PS 4 => q (x + h.1, p + t • h.2)) ∘ g = q := by
    funext y; dsimp only [Function.comp_apply, g]
    rw [smul_inv_smul₀ ht, add_sub_cancel, add_sub_cancel]
  rw [← inv]
  exact .comp _ (he.symm ▸ hq) hg

private lemma gust_eq {q : PS 4 → ℝ} {x p : V 4} {t : ℝ} (ht : t ≠ 0)
    (hq : ContDiffAt ℝ ((1:ℕ) : WithTop ℕ∞) (fun h : PS 4 => q (x + h.1, p + t • h.2)) 0)
    (i : Fin 4) :
    (fun h => t * pξ i q (x, p + t • h)) =ᶠ[𝓝 0]
      fun h => fderiv ℝ (fun h => q (x, p + t • h)) h (Pi.single i 1) := by
  rw [Nat.cast_one] at hq
  let g (h : V 4) := (x, p + t • h)
  let T : V 4 →L[ℝ] V 4 := t • .id ℝ _
  have hg (h) : HasFDerivAt g (ContinuousLinearMap.prod 0 T) h :=
    (hasFDerivAt_const x h).prodMk (((hasFDerivAt_id h).const_smul t).const_add p)
  have lim : Tendsto g (𝓝 0) (𝓝 (x, p)) := by
    have he : g 0 = (x, p) := by dsimp only [g]; rw [smul_zero, add_zero]
    rw [← he]; exact (hg 0).continuousAt
  filter_upwards [lim.eventually ((rescale2 ht hq).eventually (by simp))] with h d
  change t • fderiv ℝ q (g h) (0, _) = fderiv ℝ (q ∘ g) h _
  rw [((d.differentiableAt one_ne_zero).hasFDerivAt.comp h (hg h)).fderiv,
    ContinuousLinearMap.comp_apply, ← map_smul, Prod.smul_mk, smul_zero]
  rfl

def tickL : V 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := tick
      map_add' := fun x y => by rw [tick, tick, tick, Pi.add_apply, neg_add, add_div]
      map_smul' := fun c x => by
        change -(c * x 0) / 8 = c * (-x 0 / 8)
        rw [← mul_neg, ← mul_div_assoc] }

lemma tick_cost (p : Hy (V 4)) : tick p ≲ ‖p‖ := by
  have e : Ev (|tick p| ≤ ‖tickL‖ * ‖p‖) :=
    .of_forall (tickL.le_opNorm p)
  ugrow [e, Bound.const ‖tickL‖]

private lemma tick_jet {b : Budget} (p : Hy (V 4)) :
    AllJetAt b (tick p) (fun h => tick (p + tick p • h)) 0 := by
  have t : AllJetAt b 1 (fun h => tickL h) 0 :=
    .of_clm (.const _) (.const _)
  have u : AllJetAt b (tick p) (fun _ : V 4 => tick p) 0 :=
    .const (by ugrow [])
  have h := t.const_smul (c := tick p) (B := tick p) (by ugrow [])
  refine (u.add (h.mono (by ugrow []))).congr (.of_forall ?_)
  exact .of_forall fun y => (map_add tickL ..).trans (congrArg _ (map_smul tickL ..))

variable [Request] [Design] [Scene] [Span]
variable {P : Hy Pen} {j : Hy Site} (pol : Policy P) (act : Ev j.active)
  {p : Hy (V 4)} (hp : Ev (tick p ≠ 0))

include pol act hp

private lemma pq_jet (i : Fin 4) :
    AllJetAt (toll j) (P.cash j / tick p)
      (fun h => pξ i (P.q j.s) (j.x, p + tick p • h)) 0 := by
  have d := (pol.jet j (act.mono fun h => h.1) p hp 1).cd
  have h := ((pol.margin j act).q p hp).fderiv.map
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))
  have w := h.const_smul (c := (tick p)⁻¹) (B := (tick p)⁻¹) (by ugrow [])
  refine (w.mono (by ugrow [])).congr ?_
  filter_upwards [d, hp] with k dk hk
  filter_upwards [gust_eq hk dk i] with y e
  exact Eq.symm ((congrArg ((tick p)⁻¹ * ·) e.symm).trans (inv_mul_cancel_left₀ hk _))

private lemma gust1 :
    AllJetAt (toll j) (P.cash j)
      (fun h => (wind (P.q j.s) (j.x, p + tick p • h)).1) 0 := by
  have u := (pol.margin j act).q p hp
  have v := u.const_smul (Budget.Bound.const ((2 * (D : ℝ) + 1) / 8))
  unfold wind
  refine .add (.pi fun i => ?_) ?_
  · exact ((tick_jet p).neg.mul (pq_jet pol act hp i)).mono (by ugrow [])
  · have t := v.map (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0)
    refine (t.mono (by ugrow [])).congr (.of_forall ?_)
    exact .of_forall fun h => congrArg (Pi.single (0 : Fin 4)) (div_mul_eq_mul_div ..).symm

private lemma gust2 :
    AllJetAt (toll j) (tick p * P.margin j)
      (fun h => (wind (P.q j.s) (j.x, p + tick p • h)).2) 0 :=
  .pi fun i => (tick_jet p).mul ((pol.margin j act).px p hp i)

omit pol act hp

/-- Size of a phase-space tangent, normalizing spacetime displacements
by cash and frequency displacements by radius times margin. -/
structure Gust (P : Hy Pen) (j : Hy Site) (r a : Hy ℝ) (w : Hy (PS 4)) : Prop where
  dx : ‖w.1‖ ≲[toll j] P.cash j * a
  dp : ‖w.2‖ ≲[toll j] P.margin j * r * a

include pol act hp

lemma wind_cost {r : Hy ℝ} (hs : ‖p‖ ≲ r) :
    Gust P j r 1 (wind (P.q j.s) (j.x, p)) := by
  constructor
  · ugrow [jet_val (f := fun z => (wind (P.q j.s) (j.x, z)).1) (gust1 pol act hp)]
  · ugrow [jet_val (f := fun z => (wind (P.q j.s) (j.x, z)).2) (gust2 pol act hp), tick_cost p, hs]

omit hp

lemma wind_move {q : Hy (V 4)} {r a : Hy ℝ}
    (hr : Ev (r ≠ 0)) (h : ‖p - q‖ ≲ r * a)
    (seg : ∀ z : Hy (V 4), Ev (z ∈ segment ℝ q p) → r ≲ tick z) :
    Gust P j r a (wind (P.q j.s) (j.x, p) - wind (P.q j.s) (j.x, q)) := by
  let f : Hy (V 4 → PS 4) := fun z => wind (P.q j.s) (j.x, z)
  constructor
  · have e : ‖(f p).1 - (f q).1‖ ≲[toll j] P.cash j / r * ‖p - q‖ := by
      refine variation (f := fun z => (f z).1) ?_
      intro z hz
      have c := seg z hz
      have n : Ev (tick z ≠ 0) := by ugrow [c, hr]
      obtain ⟨d, b⟩ := jet_scale (f := fun z => (f z).1) n (gust1 pol act n)
      exact ⟨d, by ugrow [c, b, hr]⟩
    ugrow [e, h]
  · have e : ‖(f p).2 - (f q).2‖ ≲[toll j] P.margin j * ‖p - q‖ := by
      refine variation (f := fun z => (f z).2) ?_
      intro z hz
      have n : Ev (tick z ≠ 0) := by ugrow [seg z hz, hr]
      obtain ⟨d, b⟩ := jet_scale (f := fun z => (f z).2) n (gust2 pol act n)
      exact ⟨d, by ugrow [b]⟩
    ugrow [e, h]

include hp

lemma diff_cost : |P.diff j p| ≲[toll j] P.cash j := by
  have m := pol.margin j act
  have e := jet_val (f := fun z => P.q j.s (j.x, z)) (m.q p hp)
  unfold Pen.diff
  ugrow [e, m.mic p hp]

end Gust

section Cone

def Cone (s : Sense) (ζ : V 4) : Prop :=
  |s.val * (-ζ 0) - rad (space ζ)| < 0.02 * rad (space ζ)

private lemma cone_arith {t r : ℝ} (h : |t - r| < 0.02 * r) :
    0 < r ∧ 0 < t ∧ r ≤ 2 * t := by
  rw [abs_lt] at h
  exact ⟨by linarith, by linarith, by linarith⟩

variable {s : Sense} {ζ : V 4}

lemma Cone.height (h : Cone s ζ) : 0 < rad (space ζ) := (cone_arith h).1

lemma Cone.pos (h : Cone s ζ) : 0 < s.val * (-ζ 0) := (cone_arith h).2.1

lemma Cone.abs (h : Cone s ζ) : |ζ 0| = s.val * (-ζ 0) :=
  calc
    _ = |s.val * (-ζ 0)| := by rw [abs_mul, s.abs_val, abs_neg, one_mul]
    _ = _ := abs_of_pos h.pos

lemma Cone.norm (h : Cone s ζ) : ‖ζ‖ ≤ 2 * (s.val * (-ζ 0)) := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two h.pos.le)).mpr
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Real.norm_eq_abs, h.abs, two_mul]
    exact le_add_of_nonneg_right h.pos.le
  · exact (norm_le_pi_norm (space ζ) i).trans ((norm_le_rad _).trans (cone_arith h).2.2)

lemma Cone.uniq (h : Cone s ζ) {u : Sense} (g : Cone u ζ) : s = u := by
  have w := h.pos
  have v := g.pos
  cases s <;> cases u <;> try rfl
  all_goals dsimp only [Sense.val] at w v; linarith only [w, v]

lemma cone_smul {c : ℝ} (hc : 0 < c) : Cone s (c • ζ) ↔ Cone s ζ := by
  unfold Cone
  have e : space (c • ζ) = c • space ζ := rfl
  rw [e, Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_left_comm s.val,
    rad_smul, abs_of_pos hc, ← mul_sub, abs_mul, abs_of_pos hc,
    mul_left_comm (0.02 : ℝ), mul_lt_mul_iff_right₀ hc]

lemma Cone.eventually (h : Cone s ζ) : ∀ᶠ ξ in 𝓝 ζ, Cone s ξ := by
  have e : Continuous (fun ζ : V 4 => rad (space ζ)) :=
    continuous_rad.comp (continuous_pi fun i => continuous_apply i.succ)
  exact ((continuous_const.mul (continuous_apply 0).neg).sub e).abs.continuousAt.eventually_lt
    (continuous_const.mul e).continuousAt h

private lemma cone_mem {t r : ℝ} (h : coneSwitch 0.009 0.01 s t r ≠ 0) :
    |s.val * t - r| < 0.02 * r := by
  by_cases hr : 0 < r
  · by_contra! hf
    apply h
    rw [coneSwitch, ite_eq_left hr]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((mul_le_mul_of_nonneg_right (by norm_num) hr.le).trans hf))
        (mul_nonneg (by norm_num) hr.le))
  · exact False.elim (h (ite_eq_right hr))

def metric (e : Mat 4 4) := eᵀ * ESU.eta * e

variable [KitSym] {q : S3} {e : Mat 4 4} (fiber : SymbolFiber q e ζ)

include fiber

lemma cone_of_entry {i : Ix.State} {k : WaveIx} (h : symV q e ζ i k ≠ 0) : Cone k.1 ζ := by
  apply cone_mem
  intro he
  exact h (by rw [← fiber.v_cone, coneDiag, Matrix.mul_diagonal, he, Complex.ofReal_zero, mul_zero])

lemma cone_of_ne (h : symV q e ζ ≠ 0) : ∃ s, Cone s ζ := by
  by_contra hn
  apply h
  exact Matrix.ext fun i k => not_ne_iff.mp (fun e => hn ⟨k.1, cone_of_entry fiber e⟩)

lemma reduce_signed (h : Cone s ζ) :
    symK q e ζ * symU q e ζ = dPi (metric e) s ζ • symV q e ζ := by
  rw [fiber.reduction]
  refine Matrix.ext fun i k => ?_
  rw [symPi, Matrix.mul_diagonal, Matrix.smul_apply, Complex.real_smul]
  by_cases hz : symV q e ζ i k = 0
  · rw [hz, zero_mul, mul_zero]
  · rw [(cone_of_entry fiber hz).uniq h]
    exact mul_comm ..

end Cone

section Temporal

lemma tick_eq (j : Site) (p : V 4) : tick p = -j.freq p 0 := by
  change tick p = -((vecT 8⁻¹ 0) ⬝ᵥ p)
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [vecT_zero, vecT_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [tick, div_eq_inv_mul, mul_neg]

lemma freq_space_add (a : Patch) (x p : V 4) (u : ℝ) :
    space (a.freq x *ᵥ (p + Pi.single 0 u)) = space (a.freq x *ᵥ p) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_single]
  funext i
  change (a.freq x *ᵥ p) i.succ + a.freq x i.succ 0 * u = (a.freq x *ᵥ p) i.succ
  rw [Patch.freq, Patch.block, Matrix.of_apply, vecT_succ, vecT_zero, zero_mul, add_zero]

variable {s : Sense} {j : Site} {p : V 4}

lemma rho_pos (hp : tick p ≠ 0) : 0 < ‖j.freq p‖ :=
  norm_pos_iff.mpr fun h => hp (by rw [tick_eq j, h, Pi.zero_apply, neg_zero])

lemma Cone.water (h : Cone s (j.freq p)) : waterfront j p := by
  rw [waterfront, tick_eq j, abs_neg, h.abs]
  exact h

variable (s) (e : ESU → Mat 4 4) (a : Patch)

lemma ripple_add (x p : V 4) (u : ℝ) :
    ripple s e a (x, p + Pi.single 0 u) = ripple s e a (x, p) + -(s.val * (u / 8)) := by
  dsimp only [ripple]
  rw [freq_space_add, tick, tick, Pi.add_apply, Pi.single_eq_same,
    neg_add, add_div, neg_div _ u, mul_add, mul_neg, add_sub_right_comm]

lemma ripple_fd (x p : V 4) (u : ℝ) :
    fderiv ℝ (ripple s e a) (x, p + Pi.single 0 u) = fderiv ℝ (ripple s e a) (x, p) := by
  have h : (x, p + Pi.single 0 u) = (x, p) + ((0 : V 4), Pi.single (0 : Fin 4) u) := by
    rw [Prod.mk_add_mk, add_zero]
  have g : (fun z => ripple s e a (z + (0, Pi.single 0 u))) =
      fun z => ripple s e a z + -(s.val * (u / 8)) := by
    funext ⟨x, p⟩; rw [Prod.mk_add_mk, add_zero, ripple_add]
  rw [h, ← fderiv_comp_add_right, g, fderiv_add_const]

def shell (j : Site) (p : V 4) :=
  p + Pi.single 0 ((s.val * ripple s e j.s (j.x, p)) * 8)

lemma ripple_shell (j : Site) (p : V 4) : ripple s e j.s (j.x, shell s e j p) = 0 := by
  have h : s.val * s.val = 1 := by cases s <;> norm_num [Sense.val]
  rw [shell, ripple_add, mul_div_cancel_right₀ _ (by norm_num), ← mul_assoc, h, one_mul,
    add_neg_cancel]

lemma dist_shell (j : Site) (p : V 4) :
    ‖p - shell s e j p‖ = |ripple s e j.s (j.x, p)| * 8 := by
  rw [shell, sub_add_cancel_left, norm_neg, Pi.norm_single, Real.norm_eq_abs,
    abs_mul, abs_mul, s.abs_val, one_mul, abs_of_pos (by norm_num : (0:ℝ)<8)]

end Temporal

section Dispersion

/-- Facts about the dispersion function and roots used here. -/
structure Disp (e : Mat 4 4) : Prop where
  smooth (s ζ) (hne : ζ ≠ 0) :
    DifferentiableAt ℝ
      (fun v : Mat 4 4 × V 4 => dPi v.1 s v.2)
      (metric e, ζ)
  conic (s ζ) (h : Cone s ζ) :
    dPi (metric e) s ζ = s.val * (-ζ 0) - hroot (metric e) s (space ζ)
  scale (s ζ r) (hr : 0 < r) : dPi (metric e) s (r • ζ) = r * dPi (metric e) s ζ
  close (s ξ) : |hroot (metric e) s ξ - rad ξ| ≤ 0.0001 * rad ξ

variable {s : Sense} {j : Site} {p : V 4} {e : ESU → Mat 4 4}

lemma Cone.ripple_bound (h : Cone s (j.freq p)) (d : Disp (e j.pt)) :
    |ripple s e j.s (j.x, p)| ≤ ‖j.freq p‖ := by
  have a : s.val * (-j.freq p 0) ≤ ‖j.freq p‖ := by
    rw [← h.abs]
    exact norm_le_pi_norm (j.freq p) 0
  change |s.val * tick p - hroot (metric (e j.pt)) s (space (j.freq p))| ≤ _
  rw [tick_eq j, abs_le]
  have b := abs_lt.mp h
  have c := abs_le.mp (d.close s (space (j.freq p)))
  constructor <;> linarith only [a, b, c]

lemma Cone.shellCone (h : Cone s (j.freq p)) (d : Disp (e j.pt)) :
    Cone s (j.freq (shell s e j p)) := by
  let q := shell s e j p
  have v : s.val * tick q = hroot (metric (e j.pt)) s (space (j.freq q)) :=
    sub_eq_zero.mp (ripple_shell s e j p)
  have g : space (j.freq q) = space (j.freq p) := freq_space_add ..
  change Cone s (j.freq q)
  rw [Cone, ← tick_eq, v, g]
  exact (d.close ..).trans_lt (mul_lt_mul_of_pos_right (by norm_num) h.height)

lemma Cone.seg (h : Cone s (j.freq p)) (d : Disp (e j.pt))
    {z} (hz : z ∈ segment ℝ (shell s e j p) p) :
    ‖j.freq p‖ ≤ 4 * |tick z| := by
  let q := shell s e j p
  have u : ‖j.freq p‖ / 4 ≤ s.val * tick p := by
    rw [tick_eq j]; linarith only [h.norm, h.pos]
  have v : ‖j.freq p‖ / 4 ≤ s.val * tick q := by
    have g : space (j.freq q) = space (j.freq p) := freq_space_add ..
    have k := abs_lt.mp (h.shellCone d)
    rw [g] at k
    rw [tick_eq j]
    linarith only [h.norm, abs_lt.mp h, k]
  let L := s.val • tickL
  have t : ‖j.freq p‖ / 4 ≤ s.val * tick z :=
    (convex_halfSpace_ge L.toLinearMap.isLinear (‖j.freq p‖ / 4)).segment_subset v u hz
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  exact t.trans ((le_abs_self _).trans_eq (by rw [abs_mul, s.abs_val, one_mul]))

end Dispersion

section Direction

variable {I J : Type} [Fintype I] [Fintype J]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Differentiate a polarized identity on a cone. We may want to change
direction on the principal term (only); the first term on the right
accounts for this change. -/
lemma linearize
    {K : X → Matrix I I ℂ} {U V : X → Matrix I J ℂ} {l : X → ℝ} {z : X}
    (k : DifferentiableAt ℝ K z) (u : DifferentiableAt ℝ U z)
    (v : DifferentiableAt ℝ V z) (d : DifferentiableAt ℝ l z)
    (h : (fun x => K x * U x) =ᶠ[𝓝 z] fun x => l x • V x) (w θ : X) :
    fderiv ℝ K z w * U z + K z * fderiv ℝ U z θ - fderiv ℝ l z θ • V z =
      fderiv ℝ K z (w - θ) * U z + l z • fderiv ℝ V z θ := by
  have a := (b_mul.hasFDerivAt _).comp z (k.hasFDerivAt.prodMk u.hasFDerivAt)
  have b := d.hasFDerivAt.smul v.hasFDerivAt
  have m : K z * fderiv ℝ U z θ + fderiv ℝ K z θ * U z =
      l z • fderiv ℝ V z θ + fderiv ℝ l z θ • V z :=
    DFunLike.congr_fun (a.unique (b.congr_of_eventuallyEq h)) θ
  rw [← add_sub_cancel_right (l z • fderiv ℝ V z θ) (fderiv ℝ l z θ • V z),
    ← m, map_sub, Matrix.sub_mul]
  abel

end Direction

abbrev Params := V 4 × Mat 4 4 × V 4

def eval {I J : Type} (a : ASym I J) (w : Params) :=
  a (sph.toSph w.1) w.2.1 w.2.2

lemma metric_diff (e : Mat 4 4) : DifferentiableAt ℝ metric e :=
  (differentiableAt_id.matrix_transpose.matrix_mul (differentiableAt_const _)).matrix_mul
    differentiableAt_id

structure Valid [KitSym] (e : Mat 4 4) : Prop where
  disp : Disp e
  fiber (q ζ) (hne : ζ ≠ 0) : SymbolFiber q e ζ
  conic (q ζ) (hne : ζ ≠ 0) (r : ℝ) (hr : 0 < r) :
    symK q e (r • ζ) = symK q e ζ

lemma valid_eventually [KitSym] [KitSymOK] (d : ∀ᶠ e in 𝓝 1, Disp e) :
    ∀ᶠ e in 𝓝 1, Valid e := by
  filter_upwards [d, KitSymOK.fiber, KitSymOK.k] with e de fe ke
  exact ⟨de, fe, fun q ζ hn r hr => by rw [(ke q ζ hn).2 r hr, Real.rpow_zero, one_smul]⟩

/-- A choice of base and frequency and of coframe. We use it to freeze
a frequency scale `r` for differentiating on phase space. -/
structure Focus where
  j : Site
  p : V 4
  e : ESU → Mat 4 4

namespace Focus

variable (F : Focus)

def center : PS 4 := (F.j.x, F.p)

def r := ‖F.j.freq F.p‖

def q (z : PS 4) := (F.j.s.pt z.1).2

def co (z : PS 4) := F.e (F.j.s.pt z.1)

def freq (z : PS 4) := F.j.s.freq z.1 *ᵥ z.2

def cov (z : PS 4) := F.r⁻¹ • F.freq z

def params (z : PS 4) : Params := ((F.q z).1, F.co z, F.cov z)

def zoom {I J : Type} (a : ASym I J) (z : PS 4) :=
  a (F.q z) (F.co z) (F.cov z)

lemma zoom_eq {I J : Type} (a : ASym I J) : F.zoom a = eval a ∘ F.params := by
  funext z
  change _ = a (sph.toSph (sph.incl (F.q z))) (F.co z) (F.cov z)
  rw [sph.toSph_incl]; rfl

def ell (s : Sense) (z : PS 4) := dPi (metric (F.co z)) s (F.cov z)

def patch (s : Sense) := Cone s (F.j.freq F.p)

def adjusted (s : Sense) := shell s F.e F.j F.p

def height (s : Sense) := F.ell s F.center

section
variable [Request] [Design]

def w (P : Pen) := wind (P.q F.j.s) F.center

/-- The adjusted tangent from evaluating the field on the error-free shell. -/
def θ (P : Pen) (s : Sense) := wind (P.q F.j.s) (F.j.x, F.adjusted s)

def gain (P : Pen) (s : Sense) := fderiv ℝ (F.ell s) F.center (F.θ P s)
end

def val {I J : Type} (a : ASym I J) := F.zoom a F.center

def deriv {I J : Type} [Fintype I] [Fintype J] (a : ASym I J) :=
  fderiv ℝ (F.zoom a) F.center

variable [KitSym]

structure Good : Prop where
  nz : tick F.p ≠ 0
  diff : DifferentiableAt ℝ F.params F.center
  valid : ∀ᶠ z in 𝓝 F.center, Valid (F.co z)

namespace Good

variable {F} (h : F.Good) {s : Sense} (hc : F.patch s)

include h

lemma disp : Disp (F.co F.center) := h.valid.self_of_nhds.disp
lemma pos : 0 < F.r := rho_pos h.nz

lemma unit : ‖F.cov F.center‖ = 1 := by
  rw [cov, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h.pos)]
  exact inv_mul_cancel₀ h.pos.ne'

lemma ne : F.cov F.center ≠ 0 := norm_ne_zero_iff.mp (h.unit.symm ▸ one_ne_zero)
lemma df : DifferentiableAt ℝ F.cov F.center := h.diff.snd.snd

lemma off : ∀ᶠ z in 𝓝 F.center, F.cov z ≠ 0 := h.df.continuousAt.eventually_ne h.ne

lemma invariant : F.zoom symK =ᶠ[𝓝 F.center] fun z => symK (F.q z) (F.co z) (F.freq z) := by
  filter_upwards [h.valid, h.off] with z v w
  exact v.conic _ _ (fun e => w (by rw [cov, e, smul_zero])) _ (inv_pos.mpr h.pos)

lemma fiber : SymbolFiber (F.q F.center) (F.co F.center) (F.cov F.center) :=
  h.valid.self_of_nhds.fiber _ _ h.ne

lemma ell_diff (s) : DifferentiableAt ℝ (F.ell s) F.center := by
  have de : DifferentiableAt ℝ F.co F.center := h.diff.snd.fst
  exact DifferentiableAt.comp (f := fun z => (metric (F.co z), F.cov z)) F.center
    (h.disp.smooth s _ h.ne) (((metric_diff _).comp _ de).prodMk h.df)

lemma cover (hn : F.val symV ≠ 0) : ∃ s, F.patch s := by
  obtain ⟨s, hs⟩ := cone_of_ne h.fiber hn
  exact ⟨s, (cone_smul (inv_pos.mpr h.pos)).mp hs⟩

include hc

lemma cone : ∀ᶠ z in 𝓝 F.center, Cone s (F.cov z) :=
  have c : Cone s (F.cov F.center) := (cone_smul (inv_pos.mpr h.pos)).mpr hc
  h.df.continuousAt.eventually c.eventually

lemma reduce :
    (fun z => F.zoom symK z * F.zoom symU z) =ᶠ[𝓝 F.center]
      fun z => F.ell s z • F.zoom symV z := by
  filter_upwards [h.valid, h.off, h.cone hc] with z v w c
  exact reduce_signed (v.fiber _ _ w) c

lemma polarize : F.val symK * F.val symU = F.height s • F.val symV :=
  (h.reduce hc).eq_of_nhds

lemma ripple_eq : ripple s F.e F.j.s =ᶠ[𝓝 F.center] fun z => F.r * F.ell s z := by
  filter_upwards [h.valid, h.cone hc] with z v c
  have k : Cone s (F.freq z) := (cone_smul (inv_pos.mpr h.pos)).mp c
  rw [ell, cov, v.disp.scale _ _ _ (inv_pos.mpr h.pos), mul_inv_cancel_left₀ h.pos.ne',
    v.disp.conic s _ k]
  have t : tick z.2 = -F.freq z 0 := tick_eq ⟨F.j.s, z.1⟩ _
  dsimp only [ripple]; rw [t]; rfl

lemma moved : ‖F.p - F.adjusted s‖ = |F.r * F.height s| * 8 :=
  (dist_shell ..).trans (congrArg (fun d => |d| * 8) (h.ripple_eq hc).eq_of_nhds)

lemma short : ‖F.p - F.adjusted s‖ ≤ F.r * 8 :=
  (dist_shell ..).le.trans
    (mul_le_mul_of_nonneg_right (Cone.ripple_bound hc h.disp) (by norm_num))

lemma path (z) (hz : z ∈ segment ℝ (F.adjusted s) F.p) : F.r ≤ 4 * |tick z| :=
  Cone.seg hc h.disp hz

variable [Request] [Design]

lemma slope (P : Pen) :
    blow (P.q F.j.s) (ripple s F.e F.j.s) (F.j.x, F.adjusted s) = F.r * F.gain P s := by
  have e : fderiv ℝ (ripple s F.e F.j.s) (F.j.x, F.adjusted s) =
      fderiv ℝ (ripple s F.e F.j.s) F.center := ripple_fd ..
  rw [blow, e, (h.ripple_eq hc).fderiv_eq, fderiv_const_mul (h.ell_diff s)]; rfl

lemma linear (P : Pen)
    (k : DifferentiableAt ℝ (F.zoom symK) F.center)
    (u : DifferentiableAt ℝ (F.zoom symU) F.center)
    (v : DifferentiableAt ℝ (F.zoom symV) F.center) :
    let t := F.θ P s
    F.deriv symK (F.w P) * F.val symU + F.val symK * F.deriv symU t -
      F.gain P s • F.val symV =
      F.deriv symK (F.w P - t) * F.val symU + F.height s • F.deriv symV t :=
  linearize k u v (h.ell_diff s) (h.reduce hc) _ _

end Good
end Focus

section Sharp

variable [Request] [Design] [Scene] [Span] [KitSym]

structure Sharp (F : Hy Focus) (P : Hy Pen) : Prop where
  good : Ev F.Good
  near : Ultra.Near (𝓝 1) (F.co F.center)
  pr : ‖F.p‖ ≲ F.r
  policy : Policy P
  active : Ev F.j.active
  cost {a : Hy ℝ} {w : Hy (PS 4)} (g : Gust P F.j F.r a w) :
    ‖fderiv ℝ F.params F.center w‖ ≲[toll F.j] P.margin F.j * a
  agree : Ev (waterfront F.j F.p → P.diff F.j F.p = 0)
  root : Ev (∀ s p, waterfront F.j p →
    ripple s F.e F.j.s (F.j.x, p) = 0 →
    P.margin F.j * N ^ (-kap / 1000) * |tick p| ≤
      blow (P.q F.j.s) (ripple s F.e F.j.s) (F.j.x, p))
  small : N ^ (-kap / 500) ≲ 1
  tiny : N ^ (-kap / 500) ≺ N ^ (-kap / 1000)
  pos : Ev (0 < N ^ (-kap / 1000))

namespace Sharp

variable {F : Hy Focus} {P : Hy Pen} (u : Sharp F P)

include u

section Compact
open Ultra.Extensions

variable {I J : Type} [Fintype I] [Fintype J] {A : ASym I J} {m : ℝ}
  (ha : CompactSym m A)

include ha

lemma jet : AllJetAt .base 1 (eval A) (F.params F.center) := by
  obtain ⟨q, v⟩ := exists_near_of_compactSpace (F.q F.center)
  have w : Ev (F.cov F.center ∈ Metric.sphere 0 1) :=
    u.good.mono fun h => mem_sphere_zero_iff_norm.mpr h.unit
  obtain ⟨ζ, c, t⟩ := (isCompact_sphere _ _).exists_near w
  have nz := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp c).symm ▸ one_ne_zero)
  have n := v.map_nhds continuous_subtype_val.continuousAt
  exact .of_near (Filter.Eventually.self_of_nhds ha q ζ nz).1 (n.prodMk (u.near.prodMk t))

lemma value : ‖F.val A‖ ≲ 1 := by
  simp_rw [Focus.val, Focus.zoom_eq]
  exact Budget.bound_base.mp (u.jet ha).val

lemma d_eval : Ev (DifferentiableAt ℝ (eval A) (F.params F.center)) :=
  (u.jet ha 1).cd.mono fun h => h.differentiableAt (by rw [Nat.cast_one]; exact one_ne_zero)

lemma d_zoom : Ev (DifferentiableAt ℝ (F.zoom A) F.center) := by
  filter_upwards [u.d_eval ha, u.good] with i d h
  rw [F.zoom_eq A]
  exact d.comp _ h.diff

lemma direction {a : Hy ℝ} {w : Hy (PS 4)} (g : Gust P F.j F.r a w) :
    ‖F.deriv A w‖ ≲[toll F.j] P.margin F.j * a := by
  have d : Ev (‖F.deriv A w‖ ≤ ‖fderiv ℝ (eval A) (F.params F.center)‖ *
      ‖fderiv ℝ F.params F.center w‖) := by
    filter_upwards [u.d_eval ha, u.good] with i d h
    rw [Focus.deriv, F.zoom_eq A, fderiv_comp _ d h.diff, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.le_opNorm _ _
  ugrow [d, Budget.bound_base.mp (u.jet ha).fderiv.val, u.cost g]

end Compact

lemma nz : Ev (tick F.p ≠ 0) := u.good.mono fun h => h.nz
lemma r_pos : Ev (0 < F.r) := u.good.mono fun h => h.pos

lemma w : Gust P F.j F.r 1 (F.w P) := wind_cost u.policy u.active u.nz u.pr

lemma cover (hn : ¬ Ev (F.val symV = 0)) : ∃ s : Hy Sense, Ev (F.patch s) := by
  refine ev_exists.mp ?_
  filter_upwards [u.good, ev_not.mpr hn] with i h hne
  exact h.cover hne

section Patch

variable {s : Hy Sense} (hc : Ev (F.patch s))

include hc

lemma path (z : Hy (V 4)) (hz : Ev (z ∈ segment ℝ (F.adjusted s) F.p)) : F.r ≲ tick z := by
  have e : Ev (F.r ≤ 4 * |tick z|) := by
    filter_upwards [u.good, hc, hz] with i h k l
    exact h.path k z l
  ugrow [e, u.r_pos]

lemma tickAdj : F.r ≲ tick (F.adjusted s) :=
  u.path hc _ (.of_forall (left_mem_segment ..))

lemma adjusted : Gust P F.j F.r 1 (F.θ P s) := by
  have n : Ev (tick (F.adjusted s) ≠ 0) := by ugrow [u.tickAdj hc, u.r_pos]
  refine wind_cost u.policy u.active n ?_
  have e : Ev (‖F.p - F.adjusted s‖ ≤ F.r * 8) := by
    filter_upwards [u.good, hc] with i h k
    exact h.short k
  vgrow! [u.pr, e]

lemma change_dir : Gust P F.j F.r (F.height s) (F.w P - F.θ P s) := by
  refine wind_move u.policy u.active (u.r_pos.mono fun h => h.ne') ?_ (u.path hc)
  have e : Ev (‖F.p - F.adjusted s‖ = |F.r * F.height s| * 8) := by
    filter_upwards [u.good, hc] with i h k
    exact h.moved k
  ugrow [e]

lemma gain :
    Ev (0 ≤ F.gain P s) ∧
      P.margin F.j * N ^ (-kap / 500) ≺₀ F.gain P s := by
  have h : Ev (P.margin F.j * N ^ (-kap / 1000) * |tick (F.adjusted s)| ≤
      F.r * F.gain P s) := by
    filter_upwards [u.good, hc, u.root] with i h c r
    rw [← h.slope c P]
    exact r _ _ ((Cone.shellCone c h.disp).water) (ripple_shell ..)
  have m : Ev (0 ≤ P.margin F.j) := by
    filter_upwards [u.policy.rules, (u.policy.margin _ u.active).rate_ge] with i r t
    exact mul_nonneg (r.nonneg _) (zero_le_one.trans t)
  ugrow [u.tiny, u.pos, u.r_pos, m, h, u.tickAdj hc]

lemma linear [KitSymOK] :
    ‖F.deriv symK (F.w P) * F.val symU + F.val symK * F.deriv symU (F.θ P s) -
      F.gain P s • F.val symV‖ ≲[toll F.j] P.margin F.j * F.height s := by
  have e : Ev (‖F.deriv symK (F.w P) * F.val symU + F.val symK * F.deriv symU (F.θ P s) -
      F.gain P s • F.val symV‖ ≤ ‖F.deriv symK (F.w P - F.θ P s) * F.val symU‖ +
        |F.height s| * ‖F.deriv symV (F.θ P s)‖) := by
    filter_upwards [u.good, hc, u.d_zoom KitSymOK.k, u.d_zoom KitSymOK.u, u.d_zoom KitSymOK.v]
      with i h c k a b
    rw [h.linear c P k a b, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_add_le ..
  ugrow [e, bmul (F.deriv symK (F.w P - F.θ P s)) (F.val symU),
    u.direction KitSymOK.k (u.change_dir hc), u.value KitSymOK.u,
    u.direction KitSymOK.v (u.adjusted hc)]

end Patch

variable [KitSymOK]

lemma reduction : Reduction (toll F.j) (P.margin F.j) (P.margin F.j * N ^ (-kap / 500))
    (F.val symK) (F.deriv symK (F.w P)) (F.val symE) (F.val symU) (F.val symV) where
  recEq := u.good.mono (fun h => h.fiber.reconstruction)
  herm := u.good.mono (fun h => h.fiber.k_herm)
  u := u.value KitSymOK.u
  v := u.value KitSymOK.v
  r := u.value KitSymOK.e
  dk := by ugrow [u.direction KitSymOK.k u.w]
  small := by ugrow [u.small]
  lift hne := by
    obtain ⟨s, c⟩ := u.cover hne
    refine ⟨F.height s, F.gain P s, F.deriv symU (F.θ P s), ?_, ?_, u.linear c, u.gain c⟩
    · filter_upwards [u.good, c] with i h hc
      exact h.polarize hc
    · ugrow [u.direction KitSymOK.u (u.adjusted c)]

lemma mismatch (x : Hy (Ix.State → ℂ)) :
    |P.diff F.j F.p| * ‖x‖ ≲[toll F.j] P.cash F.j * ‖F.val symK *ᵥ x‖ := by
  by_cases hx : ‖x‖ ≲ ‖F.val symK *ᵥ x‖
  · ugrow [hx, diff_cost u.policy u.active u.nz]
  obtain ⟨s, c⟩ := u.cover (u.reduction.nz x hx)
  have e : Ev (P.diff F.j F.p = 0) := by
    filter_upwards [c, u.agree] with i hc h
    exact h (Cone.water hc)
  ugrow [e]

end Sharp
end Sharp

/-- Sphere position and covector in frame coordinates. -/
def layout (a : Patch) (z : PS 4) : PS 4 :=
  ((a.pt z.1).2.1, a.freq z.1 *ᵥ z.2)

/-- Chart estimates needed here. -/
structure Atlas : Prop where
  norm (j : Hy Site) (hx : Ev (‖j.x‖ ≤ 1/4)) (p : Hy (V 4)) :
    ‖p‖ ≲ ‖j.freq p‖
  diff (a) (z : PS 4) (hx : ‖z.1‖ ≤ 1/4) : DifferentiableAt ℝ (layout a) z
  deriv (j : Hy Site) (hx : Ev (‖j.x‖ ≤ 1/4))
      (p : Hy (V 4)) (hp : ‖p‖ ≲ 1) :
    ‖fderiv ℝ (layout j.s) (j.x, p)‖ ≲ 1

namespace Focus

variable (F : Focus)

def field (x : V 4) := F.e (F.j.s.pt x)

def normFreq := F.r⁻¹ • F.p

lemma params_diff (a : Atlas) (hx : ‖F.j.x‖ ≤ 1/4)
    (de : DifferentiableAt ℝ F.field F.j.x) :
    DifferentiableAt ℝ F.params F.center ∧
      ∀ w : PS 4,
        let u := fderiv ℝ (layout F.j.s) (F.j.x, F.normFreq) (w.1, F.r⁻¹ • w.2)
        fderiv ℝ F.params F.center w = (u.1, fderiv ℝ F.field F.j.x w.1, u.2) := by
  let L : PS 4 →L[ℝ] PS 4 :=
    (ContinuousLinearMap.fst ..).prod (F.r⁻¹ • ContinuousLinearMap.snd ..)
  have t := (a.diff F.j.s (L F.center) hx).hasFDerivAt.comp F.center L.hasFDerivAt
  have d := t.fst.prodMk ((de.hasFDerivAt.comp (f := Prod.fst) F.center
    (ContinuousLinearMap.fst ℝ (V 4) (V 4)).hasFDerivAt).prodMk t.snd)
  have h := d.congr_of_eventuallyEq (f₁ := F.params) (.of_forall fun z =>
    congrArg (fun c => ((F.q z).1, F.co z, c)) (Matrix.mulVec_smul ..).symm)
  exact ⟨h.differentiableAt, fun w => DFunLike.congr_fun h.fderiv w⟩

end Focus

lemma dir_cost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A : Hy ℝ} (T : Hy (V 4 →L[ℝ] E))
    (h : ∀ i, ‖T (Pi.single i 1)‖ ≲[b] A) (x : Hy (V 4)) :
    ‖T x‖ ≲[b] A * ‖x‖ := by
  have s (I : Finset (Fin 4)) : ‖T (∑ i ∈ I, Pi.single i (x i))‖ ≲[b] A * ‖x‖ := by
    induction I using Finset.induction with
    | empty => simp_rw [Finset.sum_empty, map_zero, norm_zero]; ugrow []
    | @insert i I hi ih =>
      have e (x : V 4) : Pi.single (M := fun _ => ℝ) i (x i) = x i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      simp_rw [Finset.sum_insert hi, map_add, e, map_smul]
      have k : Ev (|x i| ≤ ‖x‖) := .of_forall (norm_le_pi_norm x i)
      vgrow [ih, h i, k]
  simpa only [Finset.univ_sum_single] using s Finset.univ

namespace Focus

variable [Request] [Design] [Scene]
variable {F : Hy Focus} {P : Hy Pen}

lemma param_cost (a : Atlas) (hx : Ev (‖F.j.x‖ ≤ 1/4))
    (m : Margin P F.j)
    (de : Ev (DifferentiableAt ℝ F.field F.j.x))
    (h : ∀ i, ‖F.j.partialAt F.e i‖ ≲[toll F.j] P.rate F.j)
    {v : Hy ℝ} {w : Hy (PS 4)} (g : Gust P F.j F.r v w) :
    ‖fderiv ℝ F.params F.center w‖ ≲[toll F.j] P.margin F.j * v := by
  have normed : ‖F.normFreq‖ ≲ 1 := by
    unfold normFreq r
    vgrow [a.norm F.j hx F.p]
  let T : Hy (PS 4 →L[ℝ] PS 4) := fderiv ℝ (layout F.j.s) (F.j.x, F.normFreq)
  let u : Hy (PS 4) := T (w.1, F.r⁻¹ • w.2)
  have cash : P.cash F.j ≲ P.margin F.j := by
    unfold Pen.margin; ugrow [m.rate_ge]
  have b : ‖u‖ ≲[toll F.j] P.margin F.j * v := by
    dsimp only [u]
    vgrow [g.dx, g.dp, a.deriv F.j hx F.normFreq normed, cash]
  have c : ‖fderiv ℝ F.field F.j.x w.1‖ ≲[toll F.j] P.margin F.j * v := by
    unfold Pen.margin
    ugrow [g.dx, dir_cost (fderiv ℝ F.field F.j.x) h w.1]
  have e : Ev (fderiv ℝ F.params F.center w = (u.1, fderiv ℝ F.field F.j.x w.1, u.2)) := by
    filter_upwards [hx, de] with i x d
    exact (F.params_diff a x d).2 w
  vgrow [b, c, e]

end Focus

section Transfer

variable [Request] [Design]

section Internal
variable [Moment]

def focus (f : ESU → Phase) (j : Site) (p : V 4) : Focus :=
  ⟨j, p, mast f j.side⟩

variable [KitSym]

def raw (f : ESU → Phase) (j : Site) (z : PS 4) :=
  symK (j.s.pt z.1).2 (mast f j.side (j.s.pt z.1)) (j.s.freq z.1 *ᵥ z.2)

lemma focus_match {J : Type} {f : ESU → Phase} {j : Site} {p : V 4} {B : Nib Ix.State J}
    (P : Pen) (h : (focus f j p).Good)
    (m : B.symb j =ᶠ[𝓝 (j.x, p)] raw f j) :
    let F := focus f j p
    B.atSite j p = F.val symK ∧
      blow (P.q j.s) (B.symb j) (j.x, p) = F.deriv symK (F.w P) := by
  have e : B.symb j =ᶠ[𝓝 (j.x, p)] (focus f j p).zoom symK := m.trans h.invariant.symm
  exact ⟨e.eq_of_nhds, DFunLike.congr_fun e.fderiv_eq _⟩

end Internal

variable [Scene]

structure Resources : Prop where
  disp : ∀ᶠ e in 𝓝 1, Disp e
  atlas : Atlas
  small : N ^ (-kap / 500) ≲ 1
  tiny : N ^ (-kap / 500) ≺ N ^ (-kap / 1000)
  pos : Ev (0 < N ^ (-kap / 1000))

variable [Span] [KitSym] {J : Type}

/-- Symbols match with a beacon on the active region. -/
structure Match (B : Hy (Nib Ix.State J)) (f : Hy (ESU → Phase)) (P : Hy Pen) : Prop where
  beacon : Beacon f P
  stitch (j : Hy Site) (hj : Ev j.active) : Stitch P j B.M
  near (j : Hy Site) (hj : Ev j.active) : Ultra.Near (𝓝 1) (mast f j.side j.pt)
  diff : Ev (∀ j : Site, j.active →
    DifferentiableAt ℝ (fun x => mast f j.side (j.s.pt x)) j.x)
  symbol : Ev (∀ j : Site, j.active → ∀ p, tick p ≠ 0 →
    B.symb j =ᶠ[𝓝 (j.x, p)] raw f j)

namespace Match

variable [KitSymOK] {B : Hy (Nib Ix.State J)} {f : Hy (ESU → Phase)} {P : Hy Pen}
  (m : Match B f P) (r : Resources)

include m r

section

variable {j : Hy Site} (hj : Ev j.active)
  {p : Hy (V 4)} (hp : Ev (tick p ≠ 0))

include hj hp

lemma sharp : Sharp (focus f j p) P := by
  let F : Hy Focus := focus f j p
  have n : Ultra.Near (𝓝 1) (F.co F.center) := m.near j hj
  have x := hj.mono fun v => v.1
  have d : Ev (DifferentiableAt ℝ F.field F.j.x) := by
    filter_upwards [m.diff, hj] with i a b
    exact a j b
  refine ⟨?_, n, r.atlas.norm j x p, m.beacon.policy, hj, ?_, ?_, ?_, r.small, r.tiny, r.pos⟩
  · have v := n.ev (eventually_eventually_nhds.mpr (valid_eventually r.disp))
    filter_upwards [hp, x, d, v] with i hi a b c
    have t := (F.params_diff r.atlas a b).1
    exact ⟨hi, t, t.snd.fst.continuousAt.eventually c⟩
  · intro a w g
    exact Focus.param_cost (F := F) (P := P) r.atlas x (m.beacon.policy.margin j hj) d
      (m.beacon.stitch j hj).deriv g
  · filter_upwards [m.beacon.agree, hj] with i h a
    exact h j a p
  · filter_upwards [m.beacon.root, hj] with i h a
    exact h j a

lemma matched :
    Ev (B.atSite j p = (focus f j p).val symK ∧
      blow (P.q j.s) (B.symb j) (j.x, p) =
        (focus f j p).deriv symK ((focus f j p).w P)) := by
  filter_upwards [(m.sharp r hj hp).good, m.symbol, hj, hp] with i h t a b
  exact focus_match P h (t j a p b)

end

/-- Beacon positivity implies principal-symbol positivity. -/
lemma polarity : Polarity B P where
  stitch := m.stitch
  deficit j hj p hp x := by
    have e := m.matched r hj hp
    refine .trans (.of_abs_le ?_) (((m.sharp r hj hp).reduction.deficit x).trans (.of_abs_le ?_))
    · filter_upwards [e] with i h
      rw [h.2]
      exact le_rfl
    · filter_upwards [e] with i h
      rw [h.1]; exact le_rfl
  mismatch j hj p hp x := by
    refine ((m.sharp r hj hp).mismatch x).trans (.of_abs_le ?_)
    filter_upwards [m.matched r hj hp] with i h
    rw [h.1]; exact le_rfl

end Match
end Transfer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Reed
