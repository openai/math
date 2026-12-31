module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Hamiltonian calculus

Elementary calculations in the right frame on the spatial sphere, and
the symplectic identities in the ambient presentation:

* `alt_taut`: `dtaut` is indeed the exterior derivative of `taut`.
* `pull_alt`, `dtaut_pull`: naturality, applicable once we show
  the tautological form is respected by a C¹ map (the ray flow).
* `dtaut_vector`, `Good.dtaut_field`: the Hamilton equations invariantly.
  Here one extends off unit radius, constant along position radials
  (kernel of `dtaut`).
* `Good.velocity`, `Good.gradQ_symbol` together give the coordinate expression,
  also useful for estimates.

This is the phase-space geometry behind fixed-section delay and symplectic
return calculations (ADS ysetup, among others).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith TangentTactic

open _root_.Set _root_.Filter Matrix
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Exterior derivative identities -/

section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E}

/-- Exterior derivative of a one-form (as a bilinear form). -/
def alt (a : E → E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ a x - (fderiv ℝ a x).flip

lemma alt_apply (a : E → E →L[ℝ] ℝ) (x v w : E) :
    alt a x v w = fderiv ℝ a x v w - fderiv ℝ a x w v := rfl

open Asymptotics

/-- Differentiate a product at vanishing of one factor. -/
private lemma bilinear_variation {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {f' : E →L[ℝ] F}
    (hf : HasFDerivAt f f' x) (hg : ContinuousAt g x) :
    HasFDerivAt (fun y => B (f y - f x) (g y)) ((B.flip (g x)).comp f') x := by
  have hr : HasFDerivAt (fun y => B (f y - f x) (g y - g x)) (0 : E →L[ℝ] H) x := by
    rw [hasFDerivAt_iff_isLittleO]
    simp only [sub_self, map_zero, _root_.zero_apply, sub_zero]
    refine B.isBoundedBilinearMap.isBigO_comp.trans_isLittleO (.of_norm_right ?_)
    have h : (fun y => g y - g x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff _).mpr (tendsto_sub_nhds_zero_iff.mpr hg)
    simpa only [mul_one] using hf.isBigO_sub.norm_norm.mul_isLittleO h.norm_left
  have hd := (B.flip (g x)).hasFDerivAt.comp x (hf.sub_const (f x))
  rw [← zero_add ((B.flip (g x)).comp f')]
  refine (hr.add hd).congr_of_eventuallyEq (.of_forall fun y => ?_)
  rw [Pi.add_apply, Function.comp_apply, ContinuousLinearMap.flip_apply, map_sub (B _),
    sub_add_cancel]

/-- Naturality for a pullback by a merely C¹ map, assuming both forms differentiable.
Subtract the constant target form at the point: pulling it back is the derivative of
a function, while pulling back the remainder is differentiable despite the continuous
Jacobian factor. Then use symmetry of second derivatives. -/
lemma pull_alt {f : E → F} {a : F → F →L[ℝ] ℝ} {b : E → E →L[ℝ] ℝ}
    (hf : ContDiffAt ℝ 1 f x)
    (ha : DifferentiableAt ℝ a (f x))
    (hb : DifferentiableAt ℝ b x)
    (he : ∀ᶠ y in 𝓝 x, ∀ w : E, a (f y) (fderiv ℝ f y w) = b y w)
    (v w : E) :
    alt a (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = alt b x v w := by
  have hd := hb.hasFDerivAt.sub (bilinear_variation (ContinuousLinearMap.compL ℝ E F ℝ)
    (ha.hasFDerivAt.comp x (hf.differentiableAt one_ne_zero).hasFDerivAt)
    (hf.continuousAt_fderiv one_ne_zero))
  have hsym := second_derivative_symmetric_of_eventually_of_real (f := a (f x) ∘ f) ?_ hd v w
  · rw [alt_apply, alt_apply]
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at hsym
    rarith [hsym]
  filter_upwards [he, hf.eventually (by simp)] with y e h
  convert (a (f x)).hasFDerivAt.comp y (h.differentiableAt one_ne_zero).hasFDerivAt using 1
  refine ContinuousLinearMap.ext fun w => ?_
  change b y w - (a (f y) (fderiv ℝ f y w) - _) = _
  rw [e, sub_sub_cancel]
  rfl

end

/-! ## Frame and coframe -/

section Frame

variable {q : V 4}

lemma dot_ne (hq : q ≠ 0) : q ⬝ᵥ q ≠ 0 := by
  rw [← rad_sq]
  exact (sq_pos_of_pos (rad_pos_iff.mpr hq)).ne'

private def ratio (q v : V 4) : V 4 :=
  (q ⬝ᵥ q)⁻¹ • mulQ v (conjQ q)

private lemma mul_ratio (hq : q ≠ 0) (v : V 4) :
    mulQ (ratio q v) q = v := by
  have h (r : ℝ) : packQ 0 r = r • oneQ := by rw [oneQ, ← packQ_smul, smul_zero, mul_one]
  rw [ratio, smul_mulQ, mulQ_assoc, conj_mulQ, h, mulQ_smul, mulQ_one,
    inv_smul_smul₀ (dot_ne hq)]

private lemma im_ratio (v : V 4) : imQ (ratio q v) = coframe q v := rfl

private lemma ratio_mul (hq : q ≠ 0) (v : V 4) : ratio q (mulQ v q) = v := by
  have hs : Function.Surjective (rightQ q) := fun w => ⟨_, mul_ratio hq w⟩
  exact (rightQ q).injective_iff_surjective.mpr hs (mul_ratio hq _)

lemma coframe_mul (hq : q ≠ 0) (v : V 4) : coframe q (mulQ v q) = imQ v := by
  rw [← im_ratio, ratio_mul hq]

lemma coframe_frame (hq : q ≠ 0) (v : V 3) : coframe q (frame q v) = v := by
  rw [frame, coframe_mul hq, imQ_packQ]

lemma frame_split (hq : q ≠ 0) (v : V 4) :
    frame q (coframe q v) + ((q ⬝ᵥ q)⁻¹ * (v ⬝ᵥ q)) • q = v := by
  let c := (q ⬝ᵥ q)⁻¹ * (v ⬝ᵥ q)
  have hr : reQ (ratio q v) = c := by rw [ratio, reQ_smul, re_mulQ_conj]
  have h : packQ (coframe q v) 0 + c • oneQ = ratio q v := by
    rw [oneQ, ← packQ_smul, ← packQ_add, zero_add, smul_zero, add_zero, mul_one,
      ← hr, ← im_ratio, packQ_imQ_reQ]
  have e := mul_ratio hq v
  rw [← h, add_mulQ, smul_mulQ, one_mulQ] at e
  exact e

lemma frame_coframe (hq : q ≠ 0) {v : V 4} (hv : v ⬝ᵥ q = 0) :
    frame q (coframe q v) = v := by
  simpa only [hv, mul_zero, zero_smul, add_zero] using frame_split hq v

lemma dot_frame (q : V 4) (v : V 3) : frame q v ⬝ᵥ q = 0 := by
  conv => lhs; rhs; rw [← one_mulQ q]
  rw [frame, dot_mulQ_right, oneQ, dot_packQ, dotProduct_zero, zero_mul, add_zero, zero_mul]

lemma frame_add (q : V 4) (u v : V 3) : frame q (u+v) = frame q u + frame q v := by
  rw [frame, frame, frame, ← add_mulQ, ← packQ_add, add_zero]

lemma frame_smul (q : V 4) (c : ℝ) (u : V 3) : frame q (c • u) = c • frame q u := by
  rw [frame, frame, ← smul_mulQ, ← packQ_smul, mul_zero]

lemma frame_zero (q : V 4) : frame q 0 = 0 := by
  simpa only [zero_smul] using frame_smul q 0 0

lemma smul_frame (c : ℝ) (q : V 4) (v : V 3) : frame (c • q) v = c • frame q v :=
  mulQ_smul ..

lemma coframe_self (hq : q ≠ 0) : coframe q q = 0 := by
  simpa only [one_mulQ, show imQ oneQ = 0 from imQ_packQ ..] using coframe_mul hq oneQ

lemma coframe_add (q u v : V 4) : coframe q (u + v) = coframe q u + coframe q v := by
  rw [coframe, add_mulQ, imQ_add, smul_add, coframe, coframe]

lemma coframe_smul (q : V 4) (c : ℝ) (u : V 4) : coframe q (c • u) = c • coframe q u := by
  rw [coframe, smul_mulQ, imQ_smul, smul_comm, coframe]

lemma coframe_zero (q : V 4) : coframe q 0 = 0 := by
  simpa only [zero_smul] using coframe_smul q 0 0

lemma coframe_scale (hq : q ≠ 0) {c : ℝ} (hc : c ≠ 0) (v : V 4) :
    coframe (c • q) (c • v) = coframe q v := by
  nth_rw 1 [← mul_ratio hq v]
  rw [← mulQ_smul, coframe_mul (smul_ne_zero hc hq), im_ratio]

end Frame

/-! ## Regularity -/

lemma mulQ_bilin : IsBoundedBilinearMap ℝ (Function.uncurry mulQ) :=
  isBoundedBilinearMap_of_linear (LinearMap.mk₂ ℝ mulQ
    add_mulQ (fun _ _ _ => smul_mulQ ..) mulQ_add (fun _ _ _ => mulQ_smul ..))

lemma frame_bilin : IsBoundedBilinearMap ℝ (Function.uncurry frame) :=
  isBoundedBilinearMap_of_linear (LinearMap.mk₂ ℝ frame
    (fun _ _ _ => mulQ_add ..) smul_frame frame_add (fun c q v => frame_smul q c v))

lemma cross_bilin : IsBoundedBilinearMap ℝ (Function.uncurry (cross3 : V 3 → V 3 → V 3)) :=
  isBoundedBilinearMap_of_linear (LinearMap.mk₂ ℝ cross3
    add_cross3 (fun _ _ _ => smul_cross3 ..) cross3_add (fun _ _ _ => cross3_smul ..))

def imL : V 4 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap {
  toFun := imQ
  map_add' := imQ_add
  map_smul' := fun _ _ => imQ_smul ..
}

def packL : V 3 × ℝ →L[ℝ] V 4 := LinearMap.toContinuousLinearMap {
  toFun := Function.uncurry packQ
  map_add' := fun _ _ => packQ_add ..
  map_smul' := fun _ _ => packQ_smul ..
}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞ω}

lemma cd_coframe {q v : E → V 4} (hq : ContDiffAt ℝ k q x) (hv : ContDiffAt ℝ k v x)
    (hne : q x ≠ 0) :
    ContDiffAt ℝ k (fun y => coframe (q y) (v y)) x := by
  have hc : ContDiffAt ℝ k (fun y => conjQ (q y)) x :=
    hq.continuousLinearMap_comp conjQL.toContinuousLinearMap
  exact ((hq.dotProduct hq).inv (dot_ne hne)).smul
    ((mulQ_bilin.contDiffAt_comp hv hc).continuousLinearMap_comp imL)

lemma cd_unit {q : E → V 4} (hq : ContDiffAt ℝ k q x) (hne : q x ≠ 0) :
    ContDiffAt ℝ k (fun y => (unit (q y)).val) x :=
  ((contDiffAt_dir hne).comp x hq).congr_of_eventuallyEq
    ((hq.continuousAt.eventually_ne hne).mono fun _ h => unit_val h)

/-- Unit-radius representative. -/
def normalize (p : Space) := pack (unpack p)

lemma cd_normalize {p : Space} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ k normalize p :=
  (cd_unit contDiffAt_fst hp).prodMk contDiffAt_snd

lemma coframe_dir {q : V 4} (hq : q ≠ 0) (v : V 4) :
    coframe (dir q) (fderiv ℝ dir q v) = coframe q v := by
  rw [fderiv_dir hq, dir, coframe_scale hq (inv_ne_zero (rad_eq_zero.not.mpr hq)),
      sub_eq_add_neg, ← neg_smul, coframe_add, coframe_smul, coframe_smul,
      coframe_self hq, smul_zero, smul_zero, add_zero]

lemma tan_normalize {p : Space} (hp : p.1 ≠ 0) (v : Space) :
    HasTan p v normalize (fderiv ℝ dir p.1 v.1, v.2) := by
  have h := ((HasTan.id p v).fst.comp (.of_diff (differentiableAt_dir hp))).prod (HasTan.id p v).snd
  have hd := (cd_normalize (k := 1) hp).differentiableAt one_ne_zero
  exact ⟨hd, tan_eq (.of_diff hd) h
    ((continuousAt_fst.eventually_ne hp).mono fun _ e => Prod.ext (unit_val e) rfl)⟩

lemma taut_normalize {p : Space} (hp : p.1 ≠ 0) (v : Space) :
    taut (normalize p) (fderiv ℝ normalize p v) = taut p v := by
  rw [(tan_normalize hp v).eq]
  change p.2 ⬝ᵥ coframe (unit p.1).1 (fderiv ℝ dir p.1 v.1) = _
  rw [unit_val hp, coframe_dir hp]; rfl

/-! ## Tautological form -/

lemma taut_add (p v w : Space) : taut p (v + w) = taut p v + taut p w := by
  rw [taut, Prod.fst_add, coframe_add, dotProduct_add]
  rfl

lemma taut_smul (p : Space) (c : ℝ) (v : Space) : taut p (c • v) = c * taut p v := by
  rw [taut, Prod.smul_fst, coframe_smul, dotProduct_smul]
  rfl

def tautL (p : Space) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := taut p
  map_add' := taut_add p
  map_smul' := taut_smul p
}

lemma tautL_apply (p v : Space) : tautL p v = taut p v := rfl

variable {p : Space}

lemma cd_taut (hp : p.1 ≠ 0) : ContDiffAt ℝ k tautL p := by
  have hu : IsOpen {p : Space | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  refine ContDiffOn.contDiffAt (contDiffOn_clm_apply.mpr ?_) (hu.mem_nhds hp)
  intro v y hy
  exact (contDiffAt_snd.dotProduct (cd_coframe contDiffAt_fst
      (contDiffAt_const (c := v.1)) hy)).contDiffWithinAt

lemma diff_taut (hp : p.1 ≠ 0) : DifferentiableAt ℝ tautL p :=
  (cd_taut (k := 1) hp).differentiableAt one_ne_zero

private lemma D_taut (hp : p.1 ≠ 0) (v w : Space) :
    fderiv ℝ tautL p v w =
      v.2 ⬝ᵥ coframe p.1 w.1 -
      p.2 ⬝ᵥ imQ (mulQ (ratio p.1 w.1) (ratio p.1 v.1)) := by
  -- Move w using the right frame (keep also its relative radial component).
  let b := ratio p.1 w.1
  have hm : HasTan p v (fun x => mulQ b x.1) (mulQ b v.1) :=
    (HasTan.id p v).fst.clm (leftQ b).toContinuousLinearMap
  have he := tan_eq
    ((HasTan.of_diff (diff_taut hp)).clm_apply (hm.prod (.const _ _ w.2)))
    ((HasTan.id p v).snd.dot (.const _ _ (imQ b)))
    ((continuousAt_fst.eventually_ne hp).mono fun y hy => by
      change y.2 ⬝ᵥ coframe y.1 (mulQ b y.1) = y.2 ⬝ᵥ imQ b
      rw [coframe_mul hy])
  change fderiv ℝ tautL p v (mulQ b p.1,w.2) + p.2 ⬝ᵥ coframe p.1 (mulQ b v.1) =
    v.2 ⬝ᵥ coframe p.1 w.1 + p.2 ⬝ᵥ 0 at he
  rw [mul_ratio hp, ← mul_ratio hp v.1, ← mulQ_assoc, coframe_mul hp,
    dotProduct_zero, add_zero] at he
  exact eq_sub_of_add_eq he

lemma fderiv_taut_vertical (hp : p.1 ≠ 0) (v : Space) {w : Space} (hw : w.1 = 0) :
    fderiv ℝ tautL p v w = 0 := by
  -- the evaluation is identically zero
  have he := tan_eq ((HasTan.of_diff (diff_taut hp)).clm_apply (.const p v w))
    (.const p v 0)
    (.of_forall fun y => by simp only [tautL_apply, taut, hw, coframe_zero, dotProduct_zero])
  rwa [map_zero, add_zero] at he

lemma alt_taut (hp : p.1 ≠ 0) (v w : Space) :
    alt tautL p v w = dtaut p v w := by
  rw [alt_apply, D_taut hp, D_taut hp, mulQ_im, mulQ_im, cross3_swap, dtaut]
  simp only [dotProduct_add, dotProduct_neg, im_ratio]
  rarith

lemma dtaut_swap (p v w : Space) : dtaut p v w = -dtaut p w v := by
  simp only [dtaut]
  rw [cross3_swap, dotProduct_neg]
  rarith

lemma dtaut_pull {f : Space → Space} (hf : ContDiffAt ℝ 1 f p)
    (hp : p.1 ≠ 0) (hq : (f p).1 ≠ 0)
    (he : ∀ᶠ y in 𝓝 p, ∀ w, taut (f y) (fderiv ℝ f y w) = taut y w)
    (v w : Space) :
    dtaut (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) = dtaut p v w := by
  rw [← alt_taut hp, ← alt_taut hq]
  exact pull_alt hf (diff_taut hq) (diff_taut hp) he v w

lemma dtaut_vertical (p v : Space) (z : V 3) :
    dtaut p (0,z) v = z ⬝ᵥ coframe p.1 v.1 := by
  have h : cross3 (0 : V 3) (coframe p.1 v.1) = 0 := by
    simpa only [zero_smul] using smul_cross3 0 (coframe p.1 v.1) 0
  simp only [dtaut, coframe_zero, h, dotProduct_zero, sub_zero, mul_zero, add_zero]

lemma eq_of_dot {a b : V 3} (h : ∀ z, a ⬝ᵥ z = b ⬝ᵥ z) : a = b := by
  funext i
  simpa only [dotProduct_single, mul_one] using h (Pi.single i 1)

/-- Nondegeneracy modulo position radius. -/
lemma dtaut_unique (hp : p.1 ≠ 0) {v w : Space}
    (hv : v.1 ⬝ᵥ p.1 = 0) (hw : w.1 ⬝ᵥ p.1 = 0)
    (he : ∀ z, dtaut p v z = dtaut p w z) : v = w := by
  have h : coframe p.1 v.1 = coframe p.1 w.1 := by
    apply eq_of_dot
    intro z
    rw [dotProduct_comm _ z, dotProduct_comm (coframe _ w.1), ← dtaut_vertical p v,
      ← dtaut_vertical p w, dtaut_swap _ _ v, he, ← dtaut_swap]
  refine Prod.ext ?_ (eq_of_dot (fun z => ?_))
  · rw [← frame_coframe hp hv, ← frame_coframe hp hw, h]
  · specialize he (frame p.1 z,0)
    simpa only [dtaut, h, coframe_frame hp, add_left_inj, sub_left_inj] using he

/-! ## Hamiltonian vector fields -/

variable (H : Space → ℝ)

private lemma coord_pair (f : V 3 → ℝ)
    (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) (v : V 3) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ v = f v :=
  congrFun (mulVec_of_cols (fun x (_ : Fin 1) => f x)
    (fun x y => funext fun _ => ha x y) (fun r x => funext fun _ => hs r x) v) 0

lemma dot_gradQ (p : Space) (v : V 3) :
    gradQ H p ⬝ᵥ v = fderiv ℝ H p (frame p.1 v, 0) := by
  refine coord_pair (fun v => fderiv ℝ H p (frame p.1 v, 0)) ?_ ?_ v
  · intro x y
    rw [← map_add, frame_add]; simp only [Prod.mk_add_mk, add_zero]
  · intro r x
    rw [← map_smul, frame_smul]; simp only [Prod.smul_mk, smul_zero]

lemma dot_gradP (p : Space) (v : V 3) :
    gradP H p ⬝ᵥ v = fderiv ℝ H p (0, v) := by
  refine coord_pair (fun v => fderiv ℝ H p (0, v)) ?_ ?_ v
  · intro x y
    rw [← map_add]; simp only [Prod.mk_add_mk, add_zero]
  · intro r x
    rw [← map_smul]; simp only [Prod.smul_mk, smul_zero]

lemma vector_radial (p : Space) : (vector H p).1 ⬝ᵥ p.1 = 0 := dot_frame ..

lemma dtaut_vector (hp : p.1 ≠ 0) (hr : fderiv ℝ H p (p.1,0) = 0) (v : Space) :
    dtaut p v (vector H p) = fderiv ℝ H p v := by
  simp only [dtaut, vector, coframe_frame hp]
  have ht : cross3 (gradP H p) p.2 ⬝ᵥ coframe p.1 v.1 =
     p.2 ⬝ᵥ cross3 (coframe p.1 v.1) (gradP H p) := by
    rw [dotProduct_comm, ← cross3_dot, dotProduct_comm]
  rw [sub_dotProduct, smul_dotProduct, ht, smul_eq_mul, dot_gradQ,
    dotProduct_comm v.2, dot_gradP]
  let c := (p.1 ⬝ᵥ p.1)⁻¹ * (v.1 ⬝ᵥ p.1)
  have eqn : (frame p.1 (coframe p.1 v.1), (0 : V 3)) + c • (p.1,0) + (0,v.2) = v := by
    simp only [c, Prod.smul_mk, Prod.mk_add_mk, frame_split hp, smul_zero, add_zero, zero_add,
      Prod.mk.eta]
  conv_rhs => rw [← eqn, map_add, map_add, map_smul, hr, smul_zero, add_zero]
  rarith

lemma taut_vector (hp : p.1 ≠ 0) :
    taut p (vector H p) = fderiv ℝ H p (0,p.2) := by
  simp only [taut, vector, coframe_frame hp]
  rw [dotProduct_comm, dot_gradP]

private lemma ray_tan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : HasTan (1 : ℝ) 1 (fun t => t • x) x := by
  tangent_deriv
  rw [one_smul, smul_zero, add_zero]

lemma euler_q (hd : DifferentiableAt ℝ H p)
    (he : ∀ r : ℝ, 0 < r → H (r • p.1, p.2) = H p) :
    fderiv ℝ H p (p.1,0) = 0 := by
  have ht := (ray_tan p.1).prod (.const _ _ p.2)
  have hf : HasTan ((1 : ℝ) • p.1, p.2) (p.1,0) H (fderiv ℝ H p (p.1,0)) := by
    rw [one_smul]; exact .of_diff hd
  exact tan_eq (ht.comp hf) (.const _ _ (H p)) (mem_of_superset (lt_mem_nhds zero_lt_one) he)

lemma euler_p (hd : DifferentiableAt ℝ H p)
    (he : ∀ r : ℝ, 0 < r → H (p.1, r • p.2) = r * H p) :
    fderiv ℝ H p (0,p.2) = H p := by
  have ht := (HasTan.const _ _ p.1).prod (ray_tan p.2)
  have hf : HasTan (p.1, (1 : ℝ) • p.2) (0,p.2) H (fderiv ℝ H p (0,p.2)) := by
    rw [one_smul]; exact .of_diff hd
  exact tan_eq (ht.comp hf) (ray_tan (H p)) (mem_of_superset (lt_mem_nhds zero_lt_one) he)

/-- Smooth algebraic part in `vector`, acting on a first derivative. -/
def velocityOf (p : Space) (L : Space →L[ℝ] ℝ) : Space :=
  let u := fun i => L (frame p.1 (Pi.single i 1), 0)
  let v := fun i => L (0, Pi.single i 1)
  (frame p.1 v, (2 : ℝ) • cross3 v p.2 - u)

lemma vector_eq (p : Space) : vector H p = velocityOf p (fderiv ℝ H p) := rfl

lemma cd_velocityOf {P : E → Space} {L : E → Space →L[ℝ] ℝ}
    (hP : ContDiffAt ℝ k P x) (hL : ContDiffAt ℝ k L x) :
    ContDiffAt ℝ k (fun y => velocityOf (P y) (L y)) x := by
  have hu : ContDiffAt ℝ k (fun y i => L y (frame (P y).1 (Pi.single i 1), 0)) x :=
    contDiffAt_pi.mpr fun _ => hL.clm_apply
      ((frame_bilin.contDiffAt_comp hP.fst contDiffAt_const).prodMk contDiffAt_const)
  have hv : ContDiffAt ℝ k (fun y i => L y (0, Pi.single i 1)) x :=
    contDiffAt_pi.mpr fun _ => hL.clm_apply contDiffAt_const
  exact (frame_bilin.contDiffAt_comp hP.fst hv).prodMk
    (((contDiffAt_const (c := (2 : ℝ))).smul (cross_bilin.contDiffAt_comp hv hP.snd)).sub hu)

lemma cd_vector {J : E → Space → ℝ} {P : E → Space}
    (hJ : ContDiffAt ℝ (k+1) (Function.uncurry J) (x,P x)) (hP : ContDiffAt ℝ k P x) :
    ContDiffAt ℝ k (fun y => vector (J y) (P y)) x :=
  cd_velocityOf hP (hJ.fderiv hP le_rfl)

/-! ## The ray vector field -/

/-- Ambient ray Hamiltonian. -/
def symbol (g : Metric) (s : Sense) (t : ℝ) : Space → ℝ := Ham g s t ∘ unpack

variable {g : Metric}

lemma symbol_eq (s : Sense) (t : ℝ) (p : Space) :
    symbol g s t p = s.val * hroot (lift g (t,p.1)) s p.2 := rfl

lemma field_eq (s : Sense) (t : ℝ) : field g s t = vector (symbol g s t) := rfl

lemma symbol_smul (s : Sense) (t : ℝ) (p : Space) {r : ℝ} (hr : 0 ≤ r) :
    symbol g s t (p.1, r • p.2) = r * symbol g s t p := by
  simp only [symbol_eq, hroot_smul _ _ hr]
  rw [mul_left_comm]

lemma unit_smul {r : ℝ} (hr : 0 < r) (q : V 4) : unit (r • q) = unit q := by
  by_cases hq : q = 0
  · rw [hq, smul_zero]
  refine Subtype.ext ?_
  rw [unit_val (smul_ne_zero hr.ne' hq), unit_val hq, dir_smul hr]

lemma unpack_smul {r : ℝ} (hr : 0 < r) (p : Space) :
    unpack (r • p.1,p.2) = unpack p :=
  Prod.ext (unit_smul hr _) rfl

lemma cd_symbol {m : E → Metric} {T : E → ℝ} {P : E → Space} (s : Sense)
    (hP : ContDiffAt ℝ k P x)
    (hG : ContDiffAt ℝ k (fun y => lift (m y) (T y,(P y).1)) x)
    (hr : RootOpen (lift (m x) (T x,(P x).1))) (hp : (P x).2 ≠ 0) :
    ContDiffAt ℝ k (fun y => symbol (m y) s (T y) (P y)) x :=
  (hr.cd_signed s hp).comp (f := fun y => (lift (m y) (T y,(P y).1), (P y).2))
    x (hG.prodMk hP.snd)

namespace Good

variable (h : Good g) (s : Sense) (t : ℝ)
include h

lemma reg_lift (x : ℝ × V 4) : RootReg (lift g x) := h.reg _

lemma cd_symbol_at {T : E → ℝ} {P : E → Space}
    (hT : ContDiffAt ℝ 2 T x) (hP : ContDiffAt ℝ 2 P x) (hp : P x ∈ valid) :
    ContDiffAt ℝ 2 (fun y => symbol g s (T y) (P y)) x :=
  cd_symbol s hP ((h.cd _ hp.1).comp x (hT.prodMk hP.fst)) (h.reg_lift _).base hp.2

lemma diff_symbol (hp : p ∈ valid) : DifferentiableAt ℝ (symbol g s t) p :=
  (h.cd_symbol_at s contDiffAt_const contDiffAt_id hp).differentiableAt (by decide)

lemma taut_field (hp : p ∈ valid) :
    taut p (field g s t p) = symbol g s t p := by
  rw [field_eq, taut_vector _ hp.1]
  exact euler_p _ (h.diff_symbol s t hp) (fun _ hr => symbol_smul s t p hr.le)

lemma dtaut_field (hp : p ∈ valid) (v : Space) :
    dtaut p v (field g s t p) = fderiv ℝ (symbol g s t) p v := by
  rw [field_eq, dtaut_vector _ hp.1]
  exact euler_q _ (h.diff_symbol s t hp) fun _ hr => congrArg (Ham g s t) (unpack_smul hr p)

lemma cd_field (hp : p ∈ valid) :
    ContDiffAt ℝ 1 (Function.uncurry (field g s)) (t,p) :=
  cd_vector (J := fun x : ℝ × Space => symbol g s x.1)
    (h.cd_symbol_at s contDiffAt_fst.fst contDiffAt_snd hp) contDiffAt_snd

lemma fderiv_symbol (hp : p ∈ valid) (v : Space) :
    fderiv ℝ (symbol g s t) p v =
      let G := lift g (t,p.1)
      v.2 ⬝ᵥ space (rootRay G s p.2) -
        readReal G s p.2 (fderiv ℝ (lift g) (t,p.1) (0,v.1)) := by
  have h1 := (h.cd (t,p.1) hp.1).differentiableAt (by decide)
  have h2 := (HasTan.const p v t).prod (.fst (.id p v))
  exact (tan_signed s (h2.comp (.of_diff h1)) (.snd (.id p v))
    (h.reg_lift _) hp.2 (fderiv_symm (.of_forall fun _ => (h.reg_lift _).symm) _)).eq

lemma velocity (hp : p ∈ valid) :
    gradP (symbol g s t) p = space (rootRay (lift g (t,p.1)) s p.2) := by
  apply eq_of_dot
  intro z
  rw [dot_gradP, h.fderiv_symbol s t hp]
  change z ⬝ᵥ _ - readReal _ _ _ (fderiv ℝ _ _ 0) = _
  rw [map_zero, readReal_zero, sub_zero, dotProduct_comm]

lemma field_velocity (hp : p ∈ valid) :
    (field g s t p).1 = frame p.1 (space (rootRay (lift g (t,p.1)) s p.2)) := by
  rw [← h.velocity s t hp]; rfl

lemma gradQ_symbol (hp : p ∈ valid) :
    gradQ (symbol g s t) p = fun i =>
      -readReal (lift g (t,p.1)) s p.2
        (fderiv ℝ (lift g) (t,p.1) (0,frame p.1 (Pi.single i 1))) := by
  funext i
  simp only [gradQ, h.fderiv_symbol s t hp, zero_dotProduct, zero_sub]

end Good

lemma readReal_smul (G : Mat 4 4) (s : Sense) (ξ : V 3) (J : Mat 4 4)
    {r : ℝ} (hr : 0 < r) :
    readReal G s (r • ξ) J = r * readReal G s ξ J := by
  simp only [readReal, rootVec_smul G s hr.le, mulVec_smul, smul_dotProduct,
    dotProduct_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (2:ℝ) r, mul_div_mul_left _ _ hr.ne', mul_div_assoc]

lemma readReal_neg (G : Mat 4 4) (s : Sense) (ξ : V 3) (J : Mat 4 4) :
    readReal G (-s) (-ξ) J = -readReal G s ξ J := by
  simp only [readReal, rootVec_neg, mulVec_neg, neg_dotProduct, dotProduct_neg,
    neg_neg, Pi.neg_apply, mul_neg, div_neg]

lemma Good.field_smul (h : Good g) (s : Sense) (t : ℝ) (hp : p ∈ valid)
    {r : ℝ} (hr : 0 < r) :
    field g s t (p.1, r • p.2) = ((field g s t p).1, r • (field g s t p).2) := by
  have hp' : (p.1, r • p.2) ∈ valid := ⟨hp.1, smul_ne_zero hr.ne' hp.2⟩
  have hq : gradQ (symbol g s t) (p.1, r • p.2) = r • gradQ (symbol g s t) p := by
    funext i
    simp only [h.gradQ_symbol s t hp', h.gradQ_symbol s t hp, Pi.smul_apply,
      smul_eq_mul, readReal_smul _ _ _ _ hr, mul_neg]
  simp only [field_eq, vector, h.velocity s t hp', h.velocity s t hp, hq, rootRay_smul _ _ hr]
  rw [cross3_smul, smul_comm, smul_sub]

lemma Good.field_neg (h : Good g) (s : Sense) (t : ℝ) (hp : p ∈ valid) :
    field g (-s) t (p.1, -p.2) = ((field g s t p).1, -(field g s t p).2) := by
  have hp' : (p.1, -p.2) ∈ valid := ⟨hp.1, neg_ne_zero.mpr hp.2⟩
  have hq : gradQ (symbol g (-s) t) (p.1, -p.2) = -gradQ (symbol g s t) p := by
    funext i
    simp only [h.gradQ_symbol (-s) t hp', h.gradQ_symbol s t hp, Pi.neg_apply, readReal_neg]
  simp only [field_eq, vector, h.velocity (-s) t hp', h.velocity s t hp, hq, rootRay_neg]
  rw [cross3_neg, smul_neg, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]

lemma field_empty (s : Sense) (t : ℝ) (hp : p ∈ valid) :
    field empty s t p = (frame p.1 (s.val • dir p.2),0) := by
  have hu : gradQ (symbol empty s t) p = 0 := by
    rw [empty_good.gradQ_symbol s t hp]
    funext i
    have hd : fderiv ℝ (lift empty) (t,p.1) = 0 := fderiv_const_apply ..
    rw [hd, _root_.zero_apply, readReal_zero, neg_zero, Pi.zero_apply]
  simp only [field_eq, vector, hu, sub_zero, empty_good.velocity s t hp,
    lift, empty, space_rootRay_eta, dir, smul_cross3, cross3_self, smul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray
