module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight -- internal
import Mathlib.Analysis.Calculus.MeanValue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Structural properties of Taylor coefficients

* Linearization: in particular, differentiating the Taylor forms.
* Symmetrization: the geometric nonlinearity depends only on the symmetric part,
  and is valued there.
* Scaling: quasilinearity by the length-unit homogeneity trick.
* Frozen interactions: symbols.

Cross-kernel algebra (especially subprincipal symmetry) in `TaylorSym`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open Extensions
open scoped Est

variable {R : Type} [RCLike R]

open ER _root_.Filter
open scoped Topology

/-- Short form of `DifferentiableAt.along_line`. -/
public lemma der_line {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {x : V}
    (h : DifferentiableAt ℝ f x) (v : V) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (fderiv ℝ f x v) 0 := /-impl-/
  h.along_line v

/-! ## Metric from a jet -/

public lemma unpack_ten (g : Jt ℝ) (d : Dr) : unpack (ten g d) = sym (mat g d) := /-impl-/ by
  funext i j; rw [ten, unpack_pack, sym]
  simp [half, div_eq_inv_mul]

public lemma met_eq (g : Jt ℝ) : met g = sym (mat g .val) := /-impl-/
  unpack_ten ..

public lemma met_symm (g : Jt ℝ) : (met g).Symm := /-impl-/ by rw [met_eq]; exact sym_swap _

public lemma met_base {g : Mat 4} (hg : g.Symm) : met (base g) = g := /-impl-/ by
  rw [met_eq, mat_base, sym_eq hg]

public lemma met_jet {g : X 4 → Mat 4} {x : X 4} (hg : (g x).Symm) (r : ℝ) :
    met (jet r g x) = g x := /-impl-/ by
  rw [met_eq, mat_jet_val, sym_eq hg]

public lemma atx_met {g : X 4 → Mat 4} {x : X 4} (h : (g x).Symm) :
    met (atx g x) = g x := /-impl-/
  met_jet h _

public lemma atx_nondeg {g : X 4 → Mat 4} {x : X 4} (h : (g x).IsMetric) :
    (met (atx g x)).det ≠ 0 := /-impl-/ by
  rw [atx_met h.symm]; exact h.det

public lemma det_base {g : Mat 4} (hg : g.IsMetric) : (met (base g)).det ≠ 0 := /-impl-/ by
  rw [met_base hg.symm]; exact hg.det

public lemma met_scale (r : ℝ) (g : Jt ℝ) : met (scale r g) = met g := /-impl-/ by
  rw [met_eq, mat_scale_val, met_eq]

public lemma met_linear : Linear ℝ met := /-impl-/ by
  simp only [show met = fun g => sym (mat g .val) from funext met_eq]
  exact sym_linear.comp (mat_linear _)

public lemma met_cont : Continuous met := /-impl-/
  (met_linear.mk' _).continuous_of_finiteDimensional

public lemma det_open {g : Jt ℝ} (hg : (met g).det ≠ 0) :
    ∀ᶠ y in 𝓝 g, (met y).det ≠ 0 := /-impl-/
  (Mat.continuous_det.comp met_cont).continuousAt.eventually_ne hg

/-! ## Linearization -/

public lemma gc_linear (bg : Jt ℝ) : Linear ℝ (gc bg) := /-impl-/ by
  unfold gc p1 p2
  simp only [unpack_ten]
  constructor
  · intro x y
    simp only [(mat_linear _).map_add, sym_linear.map_add, skew_linear.map_add,
      Pi.add_apply, Finset.sum_add_distrib, mul_add, neg_add]
    rw [sub_add_sub_comm, ← sym_linear.map_add]
    congr 2
    funext i j; exact add_add_add_comm ..
  · intro r x
    simp only [(mat_linear _).map_smul, sym_linear.map_smul, skew_linear.map_smul,
      Pi.smul_apply, ← Finset.smul_sum, mul_smul_comm, ← smul_neg, ← smul_add]
    rw [smul_sub, ← sym_linear.map_smul]; rfl

public lemma lin_eq (bg g u : Jt ℝ) : lin bg g u = dE g u + gc bg u := /-impl-/ by
  simp only [lin, l, dE, cx_real, smul_add, Finset.sum_add_distrib,
    ← (gc_linear _).map_smul, ← (gc_linear _).map_sum]
  congr 2
  exact Axes.expansion u

public lemma fderiv_E (g u : Jt ℝ) : fderiv ℝ E g u = dE g u := /-impl-/
  fderiv_eq_sum ..

-- begin internal

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → Mat 4} {x : X}

private lemma cx_smooth {k : ℕ∞} (h : CAt k f x) :
    CAt k (fun y => cx (R := R) (f y)) x :=
  h.clm ((cx_linear (R := R)).mk' _).toContinuousLinearMap

private lemma cx_pd {I : Type} [Axes X I] {i : I} {D : X → Mat 4}
    (h : PD i f x D) :
    PD i (fun y => cx (R := R) (f y)) x (fun y => cx (D y)) :=
  h.clm ((cx_linear (R := R)).mk' _).toContinuousLinearMap

end

-- Compatibility of a single coefficient under differentiation in a real slot.

private lemma weigh {x : R} {r n : ℝ} {A B : Mat 4} (h : n • B = A) :
    r • x • cx (R := R) A = n • (((r : R) * x) • cx (R := R) B) := by
  rw [← h, cx_linear.map_smul, smul_comm n, mul_smul, ofReal_smul]

attribute [local est] cx_smooth

-- end internal

section
variable {g : Jt ℝ} (hg : (met g).det ≠ 0)
include hg

public lemma fderiv_dE (u : Jt R) (h : Jt ℝ) :
    fderiv ℝ (fun y => dE y u) g h = (2 : ℝ) • quad g (cxj h) u := /-impl-/ by
  rw [fderiv_eq_sum, quad, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k : PD i (fun y => dE y u) g
      (fun y => ∑ j, u j • cx (pds [i, j] E y)) := by
    unfold dE
    refine PD.sum fun j _ => PD.const_smul (cx_pd ?_)
    exact PD.leaf ((E_smooth hg).pd j le_top)
  rw [k.eq, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact weigh (by rw [q, smul_smul]; norm_num)

public lemma dE_smooth (u : Jt R) : CAt ⊤ (Function.uncurry dE) (g, u) := /-impl-/ by
  unfold Function.uncurry dE
  est [d_smooth hg]

public lemma fderiv_lin (bg : Jt ℝ) (u : Jt R) (h : Jt ℝ) :
    fderiv ℝ (fun y => lin bg y u) g h = (2 : ℝ) • quad g (cxj h) u := /-impl-/ by
  simp only [lin, l, cx_linear.map_add, smul_add, Finset.sum_add_distrib]
  rw [fderiv_add_const]
  exact fderiv_dE hg u h

public lemma lin_snd_smooth (bg : Jt ℝ) (u : Jt R) :
    CAt ⊤ (Function.uncurry (lin bg)) (g, u) := /-impl-/ by
  unfold Function.uncurry lin
  est [l_snd_smooth hg bg]

public lemma fderiv_quad (u v : Jt R) (h : Jt ℝ) :
    fderiv ℝ (fun y => quad y u v) g h = (3 : ℝ) • cub g (cxj h) u v := /-impl-/ by
  rw [fderiv_eq_sum, cub, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have s : PD i (fun y => quad y u v) g
      (fun y => ∑ j, ∑ k, (u j * v k) • cx ((1/2 : ℝ) • pds [i, j, k] E y)) := by
    unfold quad q
    refine PD.sum fun j _ => PD.sum fun k _ => PD.const_smul (cx_pd (.const_smul ?_))
    exact PD.leaf ((E_smooth hg).pds [j, k] le_top)
  simp only [s.eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]
  exact weigh (by rw [t, smul_smul]; norm_num)

public lemma quad_smooth (u v : Jt R) :
    CAt ⊤ (fun y => quad y.1 y.2.1 y.2.2) (g, u, v) := /-impl-/ by
  unfold quad
  est [q_smooth hg]

public lemma cub_smooth (u v w : Jt R) :
    CAt ⊤ (fun y => cub y.1 y.2.1 y.2.2.1 y.2.2.2) (g, u, v, w) := /-impl-/ by
  unfold cub
  est [t_smooth hg]

public lemma quad_comm (u v : Jt R) : quad g u v = quad g v u := /-impl-/ by
  unfold quad q
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, pds_perm (.swap j i []) ((E_smooth hg).lower le_top)]

public lemma cub_left_comm (u v w : Jt R) : cub g u v w = cub g v u w := /-impl-/ by
  unfold cub t
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (u i), pds_perm (.swap j i [k]) ((E_smooth hg).lower le_top)]

public lemma cub_right_comm (u v w : Jt R) : cub g u v w = cub g u w v := /-impl-/ by
  unfold cub t
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm, pds_perm (.cons i (.swap k j [])) ((E_smooth hg).lower le_top)]

end

/-! ## Symmetrization

All jets are on raw matrices, even at degeneracy. Skew invariance passes
through differentiation, including where a derivative defaults to zero.
-/

section
variable (g : Jt ℝ)

public lemma sym_E : sym (E g) = E g := /-impl-/
  sym_eq fun i j => by
    simp only [E, Pi.smul_apply]
    rw [unpack_swap _ i j]

-- begin internal

private lemma sym_pds (w : List Slot) : sym (pds w E g) = pds w E g := by
  induction w generalizing g with
  | nil => exact sym_E g
  | cons i w ih =>
    rw [pds_cons]
    by_cases hd : DifferentiableAt ℝ (pds w E) g
    · let L := (sym_linear (R := ℝ)).mk' _ |>.toContinuousLinearMap
      change L _ = _
      rw [← pd_clm _ L hd]
      exact congrArg (fun f => pd i f g) (funext ih)
    · rw [pd, fderiv_zero_of_not_differentiableAt hd, zero_apply,
        sym_linear.map_zero]

private lemma pds_congr_sym (w : List Slot) (h : Jt ℝ) (he : symj g = symj h) :
    pds w E g = pds w E h := by
  have hp : Function.Periodic E (h-g) := by
    intro x
    have e : ten (x + (h-g)) = ten x := by
      funext d
      refine ext_ten fun i j => ?_
      rw [unpack_ten, unpack_ten, ← mat_symj, ← mat_symj,
        symj_linear.map_add, symj_linear.map_sub, he, sub_self, add_zero]
    unfold E inv met p1 p2
    rw [e]
  simpa using (hp.pds w g).symm

private def flip : Slot ≃ Slot := Equiv.prodCongr (.refl _) (Equiv.prodComm _ _)

private lemma sym_axis (i : Slot) :
    symj (axis (Jt ℝ) (flip i)) = symj (axis (Jt ℝ) i) := by
  have h (j : Slot) : axis (Jt ℝ) (flip i) j = axis (Jt ℝ) i (flip j) := by
    have e : j = flip i ↔ flip j = i := flip.apply_eq_iff_eq.symm
    simp only [axis_pi, Pi.single_apply, e]
  funext ⟨d, a, b⟩
  simp only [symj, sym, mat, h]
  rw [add_comm]; rfl

private lemma flip_pds (w : List Slot) (i : Slot) :
    pds (flip i :: w) E g = pds (i :: w) E g := by
  rw [pds_cons, pds_cons, pd, pd]
  by_cases h : DifferentiableAt ℝ (pds w E) g
  · rw [← (der_line h _).deriv, ← (der_line h _).deriv]
    congr 1
    funext r
    exact pds_congr_sym _ _ _ (by simp only [symj_linear.map_add, symj_linear.map_smul, sym_axis])
  · rw [fderiv_zero_of_not_differentiableAt h, zero_apply, zero_apply]

private lemma sum_symj {f : Slot → MX R} (u : Jt R)
    (hf : ∀ i, f (flip i) = f i) :
    (∑ i, symj u i • f i) = ∑ i, u i • f i := by
  have e := flip.sum_comp (fun i => u i • f i)
  simp only [hf] at e
  apply smul_right_injective (MX R) (two_ne_zero' R)
  dsimp only
  rw [Finset.smul_sum, two_smul]
  conv => rhs; rhs; rw [← e]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, show symj u i = (u i + u (flip i)) / 2 from rfl,
    mul_div_cancel₀ _ (two_ne_zero' R), add_smul]

-- end internal

public lemma sym_dE (u : Jt R) : sym (dE g u) = dE g u := /-impl-/ by
  have h (i : Slot) : sym (d g i) = d g i := sym_pds g [i]
  simp only [dE, sym_linear.map_sum, sym_linear.map_smul, sym_cx, h]

public lemma dE_symj (u : Jt R) : dE g (symj u) = dE g u := /-impl-/
  sum_symj u fun i => congrArg cx (flip_pds g [] i)

public lemma gc_symj (bg u : Jt ℝ) : gc bg (symj u) = sym (gc bg u) := /-impl-/ by
  unfold gc p1 p2
  simp only [unpack_ten, mat_symj, sym_sym, skew_sym, sym_linear.map_sub,
    sym_linear.map_sum, sym_skew]

public lemma Linear.ext_cxj {V : Type} [AddCommGroup V] [Module R V]
    {f g : Jt R → V} (hf : Linear R f) (hg : Linear R g)
    (h : ∀ v : Jt ℝ, f (cxj v) = g (cxj v)) (u : Jt R) :
    f u = g u := /-impl-/ by
  let a : Jt ℝ := fun i => RCLike.re (u i)
  let b : Jt ℝ := fun i => RCLike.im (u i)
  have e : u = cxj a + (RCLike.I : R) • cxj b := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, cxj, smul_eq_mul, a, b]
    rw [mul_comm, RCLike.re_add_im]
  rw [e, hf.map_add, hg.map_add, hf.map_smul, hg.map_smul, h, h]

public lemma symj_cxj (u : Jt ℝ) : symj (R := R) (cxj u) = cxj (symj u) := /-impl-/ by
  funext ⟨d, a, b⟩
  exact congrFun (congrFun (sym_cx (mat u d)) a) b

public lemma lin_symj (bg : Jt ℝ) (u : Jt R) :
    lin bg g (symj u) = sym (lin bg g u) := /-impl-/ by
  refine Linear.ext_cxj ((lin_linear _ _).comp symj_linear)
    (sym_linear.comp (lin_linear _ _)) (fun v => ?_) u
  rw [symj_cxj, lin_cxj, lin_cxj, sym_cx, lin_eq, lin_eq, sym_linear.map_add, sym_dE,
    dE_symj, gc_symj]

-- Quad and cubic see only symmetrized inputs by the first-input lemma
-- and permutation symmetry (at nondegeneracy).

public lemma sym_quad (u v : Jt R) : sym (quad g u v) = quad g u v := /-impl-/ by
  simp only [quad, sym_linear.map_sum, sym_linear.map_smul, sym_cx, q, sym_pds]

public lemma quad_symj₁ (u v : Jt R) : quad g (symj u) v = quad g u v := /-impl-/ by
  unfold quad
  simp only [mul_smul, ← Finset.smul_sum]
  exact sum_symj u (fun i => by simp only [q, flip_pds])

public lemma sym_cub (u v w : Jt R) : sym (cub g u v w) = cub g u v w := /-impl-/ by
  simp only [cub, sym_linear.map_sum, sym_linear.map_smul, sym_cx, t, sym_pds]

public lemma cub_symj₁ (u v w : Jt R) : cub g (symj u) v w = cub g u v w := /-impl-/ by
  unfold cub
  simp only [mul_smul, ← Finset.smul_sum]
  exact sum_symj u (fun i => by simp only [t, flip_pds])

end

/-! ## Scaling -/

-- E and gauge scale using graded polynomiality.

public lemma ten_scale (r : ℝ) (g : Jt ℝ) (d : Dr) :
    ten (scale r g) d = (r ^ d.word.length) • ten g d := /-impl-/ by
  apply ext_ten; intro i j
  change _ = (r ^ d.word.length) • unpack (ten g d) i j
  rw [unpack_ten, mat_scale, sym_linear.map_smul, unpack_ten]
  rfl

-- begin internal

private lemma scale_ten_rel (r : ℝ) (g : Jt ℝ) (d : Dr) (s : IdS) :
    (Weight.scaling r).rel d.word.length (fun _ => ten (scale r g) d s) (ten g d s) := by
  simp [Weight.scaling, ten_scale]

private lemma scale_inv_rel (r : ℝ) (g : Jt ℝ) (s : IdS) :
    (Weight.scaling r).rel 0 (fun _ => inv (scale r g) s) (inv g s) := by
  simp [Weight.scaling, inv, met_scale]

-- end internal

public lemma E_scale (r : ℝ) (g : Jt ℝ) : E (scale r g) = (r^2) • E g := /-impl-/ by
  let ri (g : Jt ℝ) := Raw.ric (inv g) (p1 g) (p2 g)
  let ei (g : Jt ℝ) := Raw.rev (ten g .val) (inv g) (ri g)
  let W := Weight.scaling r
  have hi := scale_inv_rel r g
  have hri := Raw.ric.polyrel W 0 1 _ _ hi
    (fun _ => p1 (scale r g)) (p1 g) (fun i => scale_ten_rel r g (.one i))
    (fun _ => p2 (scale r g)) (p2 g) (fun i j => scale_ten_rel r g (.two i j))
  have hei := Raw.rev.polyrel W 0 2 _ _ (scale_ten_rel r g .val) _ _ hi
    (fun _ => ri (scale r g)) (ri g) hri
  have h := Raw.raiseBoth.polyrel W 0 2 _ _ hi (fun _ => ei (scale r g)) (ei g) hei
  dsimp only [E]
  rw [met_scale, smul_comm (r^2)]
  congr 1; funext i j
  exact (h s(i, j)).1

public lemma gamma_scale (r : ℝ) (bg : Jt ℝ) : gamma (scale r bg) = r • gamma bg := /-impl-/ by
  have h := Raw.gamma.polyrel (Weight.scaling r) 0 1 _ _ (scale_inv_rel r bg)
    (fun _ => p1 (scale r bg)) (p1 bg) (fun i => scale_ten_rel r bg (.one i))
  funext k i j
  simpa [gamma, unpack] using (h k s(i, j)).1

public lemma gamma_zero : gamma 0 = 0 := /-impl-/ by
  simpa only [(scale_linear _).map_zero, zero_smul] using gamma_scale 0 0

public lemma gc_scale (r : ℝ) (bg u : Jt ℝ) :
    gc (scale r bg) (scale r u) = (r^2) • gc bg u := /-impl-/ by
  let hr (a b : ℝ) : (r • a) * (r • b) = (r^2) • (a*b) := by
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_two, mul_mul_mul_comm]
  dsimp only [gc, p1, p2]
  simp only [gamma_scale, unpack_ten, mat_scale, sym_linear.map_smul, Dr.word,
    List.length_cons, List.length_nil, Nat.reduceAdd, pow_one, Pi.smul_apply, ← Finset.smul_sum,
    hr, ← smul_neg, ← smul_add, skew_linear.map_smul]
  rw [smul_sub, ← sym_linear.map_smul]; rfl

-- Scale the Taylor coefficients by differentiating.

/-- Radial peeling for continuous functions of the scaling variable. -/
public lemma peel {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {a : V} {f : ℝ → V} (hf : Continuous f)
    (h : ∀ r : ℝ, r ^ n • f r = r^2 • a) :
    (∀ r, f r = r ^ (2-n) • a) ∧ (2 < n → a = 0) := /-impl-/ by
  let d := dense_compl_singleton (0 : ℝ)
  rcases le_or_gt n 2 with hn|hn
  · suffices e : f = fun r => r ^ (2-n) • a from ⟨congrFun e, fun he => (he.not_ge hn).elim⟩
    refine Continuous.ext_on d hf (by fun_prop) (fun r hr => ?_)
    apply smul_right_injective V (pow_ne_zero n (show r ≠ 0 from hr))
    dsimp only
    rw [h, smul_smul, ← pow_add, Nat.add_sub_of_le hn]
  · have e : (fun r => r ^ (n-2) • f r) = fun _ => a := by
      refine Continuous.ext_on d (by fun_prop) continuous_const (fun r hr => ?_)
      apply smul_right_injective V (pow_ne_zero 2 (show r ≠ 0 from hr))
      dsimp only
      rw [smul_smul, ← pow_add, Nat.add_sub_of_le hn.le, h]
    have ha : a = 0 := by simpa [zero_pow (show n-2 ≠ 0 by omega)] using congrFun e.symm 0
    subst a
    refine ⟨?_, fun _ => rfl⟩
    simp only [smul_zero] at h ⊢
    exact congrFun (Continuous.ext_on d hf continuous_const (fun r hr =>
      (smul_eq_zero_iff_right (pow_ne_zero n (show r ≠ 0 from hr))).mp (h r)))

public lemma scale_cont (g : Jt R) : Continuous (fun r => scale r g) := /-impl-/ by
  unfold scale
  fun_prop

-- begin internal

private lemma gc_raw (r : ℝ) (bg : Jt ℝ) (i : Slot) :
    r ^ deg i • gc (scale r bg) (axis (Jt ℝ) i) = r^2 • gc bg (axis (Jt ℝ) i) := by
  rw [← (gc_linear _).map_smul, ← scale_axis, gc_scale]

private lemma gc_coeff (r : ℝ) (bg : Jt ℝ) (i : Slot) :
    gc (scale r bg) (axis (Jt ℝ) i) = r ^ (2 - deg i) • gc bg (axis (Jt ℝ) i) := by
  have cont : Continuous (fun t => gc (scale t bg) (axis (Jt ℝ) i)) := by
    unfold gc sym
    simp only [gamma_scale]
    fun_prop
  exact (peel cont (fun t => gc_raw t bg i)).1 r

private lemma pds_diff {g : Jt ℝ} (hg : (met g).det ≠ 0) (w : List Slot) :
    DifferentiableAt ℝ (pds w E) g :=
  ((E_smooth hg).pds (l := ⊤) w le_top).diff le_top

private lemma pds_scale_raw {g : Jt ℝ} (hg : (met g).det ≠ 0)
    (w : List Slot) (r : ℝ) :
    r ^ (w.map deg).sum • pds w E (scale r g) = r^2 • pds w E g := by
  induction w generalizing g with
  | nil => simpa using E_scale r g
  | cons i w ih =>
    let L := (scale_linear (R := ℝ) r).mk' _ |>.toContinuousLinearMap
    have hg' : (met (scale r g)).det ≠ 0 := by rwa [met_scale]
    have hd := ((pds_diff hg' w).hasFDerivAt.comp g L.hasFDerivAt).const_smul
      (r ^ (w.map deg).sum)
    have e := hd.unique (((pds_diff hg w).hasFDerivAt.const_smul (r^2)).congr_of_eventuallyEq
      ((det_open hg).mono fun _ h => ih h))
    have he := DFunLike.congr_fun e (axis (Jt ℝ) i)
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      show L (axis (Jt ℝ) i) = _ from scale_axis r i, map_smul, smul_smul, ← pow_add] at he
    rw [List.map_cons, List.sum_cons, add_comm (deg i)]
    exact he

-- end internal

section
variable {g : Jt ℝ} (hg : (met g).det ≠ 0)
include hg

-- begin internal

private lemma pds_scale (w : List Slot) (n : ℕ) (hn : (w.map deg).sum = n) :
    (∀ r, pds w E (scale r g) = r ^ (2-n) • pds w E g) ∧
      (2 < n → pds w E g = 0) := by
  subst n
  refine peel (f := fun r => pds w E (scale r g)) ?_ (pds_scale_raw hg w)
  refine continuous_iff_continuousAt.mpr fun r => ?_
  exact (pds_diff (g := scale r g) (by rwa [met_scale]) w).continuousAt.comp
    (f := fun t => scale t g) (scale_cont _).continuousAt

private lemma pds_top (w : List Slot) (hn : (w.map deg).sum = 2) :
    pds w E g = pds w E (base (met g)) := by
  have h := ((pds_scale hg w 2 hn).1 0).symm
  rw [Nat.sub_self, pow_zero, one_smul] at h
  refine h.trans (pds_congr_sym _ _ _ ?_)
  rw [scale_zero, symj_base, symj_base, met_eq, sym_sym]

-- end internal

public lemma d_scale (r : ℝ) (i : Slot) :
    d (scale r g) i = r ^ (2 - deg i) • d g i := /-impl-/
  (pds_scale hg [i] (deg i) (by simp)).1 r

public lemma l_scale (r : ℝ) (bg : Jt ℝ) (i : Slot) :
    l (scale r bg) (scale r g) i = r ^ (2 - deg i) • l bg g i := /-impl-/ by
  rw [l, l, smul_add, d_scale hg, gc_coeff]

public lemma q_scale (r : ℝ) (i j : Slot) :
    q (scale r g) i j = r ^ (2 - (deg i + deg j)) • q g i j := /-impl-/ by
  rw [q, q, (pds_scale hg [i, j] (deg i + deg j) (by simp)).1]
  exact smul_comm ..

public lemma t_scale (r : ℝ) (i j k : Slot) :
    t (scale r g) i j k = r ^ (2 - (deg i + deg j + deg k)) • t g i j k := /-impl-/ by
  rw [t, t, (pds_scale hg [i, j, k] (deg i + deg j + deg k) (by simp [add_assoc])).1]
  exact smul_comm ..

public lemma q_zero {i j : Slot} (h : 2 < deg i + deg j) : q g i j = 0 := /-impl-/ by
  rw [q, (pds_scale hg [i, j] (deg i + deg j) (by simp)).2 h, smul_zero]

public lemma t_zero {i j k : Slot} (h : 2 < deg i + deg j + deg k) : t g i j k = 0 := /-impl-/ by
  rw [t, (pds_scale hg [i, j, k] (deg i + deg j + deg k) (by simp [add_assoc])).2 h, smul_zero]

public lemma d_top {i : Slot} (h : deg i = 2) : d g i = d (base (met g)) i := /-impl-/
  pds_top hg [i] (by simpa)

public lemma l_top (bg : Jt ℝ) {i : Slot} (h : deg i = 2) :
    l bg g i = l 0 (base (met g)) i := /-impl-/ by
  rw [l, l, d_top hg h]
  have e : gamma (scale 0 bg) = gamma 0 := by rw [gamma_scale, gamma_zero, zero_smul]
  have k := (gc_coeff 0 bg i).symm
  rw [h, Nat.sub_self, pow_zero, one_smul] at k
  rw [k, gc, e]; rfl

public lemma q_top {i j : Slot} (h : deg i + deg j = 2) :
    q g i j = q (base (met g)) i j := /-impl-/ by
  rw [q, q, pds_top hg [i, j] (by simpa using h)]

public lemma t_top {i j k : Slot} (h : deg i + deg j + deg k = 2) :
    t g i j k = t (base (met g)) i j k := /-impl-/ by
  rw [t, t, pds_top hg [i, j, k] (by simpa [add_assoc] using h)]

-- Reassemble Taylor forms.

-- begin internal

omit hg in
private lemma act_scale (a : R) (n : ℕ) (r : ℝ) (A B : Mat 4)
    (he : A = r ^ (2-n) • B) (hv : 2 < n → B = 0) :
    (r^n • a) • cx (R := R) A = r^2 • (a • cx (R := R) B) := by
  rw [he, cx_linear.map_smul, smul_assoc, smul_comm a, smul_smul]
  rcases le_or_gt n 2 with h | h
  · rw [← pow_add, Nat.add_sub_of_le h]
  · rw [hv h, cx_linear.map_zero, smul_zero, smul_zero, smul_zero]

omit hg in
private lemma scale_mul (a b : R) (r : ℝ) (m n : ℕ) :
    (r^m • a) * (r^n • b) = r^(m+n) • (a*b) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]

-- end internal

public lemma dE_scale (r : ℝ) (u : Jt R) :
    dE (scale r g) (scale r u) = (r^2) • dE g u := /-impl-/ by
  unfold dE
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact act_scale _ _ _ _ _ (d_scale hg ..) (fun h => (h.not_ge (deg_le _)).elim)

public lemma lin_scale (r : ℝ) (bg : Jt ℝ) (u : Jt R) :
    lin (scale r bg) (scale r g) (scale r u) = (r^2) • lin bg g u := /-impl-/ by
  unfold lin
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact act_scale _ _ _ _ _ (l_scale hg ..) (fun h => (h.not_ge (deg_le _)).elim)

public lemma quad_scale (r : ℝ) (u v : Jt R) :
    quad (scale r g) (scale r u) (scale r v) = (r^2) • quad g u v := /-impl-/ by
  unfold quad
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [scale, scale_mul]
  exact act_scale _ _ _ _ _ (q_scale hg ..) (q_zero hg)

public lemma cub_scale (r : ℝ) (u v w : Jt R) :
    cub (scale r g) (scale r u) (scale r v) (scale r w) =
      (r^2) • cub g u v w := /-impl-/ by
  unfold cub
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [scale, scale_mul]
  exact act_scale _ _ _ _ _ (t_scale hg ..) (t_zero hg)

/-! ### Quasilinearity -/

omit hg in
public lemma jump {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {v : V} (h : ∀ r, HasDerivAt f v r) : f 1 - f 0 = v := /-impl-/ by
  have h' (r : ℝ) : HasDerivAt (fun s => f s - s • v) 0 r := by
    simpa [Pi.sub_def] using (h r).sub ((hasDerivAt_id' r).smul_const v)
  have e := is_const_of_deriv_eq_zero (fun r => (h' r).differentiableAt)
    (fun r => (h' r).deriv) 1 0
  simpa [sub_eq_iff_eq_add, add_comm] using e

public lemma quasilinear_slope {v : Jt ℝ} (hv : ∀ i, deg i ≤ 1 → v i = 0) :
    fderiv ℝ E g v = dE (base (met g)) v := /-impl-/ by
  rw [fderiv_E, dE, dE]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : deg i ≤ 1
  · simp [hv i hi]
  rw [d_top hg (by have := deg_le i; omega)]

/-- The nonlinearity is affine in the Hessian slots, with frozen slope. -/
public lemma quasilinear {h : Jt ℝ} (he : ∀ i, deg i ≤ 1 → g i = h i) :
    E g - E h = dE (base (met g)) (g-h) := /-impl-/ by
  let f (r : ℝ) := h + r • (g-h)
  have He (r) : HasDerivAt (E ∘ f) (dE (base (met g)) (g-h)) r := by
    have k : met (f r) = met g := by
      rw [met_eq, met_eq]; congr 1
      funext i j; simp [mat, f, he (.val, i, j) (zero_le_one)]
    have k' : (met (f r)).det ≠ 0 := by rwa [k]
    rw [← k, ← quasilinear_slope k' (v := g-h) (fun i hi => sub_eq_zero.mpr (he i hi))]
    exact ((E_smooth k').diff le_top).along_path (hasDerivAt_affine ..) rfl
  simpa [f] using jump He

/-- Difference in Hessian slots, expressed as a derivative. -/
public lemma quasilinear_fderiv {h : Jt ℝ} (he : ∀ i, deg i ≤ 1 → g i = h i) :
    E h - E g = fderiv ℝ E g (h-g) := /-impl-/ by
  rw [← neg_sub (E g), ← neg_sub g, map_neg, quasilinear hg he,
    quasilinear_slope hg (v := g-h) (fun i hi => sub_eq_zero.mpr (he i hi))]

end

/-! ## Frozen interactions -/

-- On the Hessian part, only the frozen principal symbol remains.

public lemma acc_eq_ite (ξ : X 4) (a : MX R) (i : Slot) :
    acc ξ a i = if deg i = 2 then expo ξ a i else 0 := /-impl-/ by
  rcases i with ⟨_ | _ | _, i, j⟩ <;> simp [deg, Dr.word, acc, expo]

-- begin internal

private lemma acc_frozen (ξ : X 4) (a : MX R) {A B : Slot → Mat 4}
    (eq : ∀ {i}, deg i = 2 → A i = B i) (zero : ∀ {i}, deg i ≠ 2 → B i = 0) :
    ∑ i, acc ξ a i • cx (R := R) (A i) = ∑ i, expo ξ a i • cx (R := R) (B i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [acc_eq_ite]; split
  · rw [eq ‹_›]
  · simp [zero ‹_›, cx_linear.map_zero]

-- end internal

section
variable {g : Mat 4} (hg : (met (base g)).det ≠ 0)
include hg

public lemma d_base_zero' {i : Slot} (h : deg i ≠ 2) : d (base g) i = 0 := /-impl-/ by
  have e : 2 - deg i ≠ 0 := by have := deg_le i; omega
  simpa [scale_base, zero_pow e] using d_scale hg 0 i

public lemma l_base_zero' {i : Slot} (h : deg i ≠ 2) : l 0 (base g) i = 0 := /-impl-/ by
  have e : 2 - deg i ≠ 0 := by have := deg_le i; omega
  simpa [scale_base, zero_pow e, (scale_linear _).map_zero] using l_scale hg 0 0 i

public lemma dE_base_acc (ξ : X 4) (a : MX R) :
    dE (base g) (acc ξ a) = -dsym g ξ a := /-impl-/ by
  rw [dsym, neg_neg]
  exact acc_frozen ξ a (fun _ => rfl) (d_base_zero' hg)

public lemma lin_base_acc (ξ : X 4) (a : MX R) :
    lin 0 (base g) (acc ξ a) = -lsym g ξ a := /-impl-/ by
  rw [lsym, neg_neg]
  exact acc_frozen ξ a (fun _ => rfl) (l_base_zero' hg)

end

section
variable {g : Jt ℝ} (hg : (met g).det ≠ 0)
include hg

public lemma dE_acc (ξ : X 4) (a : MX R) :
    dE g (acc ξ a) = -dsym (met g) ξ a := /-impl-/ by
  have hm : (met (base (met g))).det ≠ 0 := by rwa [met_base (met_symm _)]
  rw [dsym, neg_neg]
  exact acc_frozen ξ a (d_top hg) (d_base_zero' hm)

public lemma lin_acc (bg : Jt ℝ) (ξ : X 4) (a : MX R) :
    lin bg g (acc ξ a) = -lsym (met g) ξ a := /-impl-/ by
  have hm : (met (base (met g))).det ≠ 0 := by rwa [met_base (met_symm _)]
  rw [lsym, neg_neg]
  exact acc_frozen ξ a (l_top hg bg) (l_base_zero' hm)

end

/-! ### Oscillatory symbols

Symbols were defined using real exponential jets with a minus sign.
Here we evaluate on the genuine complex frequency jets.
-/

section
variable {g : Mat 4} (hg : g.IsMetric)
include hg

public lemma d_base_zero {i : Slot} (h : deg i ≠ 2) : d (base g) i = 0 := /-impl-/
  d_base_zero' (det_base hg) h

public lemma l_base_zero {i : Slot} (h : deg i ≠ 2) : l 0 (base g) i = 0 := /-impl-/
  l_base_zero' (det_base hg) h

public lemma q_base_zero {i j : Slot} (h : deg i + deg j ≠ 2) :
    q (base g) i j = 0 := /-impl-/ by
  rcases h.lt_or_gt with h | h
  · simpa [scale_base, zero_pow (Nat.sub_pos_of_lt h).ne'] using
      q_scale (det_base hg) 0 i j
  · exact q_zero (det_base hg) h

public lemma t_base_zero {i j k : Slot} (h : deg i + deg j + deg k ≠ 2) :
    t (base g) i j k = 0 := /-impl-/ by
  rcases h.lt_or_gt with h | h
  · simpa [scale_base, zero_pow (Nat.sub_pos_of_lt h).ne'] using
      t_scale (det_base hg) 0 i j k
  · exact t_zero (det_base hg) h

-- begin internal

omit hg in
private lemma phase_sq (n : ℕ) (z : ℂ) (a : Mat 4) (ha : n ≠ 2 → a = 0) :
    (Complex.I ^ n * z) • cx (R := ℂ) a = -(z • cx a) := by
  by_cases h : n = 2
  · rw [h, Complex.I_sq, neg_one_mul, neg_smul]
  · simp [ha h, cx_linear.map_zero]

omit hg in
private lemma phase_mul (n m : ℕ) (z w : ℂ) :
    Complex.I ^ n * z * (Complex.I ^ m * w) = Complex.I ^ (n+m) * (z*w) := by
  rw [pow_add, mul_mul_mul_comm]

-- end internal

variable (ξ : X 4) (a : MX ℂ) (η : X 4) (b : MX ℂ) (ζ : X 4) (c : MX ℂ)

public lemma dE_plane : dE (base g) (plane ξ a) = dsym g ξ a := /-impl-/ by
  simp only [dsym, dE, ← Finset.sum_neg_distrib, plane]
  exact Finset.sum_congr rfl fun _ _ =>
    phase_sq _ _ _ (d_base_zero hg)

public lemma lin_plane : lin 0 (base g) (plane ξ a) = lsym g ξ a := /-impl-/ by
  simp only [lsym, lin, ← Finset.sum_neg_distrib, plane]
  exact Finset.sum_congr rfl fun _ _ =>
    phase_sq _ _ _ (l_base_zero hg)

public lemma quad_plane : quad (base g) (plane ξ a) (plane η b) = qsym g ξ a η b := /-impl-/ by
  simp only [qsym, quad, ← Finset.sum_neg_distrib, plane, phase_mul]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => phase_sq _ _ _ (q_base_zero hg)

public lemma cub_plane :
    cub (base g) (plane ξ a) (plane η b) (plane ζ c) = tsym g ξ a η b ζ c := /-impl-/ by
  simp only [tsym, cub, ← Finset.sum_neg_distrib, plane, phase_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => phase_sq _ _ _ (t_base_zero hg)

end

/-! ### Homogeneity and regularity of symbols -/

section
variable {g : Mat 4} (hg : g.IsMetric)
    (r : ℝ) (ξ : X 4) (a : MX R) (η : X 4) (b : MX R) (ζ : X 4) (c : MX R)
include hg

public lemma dsym_smul :
    dsym g (r • ξ) a = (r^2) • dsym g ξ a := /-impl-/ by
  have h := dE_scale (det_base hg) r (expo ξ a)
  rw [scale_base] at h
  rw [dsym, expo_smul, h, dsym, smul_neg]

public lemma lsym_smul :
    lsym g (r • ξ) a = (r^2) • lsym g ξ a := /-impl-/ by
  have h := lin_scale (det_base hg) r 0 (expo ξ a)
  rw [(scale_linear _).map_zero, scale_base] at h
  rw [lsym, expo_smul, h, lsym, smul_neg]

public lemma qsym_smul :
    qsym g (r • ξ) a (r • η) b = (r^2) • qsym g ξ a η b := /-impl-/ by
  have h := quad_scale (det_base hg) r (expo ξ a) (expo η b)
  rw [scale_base] at h
  rw [qsym, expo_smul, expo_smul, h, qsym, smul_neg]

public lemma tsym_smul :
    tsym g (r • ξ) a (r • η) b (r • ζ) c = (r^2) • tsym g ξ a η b ζ c := /-impl-/ by
  have h := cub_scale (det_base hg) r (expo ξ a) (expo η b) (expo ζ c)
  rw [scale_base] at h
  rw [tsym, expo_smul, expo_smul, expo_smul, h, tsym, smul_neg]

public lemma qsym_comm : qsym g ξ a η b = qsym g η b ξ a := /-impl-/ by
  rw [qsym, qsym, quad_comm (det_base hg)]

end

-- begin internal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[local est]
private lemma base_smooth {f : V → Mat 4} {x : V} (h : CAt ⊤ f x) :
    CAt ⊤ (fun y => base (f y)) x :=
  h.clm ((base_linear (R := ℝ)).mk' _).toContinuousLinearMap

@[local est]
private lemma expo_smooth {ξ : V → X 4} {a : V → MX R} {x : V}
    (h : CAt ⊤ ξ x) (ha : CAt ⊤ a x) :
    CAt ⊤ (fun y => expo (ξ y) (a y)) x := by
  refine CAt.pi_iff.mpr ?_
  rintro ⟨_ | _ | _, i, j⟩ <;>
    simp only [expo, Dr.word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] <;> est

-- end internal

section
variable {g : Mat 4} (hg : (met (base g)).det ≠ 0)
    (ξ : X 4) (a : MX R) (η : X 4) (b : MX R)
include hg

public lemma dsym_smooth : CAt ⊤ (fun y => dsym y.1 y.2.1 y.2.2) (g, ξ, a) := /-impl-/ by
  unfold dsym dE
  est [d_smooth hg]

public lemma lsym_smooth : CAt ⊤ (fun y => lsym y.1 y.2.1 y.2.2) (g, ξ, a) := /-impl-/ by
  unfold lsym lin
  est [l_snd_smooth hg 0]

public lemma qsym_smooth :
    CAt ⊤ (fun y => qsym y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (g, ξ, a, η, b) := /-impl-/ by
  unfold qsym quad
  est [q_smooth hg]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay
