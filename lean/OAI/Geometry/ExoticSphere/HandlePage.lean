import Mathlib.Analysis.Real.Pi.Bounds
import OAI.Geometry.ExoticSphere.PantsEquiv

/-!
The handle page is a circle times a punctured torus. Two cuts of the torus into a pair of pants and
a band specify the attaching faces of the page times an interval.
-/

/-! ## Angular annulus arcs for cutting across the bar ends -/

namespace OAI.Geometry.ExoticSphere.Bars.Handle

open Set Function Metric Filter TopologicalSpace _root_.Topology _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Lattice.CollarWidth Real Manifold.Surface.Squaring Manifold.Surface.PolarCoordinates
  Manifold.TorusGluing
open scoped ContDiff
noncomputable section
variable {u : Circle}

def δ := thickness.width

lemma width_pos : 0 < δ := thickness.positive

lemma width_le : δ ≤ 1/8 := by
  have H := add_one_le_exp δ; unfold δ at *; rw [show exp thickness.width = 9/8 from breadth_eq] at H; linarith

def limit := π-δ

lemma two_lt_limit : 2 < limit := by unfold limit; linarith only [Real.pi_gt_three, width_le]

lemma limit_pos : 0 < limit := by linarith only [two_lt_limit]

lemma limit_lt_pi : limit < π := sub_lt_self π width_pos

def InPrincipalArc (u : Circle) := argument u ∈ Icc (-limit) limit

lemma arg_exp {x : ℝ} (h : x ∈ Icc (-limit) limit) : argument (Circle.exp x) = x :=
  Circle.arg_exp ((neg_lt_neg limit_lt_pi).trans_le h.1) (le_trans h.2 limit_lt_pi.le)

lemma exp_mem_principal (x : ℝ) (h : x ∈ Icc (-limit) limit) : InPrincipalArc (Circle.exp x) :=
  by rw [InPrincipalArc,arg_exp h]; exact h

lemma exists_angle (h : InPrincipalArc u) : ∃ x, x ∈ Icc (-limit) limit ∧ Circle.exp x = u :=
  ⟨argument u, h, Circle.exp_arg u⟩

def phase (x : ℝ) := -π - δ*x

def complementaryArc (x : ClosedBand) := Circle.exp (phase x)

lemma phase_left : phase (ClosedBand.left 0).1 = -limit := by
  rw [ClosedBand.left_val]; dsimp [phase, limit]; ring

lemma phase_right : phase (ClosedBand.right 0).1 = limit - 2*π := by
  rw [ClosedBand.right_val]; dsimp [phase, limit]; ring

lemma phase_bounds (x : ClosedBand) : limit-2*π ≤ phase x ∧ phase x ≤ -limit := by
  unfold phase limit; constructor <;> nlinarith only [x.2.1, x.2.2, width_pos]

lemma arc_add_two_pi (x : ClosedBand) : complementaryArc x = Circle.exp (phase x +2*π) :=
  (Circle.exp_add_two_pi _).symm

@[simp] lemma arc_left : complementaryArc (ClosedBand.left 0) = Circle.exp (-limit) := by
  rw [complementaryArc, phase_left]

@[simp] lemma arc_right : complementaryArc (ClosedBand.right 0) = Circle.exp limit := by
  rw [arc_add_two_pi, phase_right, sub_add_cancel]

lemma complementaryArc_injective : Injective complementaryArc := by
  intro x y k
  have h : phase x = phase y :=
    Circle.exp_injOn_Icc (a := limit-2*π) (b := -limit) (by linarith only [limit_pos])
    (phase_bounds x) (phase_bounds y) k
  apply Subtype.ext; exact mul_left_cancel₀ width_pos.ne' (by linarith only [show -π-δ*x.val = -π-δ*y.val from h])

lemma continuous_arc : Continuous complementaryArc := by unfold complementaryArc phase; fun_prop

lemma intersection_iff (y : ClosedBand) :
    InPrincipalArc (complementaryArc y) ↔ y = ClosedBand.left 0 ∨ y = ClosedBand.right 0 := by
  constructor
  · intro k; have H := phase_bounds y
    rcases lt_or_ge (-π) (phase y) with i|i
    · have e : argument (complementaryArc y) = phase y :=
        Circle.arg_exp i (le_trans H.2 (by linarith only [limit_pos, limit_lt_pi]))
      have t : phase y = -limit := le_antisymm H.2 (e ▸ k.1)
      exact Or.inl <| complementaryArc_injective (((congrArg Circle.exp t).trans arc_left.symm))
    rw [arc_add_two_pi] at k
    have e : argument (Circle.exp (phase y+2*π)) = phase y+2*π :=
      Circle.arg_exp (by linarith only [H.1, limit_pos, limit_lt_pi]) (by linarith only [i])
    have v : phase y+2*π = limit := le_antisymm (e ▸ k.2) (by linarith only [H.1])
    exact Or.inr <| complementaryArc_injective ((arc_add_two_pi y).trans ((congrArg Circle.exp v).trans arc_right.symm))
  rintro(rfl|rfl); rw [arc_left]; exact exp_mem_principal _ ⟨le_rfl,by linarith only [limit_pos]⟩
  rw [arc_right]; exact exp_mem_principal _ ⟨by linarith only [limit_pos], le_rfl⟩

lemma mem_complementaryArc (x : Circle) (h : ¬ InPrincipalArc x) : x ∈ range complementaryArc := by
  have k : argument x < -limit ∨ limit < argument x := Or.imp not_le.mp not_le.mp (not_and_or.mp h)
  have l (s : ℝ) (a : s ≤ -limit) (b : limit-2*π ≤ s) : Circle.exp s ∈ range complementaryArc := by
    let y := -(π+s)/δ
    have e : phase y = s := by unfold phase; dsimp only [y]; field_simp [width_pos.ne']; ring
    refine ⟨Subtype.mk y ?_, congrArg Circle.exp e⟩; unfold limit at a b; change -π-δ*y = s at e
    constructor <;> nlinarith only [a, b, width_pos, e]
  rcases k with h|h
  · exact Circle.exp_arg x ▸ l (Complex.arg (x : ℂ)) h.le (by
      change _ ≤ argument x; linarith only [show -π < argument x from Complex.neg_pi_lt_arg _, limit_lt_pi])
  have e : Circle.exp (argument x-2*π) = x := (Circle.exp_sub_two_pi _).trans (Circle.exp_arg _)
  exact e ▸ l (argument x-2*π)
    (by linarith only [show argument x ≤ π from Complex.arg_le_pi _, limit_lt_pi])
    (by linarith only [h])

-- Full paired legs height maps.
lemma arc_left_collar (x : Half) :
    complementaryArc (ClosedBand.left x) = Circle.exp (-limit-δ*x.val) := by
  change Circle.exp (-π-δ*(_-1 : ℝ)) = _; unfold limit; ring_nf

lemma arc_right_collar (x : Half) :
    complementaryArc (ClosedBand.right x) = Circle.exp (limit+δ*x.val) := by
  rw [arc_add_two_pi, phase, ClosedBand.right_apply]; unfold limit; ring_nf

lemma phase_local : realLine.LocalDiffeo circleStructure (fun x => Circle.exp (phase x)) := by
  rw [show (fun x : ℝ => Circle.exp (phase x)) = Circle.exp ∘ (fun x : ℝ => -δ*x + -π) from funext fun x => by simp only [comp_apply, phase]; ring_nf]
  exact SmoothStructure.LocalDiffeo.comp (Manifold.Gluing.affine (-δ) (-π)
      (neg_ne_zero.mpr width_pos.ne')).isLocalDiffeomorph isLocalDiffeomorph_circle_exp

end

end OAI.Geometry.ExoticSphere.Bars.Handle

/-!
## Handle-generation surface

Puncture the flat product torus at (1,1) (additive angles (0,0)).
-/

namespace OAI.Geometry.ExoticSphere.Bars.Handle

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Lattice.CollarWidth Real Manifold.Surface.Squaring Manifold.Surface.PolarCoordinates
  Manifold.TorusGluing
open scoped ContDiff
noncomputable section

def torusExp (x : ℂ) := (Circle.exp x.re, Circle.exp x.im)

private lemma re_im_local :
    planeStructure.LocalDiffeo (realLine.prod realLine) (fun x : ℂ => (x.re, x.im)) := by
  let e :
      Diffeomorph (modelWithCornersSelf ℝ ℂ) ((modelWithCornersSelf ℝ ℝ).prod
          (modelWithCornersSelf ℝ ℝ)) ℂ (ℝ × ℝ) ∞ := {
    toEquiv := Complex.equivRealProdCLM
    contMDiff_toFun := Complex.reCLM.contDiff.contMDiff.prodMk Complex.imCLM.contDiff.contMDiff
    contMDiff_invFun := by
      refine ContMDiff.comp (g := Complex.equivRealProdCLM.symm)
        (f := id) Complex.equivRealProdCLM.symm.contDiff.contMDiff ?_
      exact (contMDiff_prod_module_iff id).2 ⟨contMDiff_fst, contMDiff_snd⟩ }
  exact e.isLocalDiffeomorph

lemma torusExp_local : planeStructure.LocalDiffeo (circleStructure.prod circleStructure) torusExp :=
  SmoothStructure.LocalDiffeo.comp re_im_local (SmoothStructure.LocalDiffeo.prod
      isLocalDiffeomorph_circle_exp isLocalDiffeomorph_circle_exp)

lemma mem_angleRange {x : ℝ} (h : |x| ≤ 1) : x ∈ Icc (-limit) limit := by rcases abs_le.1 h with ⟨l,k⟩; constructor <;> linarith only [l,k,two_lt_limit]

lemma torusExp_injOn {x y : ℂ} (l : ‖x‖ ≤ 1) (k : ‖y‖ ≤ 1) (e : torusExp x = torusExp y) :
    x = y := by
  obtain ⟨a, b⟩ := Prod.mk.inj e
  apply Complex.ext
  · exact (arg_exp (mem_angleRange ((Complex.abs_re_le_norm x).trans l))).symm.trans <|
      (congrArg argument a).trans (arg_exp (mem_angleRange ((Complex.abs_re_le_norm y).trans k)))
  exact (arg_exp (mem_angleRange ((Complex.abs_im_le_norm x).trans l))).symm.trans <|
    (congrArg argument b).trans (arg_exp (mem_angleRange ((Complex.abs_im_le_norm y).trans k)))

abbrev scaleQuarter (x : ℂ) : ℂ := (1 / 4 : ℝ) • x

abbrev holeDisk := Lattice.CollarWidth.round (1/4) (by norm_num)

lemma norm_scaleQuarter_lt (x : openDisk chartRadius) : ‖scaleQuarter x‖ < 1/2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/4 : ℝ))]; linarith only [show ‖x.val‖ < 3/2 from mem_openDisk.mp x.2]

lemma scaleQuarter_local : IsLocalBiholomorph scaleQuarter := by
  rw [show scaleQuarter = holeDisk.affineEquiv 0 from funext fun x => (zero_add _).symm]; exact (holeDisk.affineEquiv 0).isLocalDiffeomorph

def holeChart : DiskChart (circleStructure.prod circleStructure) where
  collarWidth := thickness
  radius := chartRadius
  outerRadius_lt := diskWidth.breadth_lt
  map x := torusExp (scaleQuarter x)
  localDiffeomorph := SmoothStructure.LocalDiffeo.comp (fun x => isLocalDiffeomorphAt_real (localBiholomorph_comp (localBiholomorph_open_inclusion (openDisk chartRadius)) scaleQuarter_local x)) torusExp_local
  injective x y h := Subtype.ext ((smul_right_injective ℂ (show (1/4 : ℝ) ≠ 0 by norm_num))
    (torusExp_injOn (le_trans (norm_scaleQuarter_lt x).le (by norm_num)) (le_trans (norm_scaleQuarter_lt y).le (by norm_num)) h))

def puncturedTorus : Manifold.Surface.DiskFamily (circleStructure.prod circleStructure) Unit := {
  chart := fun _ => holeChart, pairwise_disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim }

abbrev surfaceBoundary := DiskFamily.boundaryCircles Unit

abbrev pageBoundary := smoothCircle.prod surfaceBoundary

abbrev Surface := puncturedTorus.complement

abbrev surfaceBody := puncturedTorus.collaredSurface

abbrev page := surfaceBody.prodLeft smoothCircle

abbrev pageParametrization : Parametrization pageBoundary Unit := Parametrization.meridian Unit

-- Direction of the annular cut. true=quarter turn(for opposite end).
variable (b : Bool)

def quarterTurn (b : Bool) : TorusMatrix := if b then ⟨0, -1, 1, 0, rfl⟩ else 1

def directionEquiv : torusAtlas.Diffeo torusAtlas := (quarterTurn b).diffeomorph

def inverseRotation (x : ℂ) := if b then -(Complex.I*x) else x

lemma inverseRotation_local : IsLocalBiholomorph (inverseRotation b) := by
  cases b; change IsLocalBiholomorph (id (α := ℂ)); exact (Diffeomorph.refl ..).isLocalDiffeomorph
  · let f : Diffeomorph complexModel complexModel ℂ ℂ ∞ := {
      toFun := inverseRotation true
      invFun x := Complex.I*x
      left_inv x := by simp [inverseRotation,← mul_assoc]
      right_inv x := by simp [inverseRotation,← mul_assoc]
      contMDiff_toFun := by apply ContDiff.contMDiff; unfold inverseRotation; simp; fun_prop
      contMDiff_invFun := (show ContDiff ℂ ∞ (fun x : ℂ => Complex.I*x) from by fun_prop).contMDiff }
    exact f.isLocalDiffeomorph

lemma norm_inverseRotation (x) : ‖inverseRotation b x‖ = ‖x‖ := by
  cases b <;> simp [inverseRotation]

lemma directionEquiv_true (x y) : directionEquiv true (x, y) = (y⁻¹, x) := by
  change (quarterTurn true).act (x, y) = _; simp [TorusMatrix.act, quarterTurn]

@[simp] lemma directionEquiv_false (x) : directionEquiv false x = x := TorusMatrix.one_act x

lemma cancel_rotation (w : ℂ) : directionEquiv b (torusExp (inverseRotation b w)) = torusExp w := by
  cases b; exact directionEquiv_false _
  unfold torusExp; erw [directionEquiv_true]; simp [inverseRotation]; rfl

lemma mem_surface (x : Manifold.TorusModel.Torus) : x ∈ puncturedTorus.complement ↔ x ∉ holeChart.openImage := ⟨fun h t => h (mem_iUnion.2 ⟨(), t⟩), fun t h => let ⟨_, e⟩ := mem_iUnion.mp h; t e⟩

end

end OAI.Geometry.ExoticSphere.Bars.Handle

/-! ## The two cylinder faces reading torus points -/

namespace OAI.Geometry.ExoticSphere.Bars.Handle

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Lattice.CollarWidth Real Manifold.Surface.Squaring Manifold.Surface.PolarCoordinates
  Manifold.TorusGluing
open scoped ContDiff
noncomputable section
variable (b : Bool)

def torusMap (w : puncturedPlane) : OAI.Geometry.Manifold.TorusModel.Torus :=
  directionEquiv b (Circle.exp (log ‖w.val‖), normalize w.val (puncturedPlane.ne_zero w))

lemma torusMap_polar (x : Manifold.Surface.Cylinder) :
    torusMap b (logPolarMap x) = directionEquiv b (Circle.exp x.2, x.1) := by
  change directionEquiv b (Circle.exp (logPolarInv (logPolarMap x)).2, (logPolarInv (logPolarMap x)).1) = _; rw [logPolarInv_apply]

lemma torusMap_local : puncturedPlaneStructure.LocalDiffeo torusAtlas (torusMap b) := by
  rw [show torusMap b = directionEquiv b ∘ Prod.swap ∘ Prod.map id Circle.exp ∘
      logPolarInv from rfl]
  exact SmoothStructure.LocalDiffeo.comp logPolarEquiv.symm.isLocalDiffeomorph
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod circleStructure.id_local isLocalDiffeomorph_circle_exp) (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodComm circleStructure circleStructure).isLocalDiffeomorph (directionEquiv b).isLocalDiffeomorph))

def punctureLift (z : openDisk chartRadius) : puncturedPlane :=
  ⟨Complex.exp (inverseRotation b (scaleQuarter z)), Complex.exp_ne_zero _⟩

private lemma polar_exp (x : ℂ) : logPolar (Circle.exp x.im, x.re) = Complex.exp x := by
  change exp x.re • _ = _
  rw [real_smul_eq_mul, Complex.ofReal_exp, Circle.coe_exp, ← Complex.exp_add, Complex.re_add_im]

lemma lift_apply (w : openDisk chartRadius) : torusMap b (punctureLift b w) = holeChart.map w := by
  let z := inverseRotation b (scaleQuarter w)
  have k : punctureLift b w = logPolarMap (Circle.exp z.im, z.re) := Subtype.ext (polar_exp z).symm
  rw [k, torusMap_polar]; exact cancel_rotation ..

lemma punctureLift_local : IsLocalBiholomorph (fun z => ofComplex (punctureLift b z).val) := by
  have h : IsLocalBiholomorph Complex.exp :=
    fun x => Squaring.localBiholomorphAt_of_deriv_ne_zero (U := ⟨univ, isOpen_univ⟩) (mem_univ x)
      Complex.contDiff_exp.contDiffOn (fun _ _ => by rw [(Complex.hasDerivAt_exp _).deriv]; exact Complex.exp_ne_zero _)
  have t := localBiholomorph_comp h localBiholomorph_ofComplex; have k := localBiholomorph_comp (inverseRotation_local b) t; have l := localBiholomorph_comp scaleQuarter_local k; have E := localBiholomorph_comp (localBiholomorph_open_inclusion (openDisk chartRadius)) l; exact E

def punctureChart : DiskChart smoothStructure where
  collarWidth := thickness
  radius := chartRadius
  outerRadius_lt := diskWidth.breadth_lt
  map := fun x => ofComplex (punctureLift b x).val
  localDiffeomorph x := isLocalDiffeomorphAt_real (punctureLift_local b x)
  injective x y h := holeChart.injective (((lift_apply b x).symm.trans (congrArg (torusMap b) (Subtype.ext (isOpenEmbedding_ofComplex.injective h)))).trans (lift_apply b y))

def endDisk := Lattice.CollarWidth.round (exp (-limit)) (exp_pos _)

lemma log_norm_lift_lt (w : openDisk chartRadius) : |log ‖(punctureLift b w).val‖| < 1/2 := by
  change |log ‖Complex.exp _‖| < _; rw [Complex.norm_exp,log_exp]; exact lt_of_le_of_lt
    (Complex.abs_re_le_norm (inverseRotation b (scaleQuarter w))) ((norm_inverseRotation b _).trans_lt (norm_scaleQuarter_lt w))

lemma endRadius_lt : endDisk.scale*endDisk.radius < exp (-(1/2)) := by
  have h : (3 : ℝ)/2 < exp 1 := lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp (1 : ℝ))
  refine lt_trans (mul_lt_mul_of_pos_left h (exp_pos (-limit))) ?_
  change exp (-limit)*exp 1 < _; rw [← Real.exp_add]; apply Real.exp_lt_exp.mpr; linarith only [two_lt_limit]

private lemma puncture_disjoint :
    Disjoint (range (punctureChart b).map) (range (endDisk.affineChart 0).map) ∧
    Disjoint (range (punctureChart b).map) (range (endDisk.infinityChart).map) := by
  constructor <;> apply disjoint_left.mpr
  · rintro x ⟨u, rfl⟩ k
    have P := (endDisk.mem_range_affineChart _ 0).1 k; rw [sub_zero] at P
    have T := (abs_lt.mp (log_norm_lift_lt b u)).1
    rw [← Real.exp_lt_exp, Real.exp_log (norm_pos_iff.mpr (puncturedPlane.ne_zero _))] at T
    exact lt_asymm (P.trans endRadius_lt) T
  rintro x ⟨u, rfl⟩ k
  have T := (abs_lt.mp (log_norm_lift_lt b u)).2
  rw [← Real.exp_lt_exp, Real.exp_log (norm_pos_iff.mpr (puncturedPlane.ne_zero _))] at T
  have H : exp (1/2) < (endDisk.scale*endDisk.radius)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (show 0 < endDisk.scale * endDisk.radius from mul_pos endDisk.scale_pos (by change 0 < 3/ (2 : ℝ); norm_num))]
    rw [mul_comm, ← lt_div_iff₀ (exp_pos (1/2)), one_div, ← Real.exp_neg]; exact endRadius_lt
  exact lt_asymm (T.trans H) ((endDisk.mem_range_infinityChart _).1 k)

private lemma ends_disjoint :
    Disjoint (range (endDisk.affineChart 0).map) (range endDisk.infinityChart.map) := by
  have t := endRadius_lt; have k : endDisk.scale*endDisk.radius < 1 := t.trans (exp_lt_one_iff.mpr (by norm_num))
  have l : 0 < endDisk.scale*endDisk.radius := mul_pos endDisk.scale_pos (by dsimp only [endDisk, Lattice.CollarWidth.round, chartRadius]; norm_num)
  apply endDisk.disjoint_affine_infinity; rw [norm_zero, zero_add]; exact k.le.trans (one_le_inv₀ l |>.mpr k.le)

def pants : Manifold.Surface.DiskFamily smoothStructure (Fin 3) where
  chart := ![punctureChart b, endDisk.affineChart 0, endDisk.infinityChart]
  pairwise_disjoint i j h := by fin_cases i <;> fin_cases j <;> first
    | exact ends_disjoint | exact ends_disjoint.symm | exact (puncture_disjoint b).1
    | exact (puncture_disjoint b).2 | exact (puncture_disjoint b).1.symm | exact (puncture_disjoint b).2.symm | exact (h rfl).elim

lemma regular : Pants.HolomorphicCharts (pants b) := by
  intro i; fin_cases i; exact punctureLift_local b; exact endDisk.holomorphic_affineChart _; exact endDisk.holomorphic_infinityChart

lemma infinity_notMem : infty ∉ (pants b).complement :=
  fun i => i (mem_iUnion.2 ⟨(2 : Fin 3), endDisk.infty_mem_openImage⟩)

lemma mem_pants (u : ℂ) :
    ofComplex u ∈ (pants b).complement ↔ exp (-limit) ≤ ‖u‖ ∧ ‖u‖ ≤ exp limit ∧ ofComplex u ∉
      (punctureChart b).openImage := by
  have I : ofComplex u ∈ (endDisk.affineChart 0).openImage ↔ ‖u‖ < exp (-limit) := (endDisk.mem_affine_openImage 0 u).trans (by rw [sub_zero]; rfl)
  have P : ofComplex u ∈ endDisk.infinityChart.openImage ↔ exp limit < ‖u‖ := (endDisk.mem_infinity_openImage u).trans (by dsimp only [endDisk, Lattice.CollarWidth.round]; rw [Real.exp_neg, inv_inv])
  constructor
  · intro h; have k i : ofComplex u ∉ ((pants b).chart i).openImage := fun t => h (mem_iUnion.2 ⟨i, t⟩)
    exact ⟨le_of_not_gt (k 1 ∘ I.mpr), le_of_not_gt (k 2 ∘ P.mpr), k 0⟩
  rintro ⟨i, j, k⟩ e; obtain ⟨u, t⟩ := mem_iUnion.mp e; fin_cases u; exact k t; exact i.not_gt (I.mp t); exact j.not_gt (P.mp t)

-- Main equivalence over good strip, using log radii.

def annulus : Set ↥puncturedPlane := {x | |log ‖x.val‖| ≤ limit}

lemma torusMap_injOn {x y : puncturedPlane} (a : x ∈ annulus) (c : y ∈ annulus)
    (e : torusMap b x = torusMap b y) :
    x = y := by
  obtain ⟨p, q⟩ := Prod.mk.inj ((directionEquiv b).injective e); apply logPolarEquiv.symm.injective
  exact Prod.ext q ((arg_exp (abs_le.mp a)).symm.trans ((congrArg argument p).trans
        (arg_exp (abs_le.mp c))))

lemma lift_mem_annulus (w) : punctureLift b w ∈ annulus :=
  le_trans (log_norm_lift_lt b w).le (by linarith only [two_lt_limit])

lemma torusMap_mem (x : puncturedPlane) (h : x ∈ annulus) :
    torusMap b x ∈ puncturedTorus.complement ↔ ofComplex x.val ∉ (punctureChart b).openImage := by
  rw [mem_surface]; apply not_congr; constructor
  · rintro ⟨u, v, e⟩; rw [← lift_apply b u] at e
    obtain rfl : punctureLift b u = x := torusMap_injOn b (lift_mem_annulus b u) h e; exact ⟨u, v, rfl⟩
  rintro ⟨u, v, e⟩; obtain rfl : punctureLift b u = x := Subtype.ext (isOpenEmbedding_ofComplex.injective e); exact ⟨u, v, (lift_apply b u).symm⟩

lemma mem_pants_iff (x : puncturedPlane) :
    ofComplex x.val ∈ (pants b).complement ↔ x ∈ annulus ∧ torusMap b x ∈
      puncturedTorus.complement := by
  have h : 0 < ‖x.val‖ := norm_pos_iff.mpr (puncturedPlane.ne_zero _)
  rw [mem_pants, ← Real.le_log_iff_exp_le h, ← Real.log_le_iff_le_exp h, ← and_assoc]; constructor
  · rintro ⟨t, e⟩; exact ⟨abs_le.mpr t, (torusMap_mem b x (abs_le.mpr t)).2 e⟩
  exact fun ⟨s, e⟩ => ⟨abs_le.mp s, (torusMap_mem b x s).1 e⟩

end

end OAI.Geometry.ExoticSphere.Bars.Handle

/-! ## Inserting cut end and across-band cylinder -/

namespace OAI.Geometry.ExoticSphere.Bars.Handle

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Lattice.CollarWidth Real Manifold.Surface.Squaring Manifold.Surface.PolarCoordinates
  Manifold.TorusGluing
open scoped ContDiff
noncomputable section
variable (b : Bool)

def pantsCoord (x : (pants b).complement) : puncturedPlane := ⟨(pants b).planeCoord x,
    norm_pos_iff.mp ((exp_pos _).trans_le ((mem_pants ..).1 (Lattice.CircleProduct.planeCoord_mem _ (infinity_notMem b) x)).1)⟩

lemma pantsCoord_mem (x : (pants b).complement) :
    pantsCoord b x ∈ annulus ∧ torusMap b (pantsCoord b x) ∈ Surface :=
  (mem_pants_iff b _).1 (Lattice.CircleProduct.planeCoord_mem _ (infinity_notMem b) x)

lemma pantsCoord_apply (x : puncturedPlane) (h : ofComplex x.val ∈ (pants b).complement) :
    x ∈ range (pantsCoord b) :=
  ⟨⟨_, h⟩, Subtype.ext (affineCoord_ofComplex x.val)⟩

lemma continuous_pantsCoord : Continuous (pantsCoord b) :=
  (DiskFamily.continuous_planeCoord _ (infinity_notMem b)).subtype_mk _

lemma pantsCoord_local :
    (pants b).collaredSurface.inner.domain.atlas.LocalDiffeo puncturedPlaneStructure
      (pantsCoord b ∘ (pants b).collaredSurface.inner.f) := fun x =>
  SmoothStructure.cancel_left (SmoothStructure.localDiffeoAt_inclusion
      (A := planeStructure) puncturedPlane _) Subtype.val_injective
    ((pants b).localDiffeomorph_planeCoord (infinity_notMem b) x)

def embedPants (x : (pants b).complement) : Surface :=
  ⟨torusMap b (pantsCoord b x), (pantsCoord_mem b x).2⟩

lemma embedPants_closedEmbedding : IsClosedEmbedding (embedPants b) := by
  have c : Continuous (embedPants b) :=
    ((IsLocalDiffeomorph.contMDiff (torusMap_local b)).continuous.comp
        (continuous_pantsCoord b)).subtype_mk _
  refine c.isClosedEmbedding (fun x y h => ?_)
  have p := torusMap_injOn b (pantsCoord_mem b x).1 (pantsCoord_mem b y).1 (congrArg Subtype.val h)
  exact ((pants b).isClosedEmbedding_planeCoord (infinity_notMem b)).injective
    (congrArg Subtype.val p)

lemma exists_preimage (v : Circle) (s : ℝ) (u : Manifold.TorusModel.Torus)
    (h : s ∈ Icc (-limit) limit) (p : u = directionEquiv b (Circle.exp s, v))
    (m : u ∈ Surface) : ∃ x, (embedPants b x).val = u := by
  subst u; rw [← torusMap_polar b (v, s)] at *
  let w := logPolarMap (v, s)
  have k : w ∈ annulus := by
    change |log ‖logPolar _‖| ≤ _; rw [norm_logPolar, log_exp]; exact abs_le.mpr h
  obtain ⟨x, H⟩ := pantsCoord_apply b w ((mem_pants_iff b w).2 ⟨k, m⟩); exact ⟨x, congrArg (torusMap b) H⟩

lemma mem_range_pants (x : Surface) :
    x ∈ range (embedPants b) ↔ InPrincipalArc ((directionEquiv b).symm x.val).1 := by
  constructor
  · rintro ⟨v, rfl⟩; unfold embedPants torusMap; rw (transparency := .default) [Diffeomorph.symm_apply_apply]; exact exp_mem_principal _ (abs_le.mp (pantsCoord_mem b v).1)
  intro h; obtain ⟨v, H, e⟩ := exists_angle h; let A := (directionEquiv b).symm x.val; have I : A = (Circle.exp v, A.2) := Prod.ext e.symm rfl
  obtain ⟨w, W⟩ :=
    exists_preimage b A.2 v _ H ((Equiv.symm_apply_eq (e := (directionEquiv b).toEquiv)).1 I) x.2
  exact ⟨w, Subtype.ext W⟩

-- The deleted annular neighborhood of the cutting circle.

def embedBand (x : Circle × ClosedBand) : Surface := by
  refine ⟨directionEquiv b (complementaryArc x.2, x.1), (mem_surface _).mpr ?_⟩
  rintro ⟨u, W, E⟩
  have P := log_norm_lift_lt b u
  have Q : Circle.exp (log ‖(punctureLift b u).val‖) = complementaryArc x.2 :=
    (Prod.mk.inj ((directionEquiv b).injective ((lift_apply b u).trans E))).1
  let z := log ‖(punctureLift b u).val‖; have k : |z|<1/2 := P
  have i : z ∈ Icc (-limit) limit := abs_le.mp <| le_trans k.le (by linarith only [two_lt_limit])
  have h := (intersection_iff x.2).1 (Q ▸ exp_mem_principal z i)
  rcases h with t|t
  · rw [t, arc_left] at Q; replace q : z = -limit := ((arg_exp i).symm.trans ((congrArg argument Q).trans (arg_exp ⟨le_rfl, by linarith only [limit_pos]⟩)))
    exact lt_irrefl z (by linarith only [q, two_lt_limit, (abs_lt.mp k).1])
  · rw [t, arc_right] at Q; have q : z = limit := (arg_exp i).symm.trans ((congrArg argument Q).trans (arg_exp ⟨by linarith only [limit_pos], le_rfl⟩))
    linarith only [q, k, le_abs_self z, two_lt_limit]

lemma embedBand_apply (u : Circle) (t : ClosedBand) :
    (embedBand b (u, t)).val = directionEquiv b (complementaryArc t, u) := rfl

lemma embedBand_closedEmbedding : IsClosedEmbedding (embedBand b) := by
  have h : Continuous (embedBand b) :=
    ((directionEquiv b).continuous.comp ((continuous_arc.comp continuous_snd).prodMk
          continuous_fst)).subtype_mk _
  exact h.isClosedEmbedding (fun x y e => by
    obtain ⟨l, k⟩ := Prod.mk.inj ((directionEquiv b).injective (congrArg Subtype.val e)); exact Prod.ext k (complementaryArc_injective l))

lemma cover (x : Surface) : x ∉ range (embedPants b) → x ∈ range (embedBand b) := by
  intro h; let a := (directionEquiv b).symm x.val
  obtain ⟨v, e⟩ := mem_complementaryArc a.1 ((not_congr (mem_range_pants b x)).1 h); exact ⟨(a.2, v), Subtype.ext
    ((congrArg (directionEquiv b) (Prod.ext e rfl : (complementaryArc v, a.2) = a)).trans (Diffeomorph.apply_symm_apply ..))⟩

lemma overlap_iff (x : Circle × ClosedBand) :
    embedBand b x ∈ range (embedPants b) ↔ x.2 = ClosedBand.left 0 ∨ x.2 = ClosedBand.right 0 := by
  rcases x with ⟨t, v⟩; rw (transparency := .default) [mem_range_pants, embedBand_apply, Diffeomorph.symm_apply_apply]; exact intersection_iff _

-- All boundaries in the cut, compatible heights to join annulus.
variable (i : Fin 3) (u : Circle) (t : Half)

abbrev pantsCollar := (pants b).collaredSurface.collar.map ((i, u), t)

def surfaceCollar (w : Circle × Half) := puncturedTorus.collaredSurface.collar.map (((), w.1), w.2)

lemma pantsCoord_collar :
    ofComplex (pantsCoord b (pantsCollar b i u t)).val = ((pants b).chart i).collar
      (u, Band.pos t) :=
  (pants b).ofComplex_planeCoord (infinity_notMem b) (pantsCollar b i u t)

lemma outer_collar : embedPants b (pantsCollar b 0 u t) = surfaceCollar (u, t) := by
  apply Subtype.ext; change torusMap b (pantsCoord b (pantsCollar ..)) = holeChart.map _; rw [show pantsCoord b (pantsCollar b 0 u t) = _ from
    (show pantsCoord b (pantsCollar b 0 u t) = punctureLift b (diskWidth.annulusChart (u, Band.pos t)) from Subtype.ext (isOpenEmbedding_ofComplex.injective (pantsCoord_collar b 0 u t)))]
  exact lift_apply ..

lemma radial_polar (u : Circle) (r : Band) :
    scaledCollar thickness endDisk.scale u r = logPolar (u, -limit+δ*r.1) := by
  rw [scaledCollar_eq, show endDisk.scale = exp (-limit) from rfl, ← Real.exp_add]; rfl

lemma left_collar :
    (embedPants b (pantsCollar b 1 u t)).val = directionEquiv b (Circle.exp (-limit + δ*t.val),
        u) := by
  let x := pantsCollar b 1 u t
  change torusMap b (pantsCoord b x) = _
  have I : (pantsCoord b x) = logPolarMap (u, -limit + δ*t.val) := by
    refine Subtype.ext (isOpenEmbedding_ofComplex.injective ((pantsCoord_collar b 1 u t).trans ?_)); change (endDisk.affineChart 0).collar _ = _; rw [affine_collar, zero_add, show endDisk.collarWidth = thickness from rfl, radial_polar]; rfl
  rw [I]; exact torusMap_polar b _

lemma right_collar :
    (embedPants b (pantsCollar b 2 u t)).val = directionEquiv b (Circle.exp (limit - δ*t.val),
        u⁻¹) := by
  let x := pantsCollar b 2 u t
  change torusMap b (pantsCoord b x) = _
  have i :
      scaledCollar thickness endDisk.scale⁻¹ u⁻¹ (Band.neg t) = logPolar (u⁻¹, limit-δ*t.val) := by
    rw [scaledCollar_eq, show endDisk.scale⁻¹ = exp limit from by change (exp _ )⁻¹ = _; rw [exp_neg, inv_inv], ← Real.exp_add, Band.neg_val]; simp only [mul_neg, ← sub_eq_add_neg]; rfl
  rw [show pantsCoord b x = logPolarMap (u⁻¹, limit - δ*t.val) from
    Subtype.ext (isOpenEmbedding_ofComplex.injective ((pantsCoord_collar b 2 u t).trans ((reciprocal_collar endDisk u (Band.pos t)).trans (congrArg ofComplex i)))) ]; exact torusMap_polar b _

lemma band_local :
    (circleStructure.prod bandAtlas).LocalDiffeo torusAtlas (Subtype.val ∘ embedBand b ∘
        Prod.map id ClosedBand.into) :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod circleStructure.id_local
      (SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1) phase_local))
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodComm circleStructure
          circleStructure).isLocalDiffeomorph (directionEquiv b).isLocalDiffeomorph)

lemma pants_local :
    (pants b).collaredSurface.inner.domain.atlas.LocalDiffeo torusAtlas (Subtype.val ∘
        embedPants b ∘ (pants b).collaredSurface.inner.f) :=
  SmoothStructure.LocalDiffeo.comp
  (pantsCoord_local b) (torusMap_local b)

end

end OAI.Geometry.ExoticSphere.Bars.Handle

/-!
## End presentations for handle bars

Both have the form of a pants seam with two collars paired into the annular-neighborhood
pipe. On the pipe the longitudinal circle over the orbit surface is preserved, as in the
pairings between legs when viewing the common bar bases. At the opposite end the arcs run
across after a quarter-turn. Keep collar metrics in both directions.
-/

namespace OAI.Geometry.ExoticSphere.Bars.Handle

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Lattice.CollarWidth Real Manifold.Surface.Squaring Manifold.Surface.PolarCoordinates
  Manifold.TorusGluing Lattice.CircleProduct
open Manifold.Gluing.BoundaryPairing (SmoothGluing AmbientGluing)
open Sum (inl inr)
open scoped ContDiff
noncomputable section

def pRoute : ComponentMap Unit (Fin 3) := ComponentMap.reindex (fun _ => 1)

def qRoute : ComponentMap Unit (Fin 3) := ⟨fun _ => 2, fun _ => TorusMatrix.invertSecond⟩

def freeRoute : ComponentMap Unit (Fin 3) := ComponentMap.reindex (fun _ => 0)

def selfMatching : Matching (Fin 3) Unit Unit where
  p := pRoute
  q := qRoute
  freeRoute := freeRoute
  bijective := by
    constructor
    · unfold Injective; decide
    unfold Surjective; decide

def selfGluing : BoundaryPairing (boundary 3) smoothTorus pageBoundary :=
  selfMatching.gluing (parametrization 3) Parametrization.single pageParametrization

variable (b : Bool)

abbrev attachingBody := body (pants b)

abbrev insertedCylinder := Cylinder.manifold smoothTorus

abbrev pagePieces := (attachingBody b).sum insertedCylinder

abbrev PagePieces := Space (pants b) ⊕ Cylinder.Space smoothTorus

abbrev PageSpace := Circle × Surface

def includePants : Space (pants b) → PageSpace := Prod.map id (embedPants b)

def includeBand (x : Cylinder.Space smoothTorus) : PageSpace := (x.1.1, embedBand b (x.1.2, x.2))

def assemblePage : PagePieces b → PageSpace := Sum.elim (includePants b) (includeBand b)

lemma pants_closedEmbedding : IsClosedEmbedding (includePants b) :=
  IsClosedEmbedding.id.prodMap (embedPants_closedEmbedding b)

def reassocProduct : Cylinder.Space smoothTorus ≃ₜ Circle × (Circle × ClosedBand) :=
  Homeomorph.prodAssoc ..

lemma band_closedEmbedding : IsClosedEmbedding (includeBand b) :=
  (IsClosedEmbedding.id.prodMap (embedBand_closedEmbedding b)).comp reassocProduct.isClosedEmbedding

lemma isQuotientMap : IsQuotientMap (assemblePage b) := by
  have h : Continuous (assemblePage b) :=
    (pants_closedEmbedding b).continuous.sumElim (band_closedEmbedding b).continuous
  let _ : CompactSpace (Cylinder.Space smoothTorus) :=
    inferInstanceAs (CompactSpace (Manifold.TorusModel.Torus × ClosedBand))
  refine h.isClosedMap.isQuotientMap h ?_; rintro ⟨t, x⟩; by_cases k : x ∈ range (embedPants b)
  · obtain ⟨u, rfl⟩ := k; exact ⟨inl (t, u), rfl⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := cover b x k; exact ⟨inr ((t, u), v), rfl⟩

def pageInclusion (x : PageSpace) : Circle × OAI.Geometry.Manifold.TorusModel.Torus := (x.1, x.2.val)

variable (t : Half) (s : Band) (x : Manifold.TorusModel.Torus)
open Sum (inl inr)

def leftChart (x : Manifold.TorusModel.Torus × Band) :=
  (x.1.1, directionEquiv b (Circle.exp (-limit - δ*x.2.val), x.1.2))

def rightChart (x : Manifold.TorusModel.Torus × Band) :=
  (x.1.1, directionEquiv b (Circle.exp (limit-δ*x.2.val), x.1.2))

lemma selfGluing_p : selfGluing.left x = (parametrization 3).chart 1 x :=
  ((Matching.realizes_gluing selfMatching ..).src.map_chart () x).trans
    (congrArg ((parametrization 3).chart 1) (TorusMatrix.one_act _))

lemma selfGluing_q : selfGluing.right x = (parametrization 3).chart 2 (x.1, x.2⁻¹) :=
  ((Matching.realizes_gluing selfMatching ..).dest.map_chart () x).trans
    (by simp [selfMatching, qRoute, TorusMatrix.act, TorusMatrix.invertSecond])

lemma selfGluing_free :
    selfGluing.free (pageParametrization.chart () x) = (parametrization 3).chart 0 x :=
  (show selfGluing.free _ = _ from ((show Matching.Realizes selfMatching
          (parametrization 3) Parametrization.single pageParametrization
          selfGluing from Matching.realizes_gluing ..).free.map_chart () x)).trans
    (congrArg ((parametrization 3).chart 0) (TorusMatrix.one_act _))

lemma free_collar :
    includePants b ((attachingBody b).collar.map (selfGluing.free (pageParametrization.chart () x),
          t)) = page.collar.map (pageParametrization.chart () x, t) := by
  erw [selfGluing_free]; exact Prod.ext rfl (outer_collar b x.2 t)

lemma leftChart_neg :
    leftChart b (x, Band.neg t) = pageInclusion (includePants b ((attachingBody b).collar.map
          (selfGluing.left x, t))) := by
  erw [selfGluing_p]; change (x.1, directionEquiv b (Circle.exp (-limit-δ*(Band.neg t).val), x.2)) = _
  rw [Band.neg_val, mul_neg, sub_neg_eq_add]; exact Prod.ext rfl (left_collar b x.2 t).symm

lemma leftChart_pos :
    leftChart b (x, Band.pos t) = pageInclusion (includeBand b (x, ClosedBand.left t)) :=
  Prod.ext rfl ((congrArg (fun y => directionEquiv b (y, x.2)) (arc_left_collar t)).symm)

lemma rightChart_pos :
    rightChart b (x, Band.pos t) = pageInclusion (includePants b ((attachingBody b).collar.map
          (selfGluing.right x, t))) := by
  erw [selfGluing_q]; refine Prod.ext rfl ?_
  apply Eq.trans _ (right_collar b x.2⁻¹ t).symm; rw [inv_inv]; rfl

lemma rightChart_neg :
    rightChart b (x, Band.neg t) = pageInclusion (includeBand b (x, ClosedBand.right t)) := by
  refine Prod.ext rfl ?_; change directionEquiv b (Circle.exp (_-δ*(Band.neg t).val), _) =
    directionEquiv b (complementaryArc (ClosedBand.right t), _); rw [arc_right_collar, Band.neg_val, mul_neg, sub_neg_eq_add]

lemma pageInclusion_injective : Injective pageInclusion :=
  injective_id.prodMap Subtype.val_injective

private lemma identified_interface {x y} (e : includeBand b y = includePants b x) :
    ((selfGluing.insertCylinder).collars (pagePieces b)).embeddings.Identified (inr y) (inl x) := by
  have k := ((overlap_iff b (y.1.2, y.2)).1 ⟨_, (congrArg Prod.snd e).symm⟩)
  obtain ⟨y,w⟩ := y; apply (DisjointEmbeddings.identified_iff ..).2; rcases k with i|i
  · obtain rfl : w = ClosedBand.left 0 := i
    have I := (pants_closedEmbedding b).injective <| pageInclusion_injective (show pageInclusion (includePants b ((attachingBody b).collar.boundary (selfGluing.left y))) = _ from
         (leftChart_neg b 0 y).symm.trans (by rw [Band.neg_zero]; exact (leftChart_pos b 0 y).trans (congrArg pageInclusion e)))
    refine Or.inr (Or.inr ⟨inl y, congrArg inl I, rfl⟩)
  obtain rfl : w = ClosedBand.right 0 := i
  have I := (pants_closedEmbedding b).injective <| (show Injective pageInclusion from pageInclusion_injective)
        ((rightChart_pos b 0 y).symm.trans (by
          have h := rightChart_neg b 0 y; rw [Band.neg_zero] at h; exact h.trans (congrArg pageInclusion e)))
  exact Or.inr (Or.inl ⟨inr y, rfl, congrArg inl I⟩)

lemma equivalent_of_eq (u v) (e : assemblePage b u = assemblePage b v) :
    (selfGluing.insertCylinder.collars (pagePieces b)).embeddings.Identified u v := by
  rcases u with u|u <;> rcases v with v|v
  · rw [(pants_closedEmbedding b).injective (show includePants b u = includePants b v from e)]; exact .refl _
  · exact (selfGluing.insertCylinder.collars (pagePieces b)).embeddings.setoid.iseqv.symm
      (identified_interface b (x := u) e.symm)
  · exact identified_interface b e
  rw [(band_closedEmbedding b).injective (show includeBand b u = includeBand b v from e)]; exact .refl _

def seamChart (x : (Manifold.TorusModel.Torus ⊕ Manifold.TorusModel.Torus) × Band) :=
  Sum.elim (leftChart b) (rightChart b) (Homeomorph.sumProdDistrib x)

private lemma angleChart_local (k : ℝ) :
    (torusAtlas.prod bandAtlas).LocalDiffeo (circleStructure.prod
        (circleStructure.prod circleStructure))
    (fun x : Manifold.TorusModel.Torus × Band => (x.1.1, directionEquiv b (Circle.exp (k-δ*x.2.val),
            x.1.2))) := by
  have V : bandAtlas.LocalDiffeo circleStructure (fun x => Circle.exp (k-δ*x.val)) := by
    rw [show (fun x : Band => Circle.exp (k-δ*x.val)) = Circle.exp ∘ (fun x : ℝ => -δ*x+k) ∘
        Subtype.val from funext
      fun x => congrArg Circle.exp (by ring : k-δ*x.val= -δ*x.val+k)]
    exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1)
      (SmoothStructure.LocalDiffeo.comp (Manifold.Gluing.affine _ _
          (neg_ne_zero.mpr width_pos.ne')).isLocalDiffeomorph isLocalDiffeomorph_circle_exp)
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc circleStructure circleStructure
      bandAtlas).isLocalDiffeomorph (SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod circleStructure.id_local V) (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodComm circleStructure circleStructure).isLocalDiffeomorph (directionEquiv b).isLocalDiffeomorph)))

lemma seamChart_local :
    ((torusAtlas.sum torusAtlas).prod bandAtlas).LocalDiffeo (circleStructure.prod
        (circleStructure.prod circleStructure)) (seamChart b) :=
  SmoothStructure.localDiffeo_of_sum_prod _ _ _ _ (angleChart_local b (-limit))
    (angleChart_local b limit)

lemma pageInclusion_local :
    page.inner.domain.atlas.LocalDiffeo (circleStructure.prod
        (circleStructure.prod circleStructure)) (pageInclusion ∘ page.inner.f) :=
  SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    (SmoothStructure.localDiffeoAt_inclusion puncturedTorus.oneSidedRegion.inside)

def pageQuotient : SmoothGluing (pagePieces b) selfGluing.insertCylinder page (assemblePage b) := by
  refine BoundaryPairing.AmbientGluing.smoothGluing (show AmbientGluing selfGluing.insertCylinder
      (pagePieces b) page (assemblePage b) (circleStructure.prod
        (circleStructure.prod circleStructure)) pageInclusion (seamChart b) from ?_)
  refine ⟨pageInclusion_injective, pageInclusion_local, SmoothStructure.localDiffeo_of_sum _ _ _
      (SmoothStructure.LocalDiffeo.prod circleStructure.id_local (pants_local b))
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc circleStructure circleStructure bandAtlas).isLocalDiffeomorph (SmoothStructure.LocalDiffeo.prod circleStructure.id_local (band_local b))), seamChart_local b, ?_, ?_, ?_, isQuotientMap b, equivalent_of_eq b⟩
  · rintro (x|x) t; exact leftChart_neg b t x; exact rightChart_neg b t x
  · rintro (x|x) t; exact leftChart_pos b t x; exact rightChart_pos b t x
  intro x t; obtain ⟨u, v, rfl⟩ := pageParametrization.chart_cover x; cases u; exact (free_collar b t v).symm

end

end OAI.Geometry.ExoticSphere.Bars.Handle

/-!
## The common handle-bar framing

Record the two slot dimensions through the ended product, to track the self edges across the
front and back annular cuts as well as the single along the external leg.
-/

namespace OAI.Geometry.ExoticSphere

set_option synthInstance.maxSize 1024
namespace Bars.Handle
open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open Lattice.CollarWidth Real Manifold.Surface.Squaring Manifold.Surface.PolarCoordinates
  Manifold.TorusGluing Lattice.CircleProduct
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open scoped ContDiff
noncomputable section

abbrev Cylinder := PageSpace × ClosedBand

abbrev productCorner := CollaredCylinder.corner page

abbrev attachmentRegions := (attachingBody false).sum (attachingBody true)

abbrev attachmentBoundary := (boundary 3).sum (boundary 3)

abbrev attachmentCharts := (parametrization 3).sum (parametrization 3)

abbrev matchTori := (smoothTorus.sum smoothTorus).sum pageBoundary

abbrev Match := (Unit ⊕ Unit) ⊕ Unit

abbrev matchCharts := (cylinderBoundary Parametrization.single).sum pageParametrization

def matchSource : ComponentMap Match (Fin 3 ⊕ Fin 3) :=
  ComponentMap.reindex (Sum.elim (Sum.elim (fun _ => inl 1) (fun _ => inr 1)) (fun _ => inl 0))

def matchTarget : ComponentMap Match (Fin 3 ⊕ Fin 3) where
 index := Sum.elim (Sum.elim (fun _ => inl 2) (fun _ => inr 2)) (fun _ => inr 0)
 matrix := Sum.elim (fun _ => TorusMatrix.invertSecond) (fun _ => 1)

def matching : Matching (Fin 3 ⊕ Fin 3) Match Empty :=
  ⟨matchSource, matchTarget, ComponentMap.reindex Empty.elim, by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide⟩

def gluing := matching.gluing attachmentCharts matchCharts Parametrization.empty

abbrev sideCylinder := Cylinder.manifold pageBoundary

abbrev boundaryPieces := ((pagePieces false).sum (pagePieces true)).sum sideCylinder

abbrev BoundarySeam := (((Unit⊕Unit)⊕(Unit⊕Unit))⊕Empty)⊕ (Unit⊕Unit)

def boundaryMatching :=
  ((selfMatching.insertCylinders.sum selfMatching.insertCylinders).sum
      (Matching.empty (Unit⊕Unit))).extend (Matching.double (Unit⊕Unit))

def boundaryGluing :=
  ((selfGluing.insertCylinder.sum selfGluing.insertCylinder).sum (BoundaryPairing.none _)).thenPair
    (BoundaryPairing.double (pageBoundary.sum pageBoundary))

abbrev pageCharts := (parametrization 3).sum (cylinderBoundary Parametrization.single)

abbrev boundaryCharts := (pageCharts.sum pageCharts).sum (cylinderBoundary pageParametrization)

abbrev internalCharts :=
  (cylinderBoundary (cylinderBoundary Parametrization.single)).sum Parametrization.empty

abbrev seamCharts := internalCharts.sum (cylinderBoundary pageParametrization)

lemma realizes_boundaryGluing :
    boundaryMatching.Realizes boundaryCharts seamCharts Parametrization.empty boundaryGluing := by
  let k :=
    (selfMatching.realizes_gluing (parametrization 3) Parametrization.single
        pageParametrization).insertCylinders
  exact ((k.sum k).sum (Matching.realizes_empty (cylinderBoundary pageParametrization))).extend
    (Matching.realizes_double (cylinderBoundary pageParametrization))

variable {Y : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  (S : CollarGluing (page.sum page).collar sideCylinder.collar Y)
variable {S} (A : S.Smooth Z)

abbrev BoundaryPieces := (PagePieces false ⊕ PagePieces true) ⊕ Cylinder.Space pageBoundary

variable (S) in
def assembleBoundary : BoundaryPieces → Y :=
  Sum.elim S.i S.j ∘ Sum.map (Sum.map (assemblePage false) (assemblePage true)) id

def boundaryQuotient :
    SmoothGluing boundaryPieces boundaryGluing (CollaredManifold.ofBoundaryless Z)
      (assembleBoundary S) :=
  (((pageQuotient false).sum (pageQuotient true)).sum
  (BoundaryPairing.identityGluing sideCylinder)).comp (BoundaryPairing.doubleGluing (page.sum page) sideCylinder Z A)

abbrev markedPieces := attachmentRegions.sum (Cylinder.manifold matchTori)

abbrev markedCharts := (attachmentCharts.sum (cylinderBoundary matchCharts))

abbrev regroupCylinders :=
  ((MarkedEquiv.distribCylinder (cylinderBoundary Parametrization.single) pageParametrization).trans
  ((MarkedEquiv.distribCylinder Parametrization.single Parametrization.single).sum (MarkedEquiv.id sideCylinder (cylinderBoundary pageParametrization))))

def regroup : MarkedEquiv markedPieces markedCharts boundaryPieces boundaryCharts :=
  (((MarkedEquiv.id attachmentRegions attachmentCharts).sum regroupCylinders).trans
      MarkedEquiv.reassocLeft).trans
  (MarkedEquiv.swapMiddle.sum (MarkedEquiv.id sideCylinder (cylinderBoundary pageParametrization)))

def seamMap : ComponentMap (Match⊕Match) BoundarySeam := ComponentMap.reindex (Sum.elim
  (Sum.elim (fun x => inl (inl (Sum.map inl inl x))) (inr ∘ inl))
  (Sum.elim (fun x => inl (inl (Sum.map inr inr x))) (inr ∘ inr)))

lemma seamMap_bijective : Bijective seamMap.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

set_option synthInstance.maxSize 1024 in
lemma matching_compatible :
    matching.insertCylinders.Compatible boundaryMatching regroup.componentMap seamMap
      (ComponentMap.id Empty) := by
  decide

lemma gluingEquiv :
    gluing.insertCylinder.Compatible boundaryGluing regroup.boundaryEquiv
      ((cylinderBoundary matchCharts).diffeomorph seamCharts seamMap seamMap_bijective)
      (reflDiffeo _) :=
  (matching.realizes_gluing ..).insertCylinders.transport_of_bijective realizes_boundaryGluing
    regroup.realizes (Parametrization.Realizes.id _) seamMap_bijective matching_compatible

abbrev MarkedPieces := (Space (pants false) ⊕ Space (pants true)) ⊕ Cylinder.Space matchTori

def assembleMarked (S : CollarGluing (page.sum page).collar sideCylinder.collar Y) :
    MarkedPieces → Y :=
  assembleBoundary S ∘ regroup.homeomorph

def markedQuotient :
    SmoothGluing markedPieces gluing.insertCylinder (CollaredManifold.ofBoundaryless Z)
      (assembleMarked S) :=
  gluingEquiv.transfer regroup.preservesCollar (boundaryQuotient A)
    (CollaredManifold.PreservesCollar.refl _)

def decomposition :
    CollarGluing attachmentRegions.collar (PairedCylinder.manifold gluing).collar Y :=
  BoundaryPairing.collarGluing (PairedCylinder.gluingData (markedQuotient A))

lemma compatibleAtlas : (decomposition A).Smooth Z := BoundaryPairing.collarGluing_smooth _

-- Round & switch corners. Note the underlying spaces to be sewn really are the same.

instance : CompactSpace pageBoundary.X := inferInstanceAs (CompactSpace (Circle × (Unit × Circle)))

instance : CompactSpace (pageBoundary.sum pageBoundary).X :=
  inferInstanceAs (CompactSpace (pageBoundary.X ⊕ pageBoundary.X))

instance : CompactSpace attachmentBoundary.X :=
  inferInstanceAs (CompactSpace ((Circle × (Fin 3 × Circle)) ⊕ (Circle × (Fin 3 × Circle))))

instance : T2Space attachmentBoundary.X :=
  inferInstanceAs (T2Space ((Circle × (Fin 3 × Circle)) ⊕ (Circle × (Fin 3 × Circle))))

instance : T2Space pageBoundary.X := inferInstanceAs (T2Space (Circle × (Unit × Circle)))

instance : T2Space matchTori.X :=
  inferInstanceAs (T2Space ((Manifold.TorusModel.Torus ⊕ Manifold.TorusModel.Torus) ⊕
        pageBoundary.X))

def rounded : CollarGluing.WithBoundary Handle.Cylinder Z :=
  S.roundCorner Rounding.standard productCorner.swap Z A

def corner : Corner Handle.Cylinder attachmentRegions (PairedCylinder.manifold gluing) :=
  (decomposition A).splitCorner Rounding.standard (rounded A) (compatibleAtlas A)

lemma attach_left (x) :
    (corner A).red.boundary (inl x) = (includePants false x, ClosedBand.left 0) :=
  ((decomposition A).faceCollar_boundary Rounding.standard (rounded A).collar (inl x)).trans
    (S.rounding_left_zero Rounding.standard productCorner.swap (inl (includePants false x)))

lemma attach_right (x) :
    (corner A).red.boundary (inr x) = (includePants true x, ClosedBand.right 0) :=
  ((decomposition A).faceCollar_boundary Rounding.standard (rounded A).collar (inr x)).trans
    (S.rounding_left_zero Rounding.standard productCorner.swap (inr (includePants true x)))

end
end Bars.Handle

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.Bars

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.HorizontalFace Lattice.CircleProduct
  Lattice.FaceDecomposition Lattice.AttachingRegions Manifold.Surface.PolarCoordinates Handle
open scoped ContDiff
noncomputable section
open Sum (inl inr)

def positiveMatrix (h : ℤ) : TorusMatrix := TorusMatrix.invertSecond * TorusMatrix.shear h

def negativeMatrix (h : ℤ) : TorusMatrix := TorusMatrix.invertBoth * positiveMatrix h

namespace Transport

abbrev Boundary := ((Handle.page.sum Handle.page).collar.span Handle.sideCylinder.collar).Pushout

def decomposition :
    CollarGluing (Handle.page.sum Handle.page).collar Handle.sideCylinder.collar Boundary :=
  CollarGluing.canonical ..

def atlas : SmoothStructure Boundary 3 :=
  CollaredManifold.gluedAtlas _ _ Transport.decomposition.pushout

lemma compatibleAtlas : Transport.decomposition.Smooth atlas :=
  Transport.decomposition.smooth_gluedAtlas

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (L : CollaredManifold X (boundary 3)) (R : CollaredManifold Y (boundary 3))
  (U V : Parametrization (boundary 3) (Fin 3))
  (P : Matching (PortPair 3) Match Empty)
open Handle

def gluing := P.gluing (U.sum V) matchCharts Parametrization.empty

structure HandleIdentification where
  leftEquiv : MarkedEquiv L U (Handle.attachingBody false) (CircleProduct.parametrization 3)
  rightEquiv : MarkedEquiv R V (Handle.attachingBody true) (CircleProduct.parametrization 3)
  compatible : let s := leftEquiv.sum rightEquiv;
    P.PreservesSides Handle.matching s.componentMap (P.inducedMap Handle.matching s.componentMap id (fun _ => true))

namespace HandleIdentification
variable {L R U V P} (F : HandleIdentification L R U V P)

def endsEquiv := F.leftEquiv.sum F.rightEquiv

def portMap := P.inducedMap Handle.matching F.endsEquiv.componentMap id (fun _ => true)

def portEquiv := matchCharts.diffeomorph matchCharts F.portMap ⟨injective_id, surjective_id⟩

lemma preservesSides :
    P.PreservesSides Handle.matching F.endsEquiv.componentMap F.portMap := F.compatible

lemma cylinder_compatible :
    (PairedCylinder.manifold (Transport.gluing U V P)).PreservesCollar
      (PairedCylinder.manifold Handle.gluing) F.endsEquiv.boundaryEquiv
    (F.portEquiv.toHomeomorph.prodCongr (Homeomorph.refl ↑ClosedBand)) :=
  (P.realizes_gluing (U.sum V) matchCharts Parametrization.empty).transport_preservingSides
    (Handle.matching.realizes_gluing ..) F.endsEquiv.realizes (matchCharts.realizes_diffeomorph ..)
    F.preservesSides

def corner : Corner Handle.Cylinder (L.sum R) (PairedCylinder.manifold (Transport.gluing U V P)) :=
  (Handle.corner Transport.compatibleAtlas).changeFaces F.endsEquiv.preservesCollar
    F.cylinder_compatible

lemma attach_left (x : X) :
    F.corner.red.boundary (inl x) = (includePants false (F.leftEquiv.homeomorph x),
        ClosedBand.left 0) :=
  Handle.attach_left Transport.compatibleAtlas _

lemma attach_right (x : Y) :
    F.corner.red.boundary (inr x) = (includePants true (F.rightEquiv.homeomorph x),
        ClosedBand.right 0) :=
  Handle.attach_right Transport.compatibleAtlas _

lemma portEquiv_apply (i x) :
    F.portEquiv (matchCharts.chart i x) = matchCharts.chart i ((F.portMap.matrix i).act x) :=
  (matchCharts.realizes_diffeomorph matchCharts F.portMap ⟨injective_id, surjective_id⟩).map_chart i
    x

end HandleIdentification
end Transport
end

end OAI.Geometry.ExoticSphere.Bars
