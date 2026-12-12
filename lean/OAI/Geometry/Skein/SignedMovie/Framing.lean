import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OAI.Geometry.Skein.SignedMovie.PushOff

/-!
Lift the angle of the vertical frame along each arc. Summing its turns and the signed diagram
crossings gives the framing number of the projected link.
-/

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Projection.PushOff Lee.Diagram
open scoped _root_.Topology Classical ContDiff

open Set Filter
open scoped _root_.Manifold

open Skein Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Framing
open Projection Function
variable {D : Khovanov.FramedCurve} (e : ColumnSubdivision D)

open Khovanov.PlanarDiagram.Height

private def normalize (z : ℂ) : Circle :=
 if h : z = 0 then 1 else
   ⟨‖z‖⁻¹ • z, by
     change dist _ _ = (1 : ℝ)
     simpa only [dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg z))] using
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)⟩

include e in
lemma verticalDirection_apply (x : DiagramSpace) (p : x ∈ D.support) :
   (phase D x : ℂ) = ‖frameVector D x‖⁻¹ • frameVector D x := by
  have m := frameVector_ne_zero e x p
  unfold phase
  rw[comp_apply]

  change (normalize (frameVector D x) : ℂ) = _
  erw [normalize, dite_eq_right m]

open Real

def direction (t : ℝ) : TransversePlane := (Real.cos t, Real.sin t)

namespace FrameExtension
variable (h : FrameExtension (curve D))

def verticalFrame := Complex.equivRealProdCLM.symm ∘ (fun x => h.frame x e₃)

lemma smooth_verticalFrame : ContDiff ℝ ∞ h.verticalFrame :=
    Complex.equivRealProdCLM.symm.contDiff.comp (h.smooth.clm_apply contDiff_const)

lemma verticalFrame_apply {x : DiagramSpace} (t : x ∈ D.support) :
    h.verticalFrame (realCoords x) = frameVector D x := by
   rw [verticalFrame, comp_apply, h.agrees ((realCoords_mem_curve D).mpr t)]
   unfold curve; dsimp; rw[realCoords.symm_apply_apply]; rfl

def radius (x : Space) := ‖h.verticalFrame x‖

include e in
lemma radius_pos_differentiableAt {x : Space} (u : x ∈ (curve D).support) :
    0 < h.radius x ∧ DifferentiableAt ℝ h.radius x := by
   have n : h.verticalFrame x ≠ 0 := by
      nth_rw 1 [←realCoords.apply_symm_apply x]
      rw [verticalFrame_apply _ u];exact frameVector_ne_zero e _ u
   exact ⟨norm_pos_iff.mpr n,
       ((h.smooth_verticalFrame.differentiable (by simp) x).norm ℝ n)⟩

include e in
lemma verticalFrame_polar {x : DiagramSpace} {t : ℝ} (v : x ∈ D.support)
    (g : Circle.exp t = phase D x) :
    h.frame (realCoords x) e₃ = h.radius (realCoords x) • direction t := by
   apply Complex.equivRealProdCLM.symm.injective
   rw [map_smul, direction, Complex.equivRealProdCLM_symm_apply (cos t, sin t),
       radius, verticalFrame_apply _ v]
   dsimp only
   rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_I,
       ←Circle.coe_exp, g, verticalDirection_apply e x v,
       smul_inv_smul₀ (norm_ne_zero_iff.mpr (frameVector_ne_zero e _ v))]
   exact h.verticalFrame_apply v

lemma normalCoeff_eq_sin {x : Space} {t : ℝ} (g : h.frame x e₃ = h.radius x • direction t) (θ) :
    h.normalCoeff (direction θ) x = h.radius x*sin (t-θ) := by
   simp [FrameExtension.normalCoeff, Framing.normalCoeff, Framing.det, g, direction, sin_sub]
   ring

lemma verticalCoeff_eq_cos {x : Space} {t : ℝ} (g : h.frame x e₃ = h.radius x • direction t) (θ)
    (u : h.normalCoeff (direction θ) x = 0) :
    h.verticalCoeff (direction θ) x * h.radius x *cos (t-θ) = planarSpeedSq (h.frame x) := by
   have p := frame_normalLift (direction θ) (h.frame x)
   rw[normalLift, show Framing.normalCoeff _ _ = 0 from u, zero_smul, zero_add, map_smul, g] at p
   obtain ⟨a, b⟩ := Prod.ext_iff.mp p
   change Framing.verticalCoeff _ _ * _ * _ = _
   simp [direction, cos_sub] at a b ⊢
   linear_combination (norm := ring) cos θ * a + sin θ * b +
       planarSpeedSq (h.frame x) * Real.sin_sq_add_cos_sq θ

end FrameExtension

open ArcDiagram
variable (x : e.Node)
local notation "z" => e.toArcSubdivision

lemma hasDerivAt_arc {s} (v : s ∈ domain _ x) :
   ∃r : ℝ, 0 < r ∧ HasDerivAt (path e x)
       (r • tangent ((curve D).conormal (path e x s))) s := by
   have j := e.interval_subset x v
   have t := (e.chart x).parametrize_mem_source j
   have m := tangent_realFrame (e.chart x) t (by rw [← e.strand_eq_chart x]; exact (e.strandArc x).stays v)
   refine ⟨_, inv_pos.mpr ((e.chart x).positive_det t), ?_⟩
   rw [path, show Height.route _ x = _ from e.strand_eq_chart x,
       comp_apply, curve]
   dsimp only
   rw[realCoords.symm_apply_apply, m, inv_smul_smul₀ ((e.chart x).positive_det t).ne']
   exact realCoords.hasFDerivAt.comp_hasDerivAt _ ((e.chart x).hasDerivAt_parametrize j)

lemma arc_mem_link {s} (v : s ∈ domain _ x) :
    path e x s ∈ (curve D).support :=
    (realCoords_mem_curve D).mpr ((e.strandArc x).stays v)

def liftedAngle (s : ℝ) :=
    if t : s ∈ domain z x then (argumentLift e x).val ⟨s, t⟩ else (0 : ℝ)

lemma continuousOn_liftedAngle : ContinuousOn (liftedAngle e x) (domain _ x) := by
   rw [continuousOn_iff_continuous_domRestrict,
     show Set.domRestrict (domain z x) (liftedAngle e x) = (argumentLift e x).val from funext fun t => dite_eq_left t.prop]
   exact (argumentLift e x).continuous

variable (h : FrameExtension (curve D))

lemma verticalFrame_eq_polar {s} (v : s ∈ domain _ x) :
    h.frame (path e x s) e₃ = h.radius (path e x s) • direction (liftedAngle e x s) :=
  h.verticalFrame_polar e ((e.strandArc x).stays v)
    (show Circle.exp (liftedAngle e x s) = _ from
       by rw[liftedAngle,dite_eq_left v];exact (argumentLift e x).exp_val ⟨s,v⟩)

lemma differentiableAt_liftedAngle {s} (v : s ∈ Height.middle _ x) :
    DifferentiableAt ℝ (liftedAngle e x) s := by
  obtain ⟨h⟩ := exists_frameExtension (regular_curve D e.compact)
  have st := Ioo_subset_Icc_self v
  let θ := liftedAngle e x s
  let g (y : Space) := h.normalCoeff (direction θ) y/h.radius y
  have eq {t} (i : t ∈ domain _ x) :
     g (path e x t) = sin (liftedAngle e x t-θ) := by
    unfold g;rw[h.normalCoeff_eq_sin (verticalFrame_eq_polar e x h i)]
    simp [mul_div_cancel_left₀ _ (h.radius_pos_differentiableAt e (arc_mem_link _ _ i)).1.ne']
  have zero : g (path e x s)=0 := by rw[eq st, show _-θ=0 from sub_self _, sin_zero]
  have u := h.radius_pos_differentiableAt e (arc_mem_link e x st)
  have diff : DifferentiableAt ℝ
       (fun v => arcsin (g (path e x v))+θ) s := by
    obtain ⟨_, _, d⟩ := hasDerivAt_arc e x st
    have o : DifferentiableAt ℝ (g ∘ path e x) s :=
        (((h.smooth_normalCoeff (direction θ)).differentiable (by simp) _).comp s d.differentiableAt).div
          (u.2.comp s d.differentiableAt) u.1.ne'
    exact ((hasDerivAt_arcsin (show g (path e x s) ≠ -1 by rw[zero];norm_num)
      (by rw [zero];norm_num)).differentiableAt.comp s
        (f := g ∘ path e x)
        o).add_const _
  refine diff.congr_of_eventuallyEq ?_
  have m : domain _ x∈𝓝 s := Icc_mem_nhds v.1 v.2
  have n := ((continuousOn_liftedAngle e x _ st).continuousAt m).eventually
     (Ioo_mem_nhds (show θ-π/2 < liftedAngle e x s by unfold θ;linarith [pi_pos])
       (show liftedAngle e x s<θ+π/2 by unfold θ;linarith [pi_pos]))
  filter_upwards [m, n] with t q r
  have b := r.1
  have c := r.2
  rw [eq q, arcsin_sin (by linarith) (by linarith), sub_add_cancel]

end

end OAI.Geometry.Skein.SignedMovie.Framing

/-! ## Count signed crossings near the diagonal -/

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Projection.PushOff Lee.Diagram
open scoped _root_.Topology Classical ContDiff

open Set Filter
open scoped _root_.Manifold

open Skein Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Framing
open Projection Function
open Khovanov.PlanarDiagram.Height
open ArcDiagram
variable {D : Khovanov.FramedCurve} (e : ColumnSubdivision D)
open Real

variable (h : FrameExtension (curve D)) (x : e.Node)
local notation "z" => e.toArcSubdivision

variable {θ : ℝ}

lemma mem_roots_iff_integer {s : ℝ} (p : s ∈ domain z x) :
   path e x s ∈ h.roots (direction θ) ↔ IsInteger (halfTurns (liftedAngle e x) θ s) := by
  unfold FrameExtension.roots;rw[mem_ofPred_eq]
  have t := arc_mem_link e x p
  rw[and_iff_right t, h.normalCoeff_eq_sin (verticalFrame_eq_polar e x h p),
     mul_eq_zero, or_iff_right (h.radius_pos_differentiableAt e t).1.ne', sin_eq_zero_iff_integer]

lemma weight_eq_neg_mul_deriv {s : ℝ} (v : s ∈ integerCrossings (halfTurns (liftedAngle e x) θ)
      (lo z x) (hi z x))
   (i : Immersed (curve D)) :
   ∃k, 0 < k ∧ h.rootWeight (direction θ) (path e x s) =
      -(k*deriv (halfTurns (liftedAngle e x) θ) s) := by
  have p := Ioo_subset_Icc_self v.1
  have u := arc_mem_link e x p
  have t :=
    h.verticalCoeff_eq_cos (verticalFrame_eq_polar e x h p) θ
      (((mem_roots_iff_integer _ _ _ p).mpr v.2).2)
  have g := differentiableAt_liftedAngle e x v.1
  obtain ⟨r, b, d⟩ := hasDerivAt_arc e x p
  have n := (h.radius_pos_differentiableAt e u).2
  have w := ((n.comp s d.differentiableAt).hasDerivAt).mul
       ((g.hasDerivAt.sub_const θ).sin)
  rw[sin_eq_zero_iff_integer.mpr v.2, mul_zero, zero_add] at w
  have m :=
    ((h.smooth_normalCoeff (direction θ)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      d
  rw [map_smul, smul_eq_mul] at m
  have a := m.unique (w.congr_of_eventuallyEq
     ((isOpen_Ioo.eventually_mem v.1).mono fun _ j => h.normalCoeff_eq_sin
       (verticalFrame_eq_polar e x h (Ioo_subset_Icc_self j)) θ))
  have zz := planarSpeedSq_pos (i _ u)
  rw[h.agrees u] at t
  refine ⟨planarSpeedSq ((curve D).conormal (path e x s))*π/r, by positivity, ?_⟩
  rw[FrameExtension.rootWeight, FrameExtension.normalDeriv, h.agrees u, deriv_halfTurns _ g,
      div_mul_div_comm]
  rw [neg_inj, eq_div_iff (mul_pos b Real.pi_pos).ne', ←t]
  let B := fderiv ℝ (h.normalCoeff (direction θ)) (path e x s)
      (tangent ((curve D).conormal (path e x s)))
  let c := cos (liftedAngle e x s-θ)
  change h.verticalCoeff _ _ * B * (r*π) =
    h.verticalCoeff _ _ * h.radius _ * c * π * _
  change r*B = h.radius _ * (c*_) at a
  linear_combination (norm := ring_nf)
      h.verticalCoeff (direction θ) (path e x s)*π * a

def halfTurnParameters (x : e.Node) (θ : ℝ) :=
  integerCrossings (halfTurns (liftedAngle e x) θ) (lo z x) (hi z x)

def arcRoots (x : e.Node) (θ : ℝ) := path e x '' halfTurnParameters e x θ

def initialFloor (x : e.Node) (θ : ℝ) := ⌊(arg_of (D := D) x.val-θ)/π⌋

lemma arcRoot_sum (g : RegularCrossings (halfTurns (liftedAngle e x) θ) (lo z x) (hi z x))
   (i : Immersed (curve D)) :
   (arcRoots e x θ).Finite ∧
   (∀v ∈ arcRoots e x θ, h.rootWeight (direction θ) v ≠ 0) ∧
   finiteSum (arcRoots e x θ) (signOfPositive ∘ h.rootWeight (direction θ)) =
       initialFloor e x θ - (initialFloor e (e.successor x) θ + 2 * turns e x) := by
  have v := g.signedSum_eq_floor_sub (lo_lt_hi z x).le
  have m :
    finiteSum (arcRoots e x θ) (signOfPositive ∘ h.rootWeight (direction θ)) =
       -finiteSum (halfTurnParameters e x θ) (signOfPositive ∘ deriv (halfTurns (liftedAngle e x) θ)) := by
    unfold halfTurnParameters
    rw [←finiteSum.neg g.finite (f := signOfPositive ∘ deriv (halfTurns (liftedAngle e x) θ))]
    refine (finiteSum.reindex g.finite (((injOn_path e x).mono
       (fun _ r => Ioo_subset_Icc_self (show _ ∈ integerCrossings _ _ _ from r).1)).bijOn_image) ?_).symm
    intro s t
    obtain ⟨k, p, q⟩ := weight_eq_neg_mul_deriv _ h _ t i
    rcases lt_or_gt_of_ne (g.deriv_ne_zero _ t) with d|d
    · simp [Function.comp_apply, q, signOfPositive, boolSign, d.not_gt, mul_neg_of_pos_of_neg p d]
    simp [Function.comp_apply, q, signOfPositive, boolSign, d, (mul_pos p d).not_gt]
  refine ⟨g.finite.image _, ?_, ?_⟩
  · rintro _ ⟨s, t, rfl⟩
    obtain ⟨k, p, q⟩ := weight_eq_neg_mul_deriv _ h _ t i
    exact q ▸ neg_ne_zero.mpr (mul_ne_zero p.ne' (g.deriv_ne_zero _ t))
  rw[m, halfTurnParameters, v, neg_sub]
  have a := lift_start e x; have b := turns_at e x
  have d : liftedAngle e x (lo z x) = _ := (dite_eq_left (Framing.start e x).prop).trans a
  have r : liftedAngle e x (hi z x) = _ := (dite_eq_left (Framing.stop e x).prop).trans b
  unfold halfTurns initialFloor; rw[d, r]
  rw[←Int.floor_add_intCast _ (2 * turns e x)]
  congr 2
  push_cast;field_simp;ring

lemma roots_eq_iUnion (g : ∀x, RegularCrossings (halfTurns (liftedAngle e x) θ) (lo z x) (hi z x)) :
    h.roots (direction θ) = ⋃ x, arcRoots e x θ := by
  ext v
  rw[mem_iUnion]
  constructor
  · intro m
    obtain ⟨x, _, ⟨s, p, rfl⟩, rfl⟩ := ArcDiagram.exists_arc e m.1
    have d := (mem_roots_iff_integer _ _ _ p).mp m
    exact ⟨x, _, ⟨⟨p.1.lt_of_ne fun y => (g x).left_noninteger ((show lo _ _ = s from y) ▸ d),
        p.2.lt_of_ne fun y => (g x).right_noninteger ((show hi _ _ = s from y.symm) ▸ d)⟩, d⟩, rfl⟩
  rintro ⟨x, s, t, rfl⟩
  exact (mem_roots_iff_integer _ _ _ (Ioo_subset_Icc_self t.1)).mpr t.2

lemma arcRoots_subset_openArc : arcRoots e x θ ⊆ ArcDiagram.openArc e x := by
  rw[openArc_eq_image];exact Set.image_mono (fun _ v => v.1)

lemma finiteSum.biUnion {I : Type*} [Fintype I] {α : Type*} {s : I→Set α}
    (h : ∀i, (s i).Finite) (j : ∀i j, i ≠ j→ Disjoint (s i) (s j)) (f) :
    finiteSum (⋃i, s i) f = ∑i, finiteSum (s i) f := by
  let k := finite_iUnion h
  have a : k.toFinset=Finset.univ.biUnion (fun i=>(h i).toFinset) := by ext;simp
  simp_rw [finiteSum.eq_sum k, a]
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ => (finiteSum.eq_sum (h _) _).symm
  intro i _ j' _ v
  exact Finset.disjoint_coe.mp (by rw[(h i).coe_toFinset, (h j').coe_toFinset]; exact j _ _ v)

lemma root_sum_eq_twice_twist (g : ∀x, RegularCrossings (halfTurns (liftedAngle e x) θ) (lo z x)
      (hi z x))
    (i : Immersed (curve D)) :
    (h.roots (direction θ)).Finite ∧
    (∀v ∈ h.roots (direction θ), h.rootWeight (direction θ) v ≠ 0) ∧
    finiteSum (h.roots (direction θ)) (signOfPositive ∘ h.rootWeight (direction θ)) =
      2*twistNumber e := by
  rw[roots_eq_iUnion e h g]
  have k := fun x => arcRoot_sum e h x (g x) i
  refine ⟨finite_iUnion fun x => (k x).1, ?_, ?_⟩
  · intro v m;obtain ⟨x, p⟩ := mem_iUnion.mp m
    exact (k x).2.1 _ p
  have dis (x y) : x ≠ y→Disjoint (arcRoots e x θ) (arcRoots e y θ) :=
    fun m => disjoint_left.mpr fun _ u v => m (openArc_unique e (arcRoots_subset_openArc _ _ u)
        (arcRoots_subset_openArc _ _ v))
  rw[finiteSum.biUnion (fun x => (k x).1) dis]
  simp_rw [show ∀x, finiteSum (arcRoots e x θ) _ = _ from fun x => (k x).2.2]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp e.successor (fun x => initialFloor e x θ),
      ←Finset.mul_sum, twistNumber]
  ring

open MeasureTheory

lemma exists_regular_angle :
   ∃θ : ℝ, 0 < (direction θ).1 ∧ ∀x,
      RegularCrossings (halfTurns (liftedAngle e x) θ) (lo z x) (hi z x) := by
  have m : ∃ᵐθ : ℝ ∂volume, θ ∈ Ioo (-(π/2)) (π/2) :=
    frequently_ae_iff.mpr (show volume (Ioo _ _) ≠ 0 from by
      rw[Real.volume_Ioo];exact (ENNReal.ofReal_pos.mpr (by linarith[pi_pos])).ne')
  exact ((m.mono fun _ x => cos_pos_of_mem_Ioo x).and_eventually
    (ae_all_iff.mpr fun x => ae_regularCrossings (continuousOn_liftedAngle e x) (fun _ => differentiableAt_liftedAngle e x))).exists

end

end OAI.Geometry.Skein.SignedMovie.Framing

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Projection.PushOff Lee.Diagram
open scoped _root_.Topology Classical ContDiff

open Set Filter
open scoped _root_.Manifold

open Skein Khovanov Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Framing
open Projection Function
open Khovanov.PlanarDiagram.Height
open ArcDiagram
variable {D : Khovanov.FramedCurve} (e : ColumnSubdivision D)
open Khovanov.DoublePoints Khovanov.RegularProjection

lemma immersed_of_regularDiagram (n : RegularXY D) : Immersed (curve D) := by
  intro v y
  let x := realCoords.symm v
  obtain ⟨g, h⟩ := OrientedStrandChart.exists_chart (show x ∈ D.support from y)
  have w := projectedTangent_ne_zero n g h y
  change xy (tangent (Projection.realFrame (D.frame x))) ≠ 0
  rw[tangent_realFrame g h y, map_smul]
  exact smul_ne_zero (g.positive_det h).ne' (Complex.equivRealProdCLM.map_ne_zero_iff.mpr w)

lemma mem_doublePoints (x y : DiagramSpace) :
    (realCoords x, realCoords y) ∈ doublePoints (curve D) ↔ DoublePoint (D := D) x y := by
  change (_ ∧ _ ∧ (xy (realCoords x)) = xy (realCoords y)) ∧ realCoords x ≠ realCoords y ↔ _
  rw[realCoords_mem_curve, realCoords_mem_curve, show xy (realCoords x) =
      Complex.equivRealProdCLM x.1 from rfl,
     show xy (realCoords y) = Complex.equivRealProdCLM y.1 from rfl,
     Complex.equivRealProdCLM.injective.eq_iff, Ne, realCoords.injective.eq_iff]
  rfl

def orderedDoublePoints (D:Khovanov.FramedCurve) := doublePoints (curve D) ∩ {p|p.1.2.2<p.2.2.2}

lemma orderedDoublePoints_eq_image : orderedDoublePoints D = crossingPair e '' univ := by
   ext ⟨x, y⟩
   obtain ⟨p, rfl⟩ := realCoords.surjective x
   obtain ⟨q, rfl⟩ := realCoords.surjective y
   rw[orderedDoublePoints, mem_inter_iff, mem_doublePoints]
   change DoublePoint (D := D) p q ∧ p.2 < q.2 ↔ _
   rw [←mem_crossings_iff_pair e p q, ArcDiagram.mem_crossings_iff]
   exact ⟨fun ⟨_, i⟩ => ⟨_, trivial, i.symm⟩, fun ⟨_, _, i⟩ => ⟨_, i.symm⟩⟩

lemma doublePoints_eq_union :
   doublePoints (curve D) = orderedDoublePoints D ∪ Prod.swap '' orderedDoublePoints D ∧
      Disjoint (orderedDoublePoints D) (Prod.swap '' orderedDoublePoints D) := by
  refine ⟨ext ?_, disjoint_left.mpr ?_⟩
  · rintro ⟨x, y⟩
    obtain ⟨r, rfl⟩ := realCoords.surjective x
    obtain ⟨s, rfl⟩ := realCoords.surjective y
    rw[mem_doublePoints]
    constructor
    · intro m
      rcases lt_or_gt_of_ne (show r.2≠s.2 from fun u=> m.2 (Prod.ext m.1.2.2 u)) with i|i
      · exact Or.inl ⟨(mem_doublePoints ..).mpr m, i⟩
      exact Or.inr ⟨(realCoords s, realCoords r), ⟨(mem_doublePoints _ _).mpr (doublePoint_symm m),
            i⟩, rfl⟩
    rintro (i|⟨⟨x,y⟩,i,w⟩)
    · exact (mem_doublePoints _ _).mp i.1
    have m : (realCoords s, realCoords r) ∈ doublePoints (curve D) := by
       rw [show realCoords r = y from congrArg Prod.fst w.symm, show realCoords s =
           x from congrArg Prod.snd w.symm]
       exact i.1
    exact doublePoint_symm ((mem_doublePoints s r).mp m)
  rintro _ m ⟨p, h, rfl⟩
  exact lt_asymm (show p.1.2.2 < p.2.2.2 from h.2) m.2

lemma crossingWeight_sign (c : Crossing e) :
   mixedDet (curve D) (curve D) (crossingPair e c) ≠ 0 ∧
   mixedSign (curve D) (curve D) (crossingPair e c) = if c.MirrorPositive then -1 else 1 := by
   let p := (top e c).val; let q := (bot e c).val
   let z := DoublePoints.det (XY (positiveTangent D p)) (XY (positiveTangent D q))
   have u := e.mem (top e c)
   have v := e.mem (bot e c)
   obtain ⟨g, b, d⟩ := tangentDet_shear 0 u v
   have h : Projection.shear 0=.refl .. :=
     ContinuousLinearEquiv.ext (funext fun x => by simp [shear_apply])
   have j: ⇑(Projection.shear 0).symm=id:= by rw [h]; rfl
   have l: shearedCurve D 0=curve D:= by rw[shearedCurve,j, FramedCurve.id_eq]
   have r : mixedDet (curve D) (curve D) (crossingPair e c) =
       ((p.2-q.2)*g)*z := by
      rw [l, show shearedCoords 0 = realCoords from by unfold shearedCoords; rw[h];rfl] at d
      rw [mixedDet, crossingDet]
      change (q.2-p.2)*Framing.det (xy (tangent ((curve D).conormal (realCoords q))))
        (xy (tangent ((curve D).conormal (realCoords p)))) = ((p.2-q.2)*g)*_
      rw [show Framing.det (xy (tangent ((curve D).conormal (realCoords q))))
        (xy (tangent ((curve D).conormal (realCoords p)))) = -(g*z) from
        (neg_eq_iff_eq_neg.mp ((neg_sub ..).trans d))]
      ring
   have t : DoublePoint (D := D) p q := ⟨⟨u, v, c.hits.1⟩, fun n => c.hits.2 (Subtype.ext n)⟩
   have n : z ≠ 0 := tangent_det_ne_zero e.regular t
   have x : 0 < (p.2-q.2)*g := mul_pos (sub_pos.mpr c.bot_lt_top) b
   simp only [mixedSign, comp_apply, r, signOfPositive, mul_pos_iff_of_pos_left x]
   refine ⟨mul_ne_zero x.ne' n, ?_⟩
   simp only [show c.MirrorPositive ↔ ¬0 < z from Iff.rfl]
   by_cases h : 0 < z <;> simp [boolSign, h]

lemma orderedDoublePoints_sum :
   finiteSum (orderedDoublePoints D) (mixedSign (curve D) (curve D)) =
     (negativeCount e : ℤ)-(positiveCount e : ℤ) := by
   rw[orderedDoublePoints_eq_image e, ←finiteSum.reindex (h := mixedSign _ _)
       (f := fun c : Crossing e => if c.MirrorPositive then -1 else 1)
         (finite_univ) ((crossingPair_injective e).injOn.bijOn_image)
           (fun c _ => (crossingWeight_sign e c).2.symm)]
   rw [finiteSum.eq_sum finite_univ, show (finite_univ (α := Crossing e)).toFinset = Finset.univ by ext;simp]

   let f := fun c : Crossing e => (if ¬c.MirrorPositive then (1 : ℤ) else 0)-
                              (if c.MirrorPositive then 1 else 0)
   rw[Finset.sum_congr (g := f) rfl (by intro;unfold f;split <;> simp_all)]
   unfold f
   rw[Finset.sum_sub_distrib, ←Finset.sum_filter, ←Finset.sum_filter]
   simp [negativeCount, positiveCount]

lemma doublePoints_sum :
   (doublePoints (curve D)).Finite ∧
   (∀p ∈ doublePoints (curve D), mixedDet (curve D) (curve D) p ≠ 0) ∧
   finiteSum (doublePoints (curve D)) (mixedSign (curve D) (curve D)) =
      2 * ((negativeCount e : ℤ)-(positiveCount e : ℤ)) := by
   have i : (orderedDoublePoints D).Finite := orderedDoublePoints_eq_image e ▸ finite_univ.image _
   have j : ∀p ∈ orderedDoublePoints D, mixedDet (curve D) (curve D) p ≠ 0 := by
       rw[orderedDoublePoints_eq_image e]
       rintro _ ⟨_, _, rfl⟩
       exact (crossingWeight_sign e _).1
   obtain ⟨k, c⟩ := doublePoints_eq_union (D := D)
   rw[k, finiteSum.union i (i.image _) c]
   refine ⟨i.union (i.image _), ?_, ?_⟩
   · rintro x (m|⟨y,n,rfl⟩)
     · exact j x m
     · rw[←mixedDet_swap];exact j y n
   simp only [←finiteSum.reindex i (Prod.swap_injective.injOn.bijOn_image)
     (f := mixedSign (curve D) (curve D))
     (h := mixedSign (curve D) (curve D)) (fun p _ => congrArg signOfPositive (mixedDet_swap ..)),
      orderedDoublePoints_sum e, two_mul]

theorem framingNumber_eq_correctedWrithe :
   (curve D).framingNumber = framingShift e := by
   obtain ⟨θ, y, g⟩ := exists_regular_angle e
   have l := regular_curve D e.compact
   have u := immersed_of_regularDiagram e.regular
   obtain ⟨h⟩ := exists_frameExtension l
   obtain ⟨f, n, r⟩ := root_sum_eq_twice_twist e h g u
   obtain ⟨b, d, v⟩ := doublePoints_sum e
   exact mul_left_cancel₀ (two_ne_zero' ℤ) ((framingNumber_formula h y
         ⟨l, zeroOffSupport_curve _⟩ u b d f n).trans
      (by rw[r,v,framingShift, mul_add]))

theorem framingNumber_shear (a : ℝ) : (shearedCurve D a).framingNumber = framingShift e := by
   let f := fun t : ℝ=>⇑(Projection.shear (t*a)).symm
   have d : DiffeomorphismFamily f :=
     ⟨fun _ => smoothFamily_shear_symm.invertible _, smoothFamily_shear_symm.smooth.comp
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)⟩
   let U := pullbackMovie (curve D) (Function.uncurry f)
   have b:U.ZeroOffSupport:= fun _ u=>by dsimp [U,pullbackMovie];rw[zeroOffSupport_curve _ _ u];rfl
   have B : U.slice 0 = curve D := by
     unfold U;rw[slice_pullbackMovie _ d.smooth,
        show (fun v=>uncurry f (0,v))=id from funext fun _=>by simp [f,shear_symm_apply],FramedCurve.id_eq]
   have J:U.slice 1=shearedCurve D a:= by unfold U;rw[slice_pullbackMovie _ d.smooth];simp [shearedCurve,f]
   have x :=
     PushOff.framingNumber_invariant (show regularOnSlab U 0 1 from fun _ _ => regular_pullbackMovie
         (regular_curve D e.compact) d _)
     zero_lt_one b (B ▸ ⟨regular_curve _ e.compact, zeroOffSupport_curve _⟩)
     (J ▸ ⟨regular_shearedCurve D a e.compact, zeroOffSupport_shearedCurve D a⟩)
   rw[B, J, framingNumber_eq_correctedWrithe e] at x
   exact x.symm

end

end OAI.Geometry.Skein.SignedMovie.Framing
