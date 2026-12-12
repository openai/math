import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import OAI.Analysis.FunctionSimplex
import OAI.Geometry.Skein.GradedTrace

/-!
Sweeping an oval gives an auxiliary torus with two sector presentations related by angular exchange.
Its closed evaluation is twice the vacuum class.
-/

namespace OAI.Geometry.Skein.Tube.AuxiliaryTorus

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut
open Sector

noncomputable section
section
open Sector.Meridian Sector.Meridian.Arc
open _root_.OAI.Geometry.Skein.Sector.Meridian.PhasedBoundaryLink (locus)

namespace DepthProfile

def center := π/2

def core := 2*π/3

def brim := 5*π/6

lemma core_pos : 0 < core := by unfold core; positivity

lemma center_pos : 0 < center := by unfold center; positivity

lemma center_lt_core : center < core := by unfold core center; linarith [Real.pi_pos]

lemma brim_lt : brim < π := by unfold brim; linarith [Real.pi_pos]

lemma core_lt : core < brim := by unfold core brim; linarith [Real.pi_pos]

lemma brim_pos : 0 < brim := lt_trans core_pos core_lt

def radiusSq := brim^2-core^2

lemma radiusSq_pos : 0 < radiusSq := by unfold radiusSq; nlinarith [core_lt, core_pos]

def endpointValue : ℝ := expNegInvGlue radiusSq

lemma endpointValue_pos : 0 < endpointValue := expNegInvGlue.pos_of_pos radiusSq_pos

private def argument (t : ℝ) := (t-center)^2-core^2

private abbrev scale := (4*endpointValue)⁻¹

lemma scale_pos : 0 < scale := by have := endpointValue_pos; positivity

def depth (t : ℝ) : ℝ := scale*expNegInvGlue (argument t)

lemma depth_nonneg (t : ℝ) : 0 ≤ depth t := mul_nonneg scale_pos.le (expNegInvGlue.nonneg _)

@[fun_prop] lemma smooth : ContDiff ℝ ∞ depth := by
  unfold depth argument; exact contDiff_const.mul (expNegInvGlue.contDiff.comp (((contDiff_id.sub contDiff_const).pow _).sub contDiff_const))

private lemma top_eval : scale * endpointValue = (1 : ℝ)/4 := by
  unfold scale; field_simp [endpointValue_pos.ne']

private lemma top_left : argument (center-brim) = radiusSq := by unfold argument radiusSq; ring

private lemma top_right : argument (center+brim) = radiusSq := by unfold argument radiusSq; ring

lemma depth_at_left : depth (center-brim) = 1/4 := by unfold depth; rw [top_left]; exact top_eval

lemma depth_at_right : depth (center+brim) = 1/4 := by unfold depth; rw [top_right]; exact top_eval

lemma depth_lt_iff {x} : depth x < 1/4 ↔ |x-center| < brim := by
  have k : ∀ x : ℝ, expNegInvGlue x < endpointValue ↔ x < radiusSq := by
    intro x; constructor
    · intro h; by_contra! v; exact h.not_ge (expNegInvGlue.monotone v)
    intro h; by_cases j : x ≤ 0
    · simp only [expNegInvGlue.zero_of_nonpos j]; exact endpointValue_pos
    have d := lt_of_not_ge j; unfold endpointValue expNegInvGlue; rw [ite_eq_right j, ite_eq_right radiusSq_pos.not_ge, Real.exp_lt_exp, neg_lt_neg_iff]; exact (inv_lt_inv₀ radiusSq_pos d).mpr h
  rw [depth, ←top_eval, mul_lt_mul_iff_right₀ scale_pos, k]
  unfold argument radiusSq; rw [sub_lt_sub_iff_right]; constructor <;> (intro h; nlinarith [brim_pos, sq_abs (x-center), abs_nonneg (x-center)])

lemma depth_le_iff {x} : depth x ≤ 1/4 ↔ x ∈ Icc (center-brim) (center+brim) := by
  have k : ∀ x : ℝ, expNegInvGlue x ≤ endpointValue ↔ x ≤ radiusSq := by
    intro x; refine ⟨fun h => ?_, fun h => expNegInvGlue.monotone h⟩
    by_contra! v; have d := radiusSq_pos.trans v; unfold endpointValue expNegInvGlue at h
    rw [ite_eq_right d.not_ge, ite_eq_right radiusSq_pos.not_ge, Real.exp_le_exp,
        neg_le_neg_iff] at h
    exact h.not_gt ((inv_lt_inv₀ d radiusSq_pos).mpr v)
  rw [depth, ←top_eval, mul_le_mul_iff_right₀ scale_pos, k]
  unfold argument radiusSq; rw [sub_le_sub_iff_right]; constructor
  · intro h
    exact ⟨by nlinarith [brim_pos], by nlinarith [brim_pos]⟩
  intro ⟨h, d⟩; nlinarith

lemma depth_eventually_zero {x : ℝ} (h : x ∈ Ioo (center-core) (center+core)) :
    depth =ᶠ[𝓝 x] 0 := by
  filter_upwards [isOpen_Ioo.mem_nhds h] with y p
  change scale*expNegInvGlue (argument y) = 0; rw [expNegInvGlue.zero_of_nonpos, mul_zero]
  unfold argument; nlinarith [p.1, p.2]

lemma deriv_nz {x} (h : depth x = (1 : ℝ)/4) : deriv depth x ≠ 0 := by
  have i : 0 < argument x := by
    by_contra! v; unfold depth at h; rw [expNegInvGlue.zero_of_nonpos v, mul_zero] at h; norm_num at h
  have y : x ≠ center := by intro e; rw [argument,e] at i; nlinarith [core_pos]
  have k := ((((hasDerivAt_id x).sub_const center).pow 2).sub_const (core^2))
  have d : deriv expNegInvGlue (argument x)=(argument x)⁻¹ ^2*expNegInvGlue (argument x) := by simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (argument x)).deriv
  have α : DifferentiableAt ℝ expNegInvGlue (argument x) :=
    (show ContDiff ℝ ∞ expNegInvGlue from expNegInvGlue.contDiff).differentiable (by simp) _
  have β :
      HasDerivAt depth (scale*(deriv expNegInvGlue (argument x)*(↑(2 : ℕ)*(id x-center)^(2-1 :
              ℕ)*1))) x :=
    HasDerivAt.const_mul scale (α.hasDerivAt.comp x k)
  rw [β.deriv, d]; simp [i.ne', endpointValue_pos.ne', sub_ne_zero.mpr y, (expNegInvGlue.pos_of_pos i).ne']

end DepthProfile

open _root_.OAI.Geometry.Skein.ProductCharts (axes)
namespace FramedOval
local notation "Q" => Euclidean 2
abbrev E := ℝ × Q

abbrev L := Euclidean 1

def turn : Q ≃L[ℝ] Q :=
  axes.trans (((ContinuousLinearEquiv.neg (R := ℝ) (M := ℝ)).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)).trans axes.symm)

lemma turn_apply (p : Q) : axes (turn p) = (-p 0, p 1) := axes.apply_symm_apply _

lemma turn_det : turn.toContinuousLinearMap.det < 0 := by
  let A :=
    ((ContinuousLinearEquiv.neg (R := ℝ) (M := ℝ)).prodCongr
        (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousLinearMap
  have h : turn.toContinuousLinearMap.det = A.det := Manifold.SupportedIsotopy.det_conj axes.symm A
  let N := (ContinuousLinearEquiv.neg (R := ℝ) (M := ℝ)).toContinuousLinearMap
  rw [h, show A = ContinuousLinearMap.prodMap N (ContinuousLinearMap.id ℝ ℝ) from rfl,
      Manifold.SupportedIsotopy.det_prod]
  change N.toLinearMap.det*LinearMap.det (LinearMap.id : ℝ→ₗ[ℝ] ℝ) < _
  simp [LinearMap.det_ring, N]

private abbrev endpointFrame := turn.symm.trans (basisOn false)

private def orient :=
  Classical.choice (LinearAlgebra.PositiveDet.toMatrix.exists_path
      endpointFrame.toContinuousLinearMap (by
  change _ < LinearMap.det (((basisOn false).toContinuousLinearMap.toLinearMap) ∘ₗ _)
  rw (transparency := .default) [LinearMap.det_comp _ turn.symm.toContinuousLinearMap.toLinearMap]; exact mul_pos_of_neg_of_neg basisOn_det ((LinearEquiv.det_coe_symm turn.toLinearEquiv).symm ▸ inv_lt_zero.mpr turn_det)))

abbrev framePath := orient.path

private def angleCoord : E→L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _

private def normalCoords : E→L[ℝ] (ℝ × ℝ) :=
  axes.toContinuousLinearMap.comp (ContinuousLinearMap.snd ..)

private def firstCoord := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp normalCoords

private def secondCoord := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp normalCoords

private def equations (p : E) : Euclidean 2 :=
  axes.symm (firstCoord p*firstCoord p+DepthProfile.depth p.1-1/4, secondCoord p)

private def frameTime (p : E) := -4*firstCoord p

def normalFrame (p : E) := framePath (frameTime p)

def definingMap (p : E) := normalFrame p (equations p)

private lemma smooth_normalFrame : ContDiff ℝ ∞ normalFrame :=
  orient.smooth.comp (contDiff_const.mul firstCoord.contDiff)

private lemma smooth_equations : ContDiff ℝ ∞ equations :=
  axes.symm.contDiff.comp (((((firstCoord.contDiff.mul firstCoord.contDiff).add
          (DepthProfile.smooth.comp contDiff_fst)).sub contDiff_const)).prodMk secondCoord.contDiff)

@[fun_prop] lemma smooth : ContDiff ℝ ∞ definingMap := smooth_normalFrame.clm_apply smooth_equations

private lemma injective_normalFrame (p : E) : Injective (normalFrame p) := by
  rw [show ((normalFrame p) : Q→Q) = _ from funext
      (LinearAlgebra.PositiveDet.toMatrix.equivOfDetPos_apply (normalFrame p)
        (orient.det_pos _) )|>.symm]
  exact (LinearAlgebra.PositiveDet.toMatrix.equivOfDetPos _ _).injective

lemma form_zero_iff (p : E) :
    definingMap p = 0 ↔ (p.2 0)^2+DepthProfile.depth p.1 = 1/4 ∧ p.2 1 = 0 := by
 rw [definingMap, map_eq_zero_iff _ (injective_normalFrame p), equations, map_eq_zero_iff _ axes.symm.injective]; change ((p.2 0 *p.2 0+ _-_, p.2 1) = _) ↔ _
 rw [Prod.ext_iff, pow_two]; exact and_congr sub_eq_zero Iff.rfl

private lemma fderiv_equations (p v : E) :
    fderiv ℝ equations p v = axes.symm (2*p.2 0*v.2 0+deriv DepthProfile.depth p.1*v.1, v.2 1) := by
  let B := angleCoord.smulRight (deriv DepthProfile.depth p.1)
  have q : HasFDerivAt (DepthProfile.depth ∘ Prod.fst) B p := by
    have r :=
      ((DepthProfile.smooth.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p
        angleCoord.hasFDerivAt
    exact r.congr_fderiv (ContinuousLinearMap.ext (fun x => by simp [B, angleCoord]))
  let R :=
    axes.symm.toContinuousLinearMap.comp (( (firstCoord.smulRight (firstCoord p) +
            (firstCoord p) • firstCoord + B)).prod secondCoord)
  have i :
      HasFDerivAt (fun (x : E) => firstCoord x*firstCoord x+DepthProfile.depth x.1-1/4)
        (firstCoord.smulRight (firstCoord p) + (firstCoord p) • firstCoord + B) p := by
    refine ((((firstCoord.hasFDerivAt.mul firstCoord.hasFDerivAt).add q).sub_const _).congr_fderiv
        ?_)
    refine ContinuousLinearMap.ext ?_; intro x; simp; ring
  have z : HasFDerivAt equations R p :=
    axes.symm.hasFDerivAt.comp p (i.prodMk secondCoord.hasFDerivAt)
  rw [z.fderiv]
  apply congrArg axes.symm
  change (firstCoord v * firstCoord p + (firstCoord p)*(firstCoord v)+ B v, secondCoord v) = _
  ext
  · change v.2 0*p.2 0+p.2 0*v.2 0+v.1*(deriv DepthProfile.depth p.1) = 2*p.2 0*v.2 0+_; ring
  · rfl

lemma fderiv_definingMap (p v : E) (h : definingMap p = 0) :
    (fderiv ℝ definingMap p) v = normalFrame p (axes.symm
        (2*p.2 0*v.2 0+deriv DepthProfile.depth p.1*v.1, v.2 1)) := by
  have q : equations p = 0 := (map_eq_zero_iff _ (injective_normalFrame p)).mp h
  rw [←fderiv_equations]; unfold definingMap; rw [fderiv_clm_apply (smooth_normalFrame.differentiable (by simp) p) (smooth_equations.differentiable (by simp) p), q]; simp
-- Geometry as flattened sheet.
private def lineEquiv : ℝ ≃L[ℝ] L := ContinuousLinearEquiv.ofFinrankEq (by simp [L, Euclidean])

private lemma iso {p : E} (h : definingMap p = 0) : ∃ f : E → SliceModel 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, SliceModel 1) ∞ f p ∧ Prod.snd ∘ f = definingMap := by
  have pick (J : E→L[ℝ] ℝ) (e : ∀ x : E, J x = 0 → (fderiv ℝ definingMap p) x = 0 → x = 0) :
      ∃ f : E → SliceModel 1, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, SliceModel 1) ∞ f p ∧ Prod.snd ∘ f =
        definingMap := by
    let j := lineEquiv.toContinuousLinearMap.comp J; let f := fun x : E => (j x, definingMap x)
    have d : ContDiff ℝ ∞ f := j.contDiff.prodMk smooth
    let R := j.prod (fderiv ℝ definingMap p)
    have q : fderiv ℝ f p = R :=
      (j.hasFDerivAt.prodMk ((smooth.differentiable (by simp) p).hasFDerivAt)).fderiv
    have k : Injective R.toLinearMap :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x h => e x
            ((map_eq_zero_iff _ lineEquiv.injective).1 (congrArg Prod.fst h))
            (congrArg Prod.snd h)))
    refine ⟨f, Manifold.isLocalDiffeomorphAt_of_invertible_fderiv
        (Eventually.of_forall (fun y => d.contDiffAt)) ?_, rfl⟩
    exact ⟨(LinearEquiv.ofBijective R.toLinearMap ⟨k,
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [E, Euclidean])).mp
            k⟩).toContinuousLinearEquiv, q.symm⟩
  have s :
      ∀ x, fderiv ℝ definingMap p x = 0 → 2*p.2 0*x.2 0+deriv DepthProfile.depth p.1*x.1 = 0 ∧
        x.2 1 = 0 := by
    intro x; rw [fderiv_definingMap _ _ h, map_eq_zero_iff _ (injective_normalFrame p), map_eq_zero_iff _ axes.symm.injective]; exact Prod.ext_iff.mp
  by_cases v : p.2 0 = 0
  · have d : deriv DepthProfile.depth p.1 ≠ 0 :=
      DepthProfile.deriv_nz (by simpa [v] using ((form_zero_iff p).mp h).1)
    refine pick firstCoord (fun x l h' => ?_)
    obtain ⟨r, i⟩ := s x h'
    refine Prod.ext (by simpa [v, d] using r) ((map_eq_zero_iff _ axes.injective).1 (Prod.ext l i))
  refine pick angleCoord (fun x t h' => ?_)
  obtain ⟨r, i⟩ := s x h'; change x.1 = 0 at t
  refine Prod.ext t ((map_eq_zero_iff _ axes.injective).1
      (Prod.ext (show x.2 0 = 0 from by simpa [v, t] using r) i))

open Classical in
def oval : FramedSubmanifold E E 1 where
  support := {x|definingMap x=0}
  frame x := if definingMap x = 0 then fderiv ℝ definingMap x else 0
  frame_zero_off_support _ h := ite_eq_right h
  exists_flattening_chart _ h := by
    obtain ⟨f, ⟨φ, t, w⟩, q⟩ := iso h; refine ⟨φ, t, fun y i => ?_⟩; have l : (φ y).2 = definingMap y := ((congrArg Prod.snd (w i)).symm).trans (congrFun q y)
    refine ⟨l ▸ Iff.rfl, fun k => ?_⟩; rw [ite_eq_left (show _ = _ from k), tangent, mfderiv_eq_fderiv]
    have d := mdifferentiableAt_iff_differentiableAt.mp (φ.mdifferentiableAt (by simp) i) |>.hasFDerivAt
    refine (((Skein.normalProjection 1).hasFDerivAt.comp y d).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [φ.open_source.mem_nhds i] with z c; exact ((congrFun q z).symm).trans (congrArg Prod.snd (w c))

lemma mem_oval {p : E} : p ∈ oval.support ↔ (p.2 0)^2+DepthProfile.depth p.1 = 1/4 ∧ p.2 1 = 0 :=
  form_zero_iff p

open DepthProfile

lemma range_t {p : E} (h : p ∈ oval.support) : p.1 ∈ Icc (DepthProfile.center-brim) (DepthProfile.center+brim) :=
  depth_le_iff.mp (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (mem_oval.mp h).1.le)

private lemma norm_eq_abs_fst (u:Q) (h:u 1=0) : ‖u‖ = |u 0| := by
  have d : u = EuclideanSpace.single 0 (u 0) := axes.injective (Prod.ext (by change u 0 = _; simp) (by change u 1 = (EuclideanSpace.single 0 (u 0)) 1; simp [h]))
  refine (congrArg norm d).trans ?_; simp

lemma height_v {p : E} (h : p ∈ oval.support) : ‖p.2‖ ≤ 1/2 := by
  rw [norm_eq_abs_fst p.2 (mem_oval.mp h).2]; nlinarith [mem_oval.mp h|>.1, abs_nonneg (p.2 0), sq_abs (p.2 0), depth_nonneg p.1]

lemma compact_oval : IsCompact oval.support :=
  (isCompact_Icc.prod (isCompact_closedBall (0 : Q) (1/2))).of_isClosed_subset
    (isClosed_eq FramedOval.smooth.continuous continuous_const)
    (fun _ i => ⟨range_t i, mem_closedBall_zero_iff.mpr (height_v i)⟩)

lemma locus_fst (s : Bool) : (locus s) 0 = if s then (1 : ℝ)/2 else -(1 : ℝ)/2 := by
  cases s<;> simp [locus, ParallelTori.coord, ParallelTori.axis]; ring

lemma locus_snd (s : Bool) : (locus s) 1 = 0 := by simp [locus, ParallelTori.coord]

lemma mem_straight_part {r : ℝ} (p : r ∈ Ioo (DepthProfile.center-DepthProfile.core) (DepthProfile.center+DepthProfile.core))
    (z : Q) :
    (r, z) ∈ oval.support ↔ ∃ s, z = locus s := by
  have l : depth r = 0 := (depth_eventually_zero p).self_of_nhds
  rw [mem_oval]; change ((z 0)^2+depth r = 1/4 ∧ z 1 = 0) ↔ _; rw [l]; constructor
  · rintro ⟨a, v⟩
    have k (s : Bool) (h : z 0 = (locus s) 0) : z = locus s :=
      axes.injective (Prod.ext h (v.trans (locus_snd s).symm))
    by_cases d : z 0 < 0
    · refine ⟨false, k false ?_⟩; rw [locus_fst]; simp only [Bool.false_eq_true,↓reduceIte]; nlinarith
    refine ⟨true, k true ?_⟩; rw [locus_fst]; simp only [↓reduceIte]; nlinarith
  rintro ⟨s, rfl⟩; refine ⟨?_, locus_snd s⟩; cases s <;> (rw [locus_fst]; norm_num)

lemma frame_straight_part {r : ℝ} (p : r ∈ Ioo (DepthProfile.center-DepthProfile.core)
      (DepthProfile.center+DepthProfile.core)) (s : Bool) (u : E) :
    oval.frame (r, locus s) u = basisOn s u.2 := by
  have h : definingMap (r, locus s) = 0 := (mem_straight_part p (locus s)).mpr ⟨s, rfl⟩
  rw [show oval.frame (r, locus s) = _ from (show oval.frame (r, locus s) = fderiv ℝ definingMap (r, locus s) from ite_eq_left h), fderiv_definingMap _ _ h]; change (normalFrame (r, locus s)) (axes.symm (2*locus s 0*u.2 0+deriv depth r*u.1, u.2 1)) = _
  have j : deriv depth r = 0 :=
    ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (depth_eventually_zero p)).deriv
  rw [locus_fst, j, zero_mul, add_zero]
  unfold normalFrame frameTime; change framePath (-4*locus s 0) _ = _; rw [locus_fst, framePath]
  cases s <;> rw [orient.eq_clamp]
  · norm_num; rw [orient.at_one]; change basisOn false (turn.symm _) = _; apply congrArg; apply turn.injective; rw [turn.apply_symm_apply]; apply axes.injective; rw [axes.apply_symm_apply, turn_apply]
  norm_num; rw [orient.at_zero]; apply axes.injective; exact axes.apply_symm_apply _

end FramedOval

open DepthProfile

private def angleChart :
    Manifold.SmoothPartialEquiv FramedOval.E SolidTorusModel FramedOval.E OpenSolidTorus := by

 let a := Arc.chart center; let b := refl (Euclidean 2) (Euclidean 2)
 refine {
   __ := a.toPartialEquiv.prod b.toPartialEquiv
   open_source := a.open_source.prod b.open_source
   open_target := a.open_target.prod b.open_target
   contMDiffOn_toFun := ?_
   contMDiffOn_invFun := ?_ }
 · have h := a.contMDiffOn.prodMap b.contMDiffOn
   rw [←modelWithCornersSelf_prod, ←modelWithCornersSelf_prod] at h; convert! h using 1; exact chartedSpaceSelf_prod.symm
 have h := a.symm.contMDiffOn.prodMap b.symm.contMDiffOn
 rw [←modelWithCornersSelf_prod, ←modelWithCornersSelf_prod] at h; convert! h using 1; exact chartedSpaceSelf_prod.symm

lemma mem_angleChart_iff (p : FramedOval.E) :
    p ∈ angleChart.source ↔ p.1 ∈ Arc.angleDomain DepthProfile.center :=
  and_iff_left trivial

lemma source_subset : FramedOval.oval.support ⊆ angleChart.source := by
 rintro ⟨x, u⟩ p; refine (mem_angleChart_iff _).mpr ?_
 have h : x ∈ Icc (DepthProfile.center-brim) (DepthProfile.center+brim) := FramedOval.range_t p; change x ∈ _
 exact ⟨by linarith [brim_lt, h.1], by linarith [brim_lt, h.2]⟩

def ovalLink : FramedSubmanifold SolidTorusModel OpenSolidTorus 1 :=
  FramedOval.oval.pushforward angleChart

lemma support_ovalLink : ovalLink.support = angleChart '' FramedOval.oval.support := by
  change angleChart '' (angleChart.source ∩ _) = _; rw [inter_eq_right.mpr source_subset]

lemma compact : IsCompact ovalLink.support := by
  rw [support_ovalLink]; exact FramedOval.compact_oval.image_of_continuousOn (angleChart.continuousOn.mono source_subset)

def framedLink {R : ℝ} (v : 1/2 < R) : BoundaryLink R where
  link := ovalLink
  support_subset := by
    rw [support_ovalLink]; rintro _ ⟨p, h, rfl⟩; exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (FramedOval.height_v h) v)
  closed := AuxiliaryTorus.compact.isClosed

lemma mem_angleChart {x : ℝ} (v : x ∈ Ioo (DepthProfile.center-DepthProfile.core) (DepthProfile.center+DepthProfile.core))
    (u) :
    (x, u) ∈ angleChart.source := by
 rw [mem_angleChart_iff]; change x ∈ _; have k := lt_trans DepthProfile.core_lt DepthProfile.brim_lt
 exact ⟨by linarith [v.1], by linarith [v.2]⟩

lemma mem_ovalLink {x : ℝ} (v : x ∈ Ioo (DepthProfile.center-DepthProfile.core) (DepthProfile.center+DepthProfile.core)) (u) :
    (Circle.exp x, u) ∈ ovalLink.support ↔ ∃ s, u = locus s :=
  (FramedOval.oval.mem_pushforward_apply angleChart (mem_angleChart v u)).trans
    (FramedOval.mem_straight_part v u)

lemma frame_ovalLink {x : ℝ} (v : x ∈ Ioo (DepthProfile.center-DepthProfile.core) (DepthProfile.center+DepthProfile.core))
    (s : Bool) (u : SolidTorusModel) :
    ovalLink.frame (Circle.exp x, locus s) u = basisOn s u.2 := by
 obtain ⟨a, rfl⟩ := (angleChart.tangentIso (mem_angleChart v (locus s))).surjective u
 refine ((FramedOval.oval.pushforward_frame_apply angleChart (mem_angleChart v (locus s)) a).trans
     (FramedOval.frame_straight_part v s a)).trans ?_
 change _ = basisOn s (angleChart.tangent (x, locus s) a).2
 let D := (x, locus s)
 have j := PhasedBoundaryLink.pr_smooth.mdifferentiable (by simp)
 have k :
     mfderiv 𝓘(ℝ, FramedOval.E) (𝓡 2) ((Prod.snd : OpenSolidTorus→Euclidean 2) ∘ angleChart) D =
       ContinuousLinearMap.snd ℝ ℝ (Euclidean 2) := by
   rw [mfderiv_eq_fderiv]; exact (ContinuousLinearMap.snd ℝ ℝ (Euclidean 2)).hasFDerivAt.fderiv
 rw [mfderiv_comp _ (j _) (angleChart.mdifferentiableAt (by simp) (mem_angleChart v (locus s))),
     PhasedBoundaryLink.mfderiv_snd] at k
 exact congrArg (basisOn s) (DFunLike.congr_fun k a).symm

lemma angle_omitted : Circle.exp (DepthProfile.center+π) ∉ Prod.fst '' ovalLink.support := by
 rw [support_ovalLink]; rintro ⟨_, ⟨p, k, rfl⟩, e⟩
 have j := (mem_angleChart_iff p).mp (source_subset k)
 have w : Circle.exp (p.1-DepthProfile.center) = Circle.exp π := by
   rw [show (π : ℝ) = DepthProfile.center+π-DepthProfile.center by ring, Circle.exp_sub, Circle.exp_sub]; exact congrArg (·/Circle.exp center) (show Circle.exp p.1 = _ from e)
 have q : p.1-DepthProfile.center = π := by
   have h := congrArg (fun x : Circle => Complex.arg (x : ℂ)) w
   rw [Circle.arg_exp, Circle.arg_exp] at h
   · exact h
   · linarith [Real.pi_pos]
   · linarith
   · linarith [show _ < _ from j.1]
   · linarith [show _ < _ from j.2]
 linarith [show _ < _ from j.2]

end

open DepthProfile Sector.Meridian
open _root_.OAI.Geometry.Skein.ProductCharts (axes)
namespace Parametrization

private def re (x : Circle) := (x : ℂ).re

private def im (x : Circle) := (x : ℂ).im

private def angle (x : Circle) := DepthProfile.center+brim*re x

private def halfWidth (x : ℝ) := √(1/4-DepthProfile.depth x)

private def ordinate (x : Circle) := if 0 ≤ im x then halfWidth (angle x) else -halfWidth (angle x)

private lemma re_sq_add_im_sq (x) : (re x)^2+(im x)^2 = 1 := by
  have p := Complex.normSq_eq_norm_sq (x : ℂ); rw [Circle.norm_coe, Complex.normSq_apply] at p
  unfold re im; nlinarith [p]

private lemma angle_mem (x) : angle x ∈ Icc (DepthProfile.center-brim) (DepthProfile.center+brim) := by
  have p : |re x| ≤1 := by nlinarith [re_sq_add_im_sq x,abs_nonneg (re x),sq_abs (re x)]
  unfold angle; exact ⟨by nlinarith [abs_le.mp p|>.1, brim_pos], by nlinarith [abs_le.mp p|>.2, brim_pos]⟩

private lemma halfWidth_zero {x} (h : im x = 0) : halfWidth (angle x) = 0 := by
  have p : re x^2=1:=by simpa [h] using re_sq_add_im_sq x
  by_cases k : re x < 0
  · simp only
      [show re
        x=-1 from by nlinarith, angle, mul_neg, mul_one, ←sub_eq_add_neg, halfWidth, depth_at_left, sub_self, Real.sqrt_zero]
  simp [halfWidth, angle, show re x = 1 from by nlinarith, depth_at_right]

private lemma continuous_ordinate : Continuous ordinate := by
  have k : Continuous (halfWidth ∘ angle) := Real.continuous_sqrt.comp (continuous_const.sub (DepthProfile.smooth.continuous.comp (show Continuous angle from by unfold angle re; fun_prop)))
  exact Continuous.if_le k k.neg continuous_const (Complex.continuous_im.comp
      continuous_subtype_val) (fun x h => show halfWidth (angle x) =
      -halfWidth (angle x) from (by rw [halfWidth_zero h.symm, neg_zero]))

private lemma ordinate_sq (x) : ordinate x^2 = 1/4-DepthProfile.depth (angle x) := by
  have h := Real.sq_sqrt (sub_nonneg.mpr (depth_le_iff.mpr (angle_mem x)))
  unfold ordinate halfWidth; split_ifs
  · exact h
  simpa using h

private lemma halfWidth_pos {x} (h : im x < 0) : 0 < halfWidth (angle x) := by
  have e := depth_lt_iff (x := angle x)
  refine Real.sqrt_pos.mpr (sub_pos.mpr (e.mpr (abs_lt.mpr ?_)))
  have p : (re x)^2<1 := by nlinarith [re_sq_add_im_sq x]
  have t : -1<re x := by nlinarith
  have k : re x<1 := by nlinarith
  unfold angle; constructor <;> nlinarith [brim_pos]

private lemma ordinate_neg_iff (x) : ordinate x < 0 ↔ im x < 0 := by
 by_cases k : im x < 0 <;> simp only [ordinate]
 · rw [ite_eq_right k.not_ge]; exact ⟨fun _ => k, fun _ => neg_lt_zero.mpr (halfWidth_pos k)⟩
 rw [ite_eq_left (le_of_not_gt k)]; exact iff_of_false (Real.sqrt_nonneg _).not_gt k

private def arc (x : Circle) : FramedOval.oval.support := by
  refine ⟨(angle x, axes.symm (ordinate x, 0)), FramedOval.mem_oval.mpr ?_⟩
  simp [ordinate_sq]

private lemma injective_arc : Injective arc := by
  intro x y p; have e : angle x = angle y := congrArg (fun z : FramedOval.oval.support => z.val.1) p
  have s : re x = re y := mul_left_cancel₀ brim_pos.ne' (add_left_cancel e)
  have v : axes.symm (ordinate x, 0) = axes.symm (ordinate y, 0) :=
    congrArg (fun z : FramedOval.oval.support => z.val.2) p
  have t : ordinate x = ordinate y := congrArg Prod.fst (axes.symm.injective v)
  have a : im x<0 ↔ im y<0 := by rw [←ordinate_neg_iff,←ordinate_neg_iff,t]
  refine Subtype.ext (Complex.ext s ?_)
  change im x = im y; have w : (im x)^2 = (im y)^2 := add_left_cancel (a := (re y)^2) (by nth_rw 1 [←s]; rw [re_sq_add_im_sq, re_sq_add_im_sq])
  by_cases j : im x < 0
  · nlinarith [a.mp j]
  nlinarith [mt a.mpr j]

private lemma surjective_arc : Surjective arc := by
  rintro ⟨x, p⟩
  let k := (x.1-DepthProfile.center)/brim
  have g : x.1 = DepthProfile.center+brim*k := by unfold k; field_simp [brim_pos.ne']; ring
  let i := √(1-k^2)
  have j : |k| ≤1 := by
    have h := FramedOval.range_t p; rw [g] at h
    exact abs_le.mpr ⟨by nlinarith [brim_pos, h.1], by nlinarith [brim_pos, h.2]⟩
  have h : i^2 = 1-k^2 := Real.sq_sqrt (by nlinarith [abs_le.mp j|>.1, abs_le.mp j|>.2])
  let y : ℝ := if 0 ≤ x.2 0 then i else -i
  have s : k^2+y^2=1 := by unfold y; split<;> nlinarith
  let z : Circle := ⟨⟨k, y⟩, mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_def, Complex.normSq_apply]; simp; nlinarith)⟩
  have f : angle z = x.1 := g.symm
  have t : ordinate z^2=(x.2 0)^2 := by rw [ordinate_sq,f]; linarith [FramedOval.mem_oval.mp p|>.1]
  suffices d : ordinate z = x.2 0 from ⟨z, Subtype.ext (Prod.ext f (show axes.symm (ordinate z, 0) = x.2 from axes.injective (by rw [axes.apply_symm_apply]; exact Prod.ext d (FramedOval.mem_oval.mp p|>.2|>.symm))))⟩
  by_cases c : 0 ≤ x.2 0
  · have β : ¬ ordinate z < 0 := mt (ordinate_neg_iff z).mp (show ¬ y < 0 from (by unfold y; rw [ite_eq_left c]; exact (Real.sqrt_nonneg _).not_gt))
    nlinarith
  have a : depth x.1<1/4 := by nlinarith [FramedOval.mem_oval.mp p|>.1]
  have w : |k|<1 := by
    have r := depth_lt_iff.mp a; rw [g] at r
    exact abs_lt.mpr
      ⟨by nlinarith [abs_lt.mp r|>.1, brim_pos], by nlinarith [abs_lt.mp r|>.2, brim_pos]⟩
  have v : ordinate z < 0 := (ordinate_neg_iff z).mpr (show y < 0 from (by unfold y; rw [ite_eq_right c]; refine neg_lt_zero.mpr (Real.sqrt_pos.mpr ?_); nlinarith [abs_lt.mp w|>.1, abs_lt.mp w|>.2]))
  nlinarith

private def ovalHomeomorph : Circle ≃ₜ FramedOval.oval.support :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective arc ⟨injective_arc, surjective_arc⟩)
    (by
  change Continuous arc
  refine (((continuous_const.add (continuous_const.mul (?_ : Continuous re))).prodMk
        (axes.symm.continuous.comp (continuous_ordinate.prodMk continuous_const))).subtype_mk (_))
  unfold re; fun_prop)

def contour : Circle≃ₜ ovalLink.support := by
  let f (x : Circle) : ovalLink.support :=
    ⟨angleChart (ovalHomeomorph x).val, support_ovalLink.symm ▸ (show angleChart _ ∈
          angleChart '' _ from mem_image_of_mem _ (ovalHomeomorph x).prop)⟩
  have k : Bijective f := by
    constructor
    · intro x y e; exact ovalHomeomorph.injective (Subtype.ext (angleChart.injOn_source (source_subset (ovalHomeomorph x).prop) (source_subset (ovalHomeomorph y).prop) (congrArg Subtype.val e)))
    rintro ⟨x, p⟩; rw [support_ovalLink] at p
    obtain ⟨v, j, e⟩ := p; obtain ⟨z, u⟩ := ovalHomeomorph.surjective ⟨v, j⟩
    exact ⟨z, Subtype.ext (Eq.trans (congrArg angleChart (congrArg Subtype.val u)) e)⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f k) ?_
  exact ((((continuousOn_iff_continuous_domRestrict ..).mp
          (angleChart.continuousOn.mono source_subset)).comp ovalHomeomorph.continuous).subtype_mk
      _)

end Parametrization

end

end OAI.Geometry.Skein.Tube.AuxiliaryTorus

namespace OAI.Geometry.Skein.Tube.AuxiliaryTorus

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut
open ExoticSphere.ParallelCore Sector

noncomputable section

open Sector.Meridian Sector.Meridian.Arc Sector.Region Sector.Region.Filling
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (p : OppositeFramings.outRadius < R) (h : R < 1)

private def swapTorus : Manifold.SmoothPartialEquiv TorusModel TorusModel Torus Torus := by
 have a : ContMDiff 𝓘(ℝ, TorusModel) 𝓘(ℝ, TorusModel) ∞ (Prod.swap : Torus→Torus) := by
   rw [modelWithCornersSelf_prod]; exact contMDiff_snd.prodMk contMDiff_fst
 let B : Torus ≃ₘ⟮𝓘(ℝ, TorusModel), 𝓘(ℝ, TorusModel)⟯ Torus := { toEquiv := Equiv.prodComm Circle Circle, contMDiff_toFun := a, contMDiff_invFun := a }
 exact B.toPartialDiffeomorph

private lemma tangent_swapTorus (z : Torus) (v : TorusModel) : swapTorus.tangent z v = v.swap := by
  suffices i : mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) Prod.swap z v = v.swap by
    rw [←modelWithCornersSelf_prod] at i; exact i
  rw (transparency := .default) [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]; rfl

private def swapTube := ProductCharts.prod swapTorus (refl (Euclidean 2) (Euclidean 2))

lemma tangent_swapTube (z : TorusTube) (v : TubeModel) :
    swapTube.tangent z v = (v.1.swap, v.2) := by
  rw [swapTube, ProductCharts.tangent_prod _ _ (by trivial), tangent_refl]; exact Prod.ext (tangent_swapTorus _ _) rfl

def swappedTube : FramedTube S.X :=
  ⟨swapTube.trans T.chart, fun z v => ⟨by trivial, T.source_contains ⟨trivial, v.2⟩⟩⟩

lemma region_swappedTube : closedRegion (swappedTube T) R = closedRegion T R := by
 ext x; constructor
 · rintro ⟨⟨⟨a, b⟩, z⟩, j, rfl⟩; exact ⟨((b, a), z), ⟨trivial, j.2⟩, rfl⟩
 rintro ⟨⟨⟨a, b⟩, z⟩, j, rfl⟩; exact ⟨((b, a), z), ⟨trivial, j.2⟩, rfl⟩

lemma interior_swappedTube : openRegion (swappedTube T) R = openRegion T R := by
 ext x; constructor
 · rintro ⟨⟨⟨a, b⟩, z⟩, j, rfl⟩; exact ⟨((b, a), z), ⟨trivial, j.2⟩, rfl⟩
 rintro ⟨⟨⟨a, b⟩, z⟩, j, rfl⟩; exact ⟨((b, a), z), ⟨trivial, j.2⟩, rfl⟩

lemma zone_swappedTube : tubeRegion (swappedTube T) R h=tubeRegion T R h := by simp only [tubeRegion,Region.withEmptyBoundary]; congr 1 <;> first | exact interior_swappedTube T | exact region_swappedTube T

lemma swappedTube_apply (a b z) : standard T (a, b, z) = standard (swappedTube T) (b, a, z) := rfl

lemma mem_swapped_source (a b z) (i : (a, b, z) ∈ (standard T).source) :
    (b, a, z) ∈ (standard (swappedTube T)).source :=
  ⟨by trivial, by trivial, i.2⟩

lemma tangent_swappedTube {a b z} (i : (a, b, z) ∈ (standard T).source) (m n w) :
    (standard T).tangent (a, b, z) (m, n, w) = (standard (swappedTube T)).tangent (b, a, z)
      (n, m, w) := by
 let j := mem_swapped_source T _ _ _ i
 change ((tubeAssoc.trans T.chart).tangent _ _) = ((tubeAssoc.trans (swappedTube T).chart).tangent _ _); rw [tangent_trans _ _ i, tangent_trans _ _ j]
 change T.chart.tangent _ (tubeAssoc.tangent _ _) = (swapTube.trans T.chart).tangent _
   (tubeAssoc.tangent _ _)
 rw [tangent_trans _ _ (show tubeAssoc (b, a, z) ∈ _ from j.2), ContinuousLinearMap.comp_apply, tubeAssoc_tangent, tubeAssoc_tangent, tangent_swapTube]; rfl

open DiskReading
local notation "Θ" => ExoticSphere.SectorClosure.semicircle
local notation "Ω" => PhasedBoundaryLink.cores p
lemma fits (p : OppositeFramings.outRadius < R) : 1/2 < R :=
  lt_trans (by norm_num [OppositeFramings.outRadius]) p

abbrev admissibleLink := framedLink (fits p)
local notation "K" => admissibleLink p
local notation "△" => swappedTube T

def productTorus := (K).torusSheet △

lemma bounded : (productTorus T p).support ⊆ closedRegion T R :=
  (K).support_subset_openRegion.trans ((openRegion_subset (swappedTube T) R).trans
      (region_swappedTube _).le)

include h in
lemma frame_eventually_zero {x} : x ∉ openRegion T R → (productTorus T p).frame=ᶠ[𝓝 x] 0 := by
 rw [←interior_swappedTube]; exact (K).frame_vanishes h

open DepthProfile

def straightArc : Set Circle :=
  Circle.exp '' Ioo (DepthProfile.center-DepthProfile.core) (DepthProfile.center+DepthProfile.core)

lemma isOpen_straightArc : IsOpen straightArc := Arc.isOpenMap_exp _ isOpen_Ioo

lemma cut_L : ExoticSphere.SectorClosure.semicircle.endL ∈ straightArc :=
  mem_image_of_mem _ (show ExoticSphere.SectorClosure.semicircle.lo ∈
      _ from (by rw [ExoticSphere.SectorClosure.semicircle_endpoints.1]; exact ⟨by linarith [center_lt_core], by linarith [DepthProfile.core_pos, DepthProfile.center_pos]⟩))

lemma cut_R : ExoticSphere.SectorClosure.semicircle.endR ∈ straightArc :=
  mem_image_of_mem _ (show ExoticSphere.SectorClosure.semicircle.hi ∈
      _ from (by rw [ExoticSphere.SectorClosure.semicircle_endpoints.2]; refine ⟨by linarith [center_lt_core, Real.pi_pos], ?_⟩; unfold DepthProfile.center DepthProfile.core; linarith [Real.pi_pos]))

lemma frame_eq_pair {x : S.X} (i : x ∈ (standard T).target) (j : faceAngle T x ∈ straightArc) :
    (productTorus T p).frame x = ((Ω).torusSheet T).frame x := by
 obtain ⟨⟨a, b, w⟩, m, e⟩ :=
   (show ∃ p ∈ (standard T).source, standard T p = x from ⟨(standard T).symm x,
         (standard T).mem_source i, (standard T).apply_symm_apply i⟩)
 subst x; rw [faceAngle_standard T m] at j; change a ∈ _ at j
 obtain ⟨r, k, rfl⟩ := j
 let a := Circle.exp r
 have B : (a, b, w) ∈ (standard T).source := m
 have m1 := mem_swapped_source T _ _ _ m
 by_cases s : ∃ y, w = PhasedBoundaryLink.locus y
 · obtain ⟨s, rfl⟩ := s; ext v : 1
   -- By comparing supports and frames. Differential of tilt exchanges tor axes.
   obtain ⟨⟨x, y, z⟩, rfl⟩ := ((standard T).tangentIso m).surjective v
   rw [show (standard T).tangentIso m _ = (standard T).tangent _ _ from rfl, (Ω).read_frame _ m _,
       swappedTube_apply T _, tangent_swappedTube T m]
   exact ((K).read_frame (mem_swapped_source _ _ _ _ m) _).trans ((frame_ovalLink k s (x, z)).trans
       ((PhasedBoundaryLink.pair_frame (y, z) b s).symm))
 have s1 : standard T (a,b,w)∉ (productTorus T p).support := by rw [swappedTube_apply]; exact fun t=> s ((mem_ovalLink k _).mp ((K).mem_support_iff m1|>.mp t))
 rw [(productTorus T p).frame_zero_off_support _ s1, ((Ω).torusSheet T).frame_zero_off_support]
 intro v; obtain ⟨t, e⟩ := (PhasedBoundaryLink.pair_mem _).1 ((PhasedBoundaryLink.read_member _ _ m).1 v)
 exact s ⟨t, e⟩

include h in
lemma frame_eventually_pair {x : S.X} (k : x ∈ closedRegion T R) (i : faceAngle T x ∈ straightArc) :
    (productTorus T p).frame=ᶠ[𝓝 x] ((Ω).torusSheet T).frame := by
 have w := closedRegion_subset_target T h k
 filter_upwards [(standard T).open_target.mem_nhds w,
     ((standard T).symm.continuousAt w).fst.eventually (isOpen_straightArc.mem_nhds i)] with y hv q
 exact frame_eq_pair T p hv q

def ovalSector (U : Arc) (u : U.endL ∈ straightArc) (v : U.endR ∈ straightArc) :
    Region.Filling (U.phasedSector T h Ω Ω) where
  slots := []
  sheet := productTorus T p
  apart := List.Pairwise.nil
  bodies := by simp
  matchSlots _ _ := by simp_all
  bound := (BoundaryLink.compact_torusSheet h _).inter_right (by simp only [holes_nil, sdiff_empty]; exact (U.isCompact_closedSector T h).isClosed)
  collar := by
    intro x i
    have z := U.closedSector_subset_closedRegion T (R := R) i.1
    by_cases j : x ∈ openRegion T R
    · rcases U.endpoint_of_mem_boundary T h Ω Ω x i j with k|k
      · rw [(U.phasedSector_at_left T h Ω Ω _ k).1]; exact frame_eventually_pair T p h z (k.symm ▸ u)
      rw [(U.phasedSector_at_right T h Ω Ω _ k).1]; exact frame_eventually_pair T p h z (k.symm ▸ v)
    exact (frame_eventually_zero T p h j).trans ((U.phasedSector_off_support T h Ω Ω z j).1.symm)

abbrev mainSector := ovalSector T p h Θ cut_L cut_R

abbrev complementarySector :=
  ovalSector T p h ExoticSphere.SectorClosure.semicircle.complement
    (ExoticSphere.SectorClosure.semicircle.completes_complement.ends_meet ▸ cut_R)
    (ExoticSphere.SectorClosure.semicircle.completes_complement.closes ▸ cut_L)

abbrev sewnOval := VacuumLine.coreGluing.glueFilling (complementarySector T p h) (mainSector T p h)

lemma frame_sewnOval {x : S.X} (i : x ∈ closedRegion T R) :
    (sewnOval T p h).sheet.frame=ᶠ[𝓝 x] (productTorus T p).frame := by
 let W := ExoticSphere.SectorClosure.semicircle.completes_complement.phasedGluing T h Ω Ω
 rcases (W.cover ▸ i : x∈(ExoticSphere.SectorClosure.semicircle.complement.phasedSector T h Ω Ω).carrier ∪ (ExoticSphere.SectorClosure.semicircle.phasedSector T h Ω Ω).carrier) with j|j
 · exact W.glueFilling_left _ _ _ j
 exact W.glueFilling_right _ _ _ j

open DiskReading Sector.Region Sector.Region.Filling Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport
open EulerShift Retiming Sector.Meridian.Transport.Bidegree Filling

lemma slots_sewnOval : (sewnOval T p h).slots=[] := rfl

lemma support_sewnOval : puncturedSheet (sewnOval T p h) = (productTorus T p).support := by
 rw [puncturedSheet, puncturedRegion, slots_sewnOval, holes_nil, sdiff_empty]; ext x
 by_cases k : x ∈ closedRegion T R; swap
 · exact iff_of_false (fun a => k a.2) (fun u => k (bounded T p u))
 change _ ∧ x ∈ closedRegion T R ↔ _; rw [and_iff_left k, ← FramedSubmanifold.frame_ne, ← FramedSubmanifold.frame_ne, (frame_sewnOval T p h k).self_of_nhds]

private def torusMap (x : Torus) : torusProduct := (x.1, (Parametrization.contour x.2).val)

lemma range_torusMap : range torusMap = univ ×ˢ ovalLink.support := by
 ext ⟨y, z⟩; refine ⟨?_, ?_⟩
 · rintro ⟨⟨u, v⟩, r⟩; rw [← r]; exact ⟨trivial, (Parametrization.contour v).prop⟩
 rintro ⟨_, t⟩; obtain ⟨s, w⟩ := Parametrization.contour.surjective ⟨z, t⟩; exact ⟨(y, s), Prod.ext rfl (congrArg Subtype.val w)⟩

def torusHomeomorph : Torus ≃ₜ (productTorus T p).support := by
 let f := standard (swappedTube T); let q := f ∘ torusMap
 have l : range q=(productTorus T p).support := by rw [range_comp,range_torusMap]; exact ((K).support h).symm
 have m : MapsTo torusMap univ f.source :=
   fun x _ => product_subset_source (swappedTube T) h (Set.prod_mono Subset.rfl
       ((K).support_subset.trans (openTube_subset_closedTube R))
       (range_torusMap ▸ mem_range_self x))
 have s : Continuous torusMap :=
   continuous_fst.prodMk (continuous_subtype_val.comp (Parametrization.contour.continuous.comp
         continuous_snd))
 have i : Injective torusMap :=
   fun x y p => Prod.ext (congrArg (Prod.fst (β := OpenSolidTorus)) p)
     (Parametrization.contour.injective (Subtype.ext (congrArg (Prod.snd (α := Circle)) p)))
 let g (x : Torus) : (productTorus T p).support := ⟨q x, l ▸ mem_range_self x⟩
 have j : Bijective g := by
   refine ⟨fun x y e => i (f.injOn_source (m (mem_univ _)) (m (mem_univ _))
         (congrArg Subtype.val e)), ?_⟩
   rintro ⟨y, k⟩; rw [←l] at k; obtain ⟨x, t⟩ := k; exact ⟨x, Subtype.ext t⟩
 exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g j)
   (continuousOn_univ.mp (f.continuousOn.comp s.continuousOn m)|>.subtype_mk _)

lemma add_sector_degrees :
    bidegree (complementarySector T p h)+bidegree (mainSector T p h) = 0 := by
 rw [←degree_weld]
 let V := sewnOval T p h; change bidegree V = 0
 unfold bidegree; rw [show puncturedSheet V = _ from support_sewnOval T p h, (Topology.AlexanderSpanier.hasEuler_homeomorph (torusHomeomorph T p h) EulerGrading.torus_euler_eq_zero).2]
 simp only [V, slots_sewnOval, List.map_nil, List.sum_nil, zero_add, neg_zero]; rfl

open CoreLoop BallSplitting Sector.Region BallSplitting.Substitution
  BallSplitting.Substitution.EmptyBoundary

lemma sewnOval_avoidsAngle : VacuumLine.AvoidsAngle (sewnOval T p h) := by
 let W := sewnOval T p h
 have k : totalSupport W = (productTorus T p).support := by
   change puncturedSheet W ∪SeparatingCut.bodies W.slots = _
   rw [show puncturedSheet W = _ from support_sewnOval T p h, show W.slots=[] from rfl]; simp
 refine ⟨Circle.exp (DepthProfile.center+π), ?_⟩
 change _ ∉ faceAngle T '' totalSupport W; rw [k, productTorus, (K).support h]
 rintro ⟨_, ⟨⟨a, b, z⟩, u, rfl⟩, v⟩
 have r : z ∈ Metric.closedBall (0 : Euclidean 2) R :=
   (show (b, z) ∈ closedTube R from openTube_subset_closedTube R
       ((K).support_subset (show (b, z) ∈ _ from u.2)))
 rw [←swappedTube_apply, faceAngle_standard T (product_subset_source T h (show (b, a, z) ∈
         _ from ⟨trivial, r⟩))] at v
 exact angle_omitted ⟨(b, z), u.2, v⟩

def productSector (U : Arc) (D : BoundaryLink R) :
    Region.Filling (BoundaryLink.sector T h U D D) where
  slots := []
  sheet := D.torusSheet T
  apart := List.Pairwise.nil
  matchSlots := by simp
  bodies:=by simp
  bound:=by rw [holes_nil,sdiff_empty]; exact (D.compact_torusSheet h).inter_right (BoundaryLink.sector T h U D D).closed
  collar x k := by
    by_cases i : x ∈ openRegion T R
    · rcases boundary_subset_meridians h k i with l|l
      · rw [BoundaryLink.frame_left T h U D D l.2]
      rw [BoundaryLink.frame_right T h U D D l.2]
    exact (D.frame_vanishes h i).trans (BoundaryLink.boundaryFrame_vanishes T h U D D i).symm

abbrev closedProduct (U : Arc) (D : BoundaryLink R) :=
  (U.completes_complement.gluing (E := D) (D := D) h).glueFilling (productSector T h U.complement D)
    (productSector T h U D)

lemma frame_closedProduct {U : Arc} {x : S.X} (b : x ∈ closedRegion T R) (D : BoundaryLink R) :
    (AuxiliaryTorus.closedProduct T h U D).frame=ᶠ[𝓝 x] (D.torusSheet T).frame := by
 let V := U.completes_complement.gluing h (E := D) (D := D) (T := T)
 rcases (V.cover ▸ b : x∈(BoundaryLink.sector T h U.complement D D).carrier ∪(BoundaryLink.sector T h U D D).carrier) with j|j
 exacts [V.glueFilling_left _ _ x j, V.glueFilling_right _ _ x j]

lemma core_cast_slots {A B : Region S} (F : Region.Filling A) (e : A = B) :
    (e ▸ F : Region.Filling B).slots = F.slots := by
  subst B;rfl

lemma core_cast_sheet {A B : Region S} (F : Region.Filling A) (e : A = B) :
    (e ▸ F : Region.Filling B).sheet = F.sheet := by
  subst B;rfl

def castModule {A B : Region S} (e : A = B) : SkeinModule A≃ₗ[ℂ] SkeinModule B := by
  subst B; exact LinearEquiv.refl ℂ _

private lemma castModule_apply {A B : Region S} (e : A = B) (F : Region.Filling A) :
    castModule e F.cls = (e ▸ F : Region.Filling B).cls := by
  subst B; rfl

def swapModule : SkeinModule (tubeRegion T R h)≃ₗ[ℂ] SkeinModule (tubeRegion (swappedTube T) R h) :=
  castModule (zone_swappedTube T h).symm

lemma swapModule_class (F : TubeDiagram T R h) (G : TubeDiagram (swappedTube T) R h)
    (k : ((zone_swappedTube T h).symm ▸ (F : Region.Filling (tubeRegion T R h)) :
        Region.Filling (tubeRegion (swappedTube T) R h)).Reparametrization G) :
    swapModule T h F.cls = G.cls :=
  (castModule_apply _ F).trans (Filling.respects.reparametrization k)

lemma swapModule_vacuum :
    swapModule T h (Filling.vacuum T h).cls = (Filling.vacuum (swappedTube T) h).cls := by
 apply swapModule_class; apply Reparametrization.of_agree
 · exact core_cast_slots _ _
 intro x j; unfold frame; rw [core_cast_sheet]
 have e (f : FramedTube S.X) : (Filling.vacuum f h).sheet = emptySheet S :=
   congrArg (fun z : Region.PhasedFilling (tubeRegion f R h) => z.underlying.sheet)
     (PhasedBoundaryLink.empty_closure f h)
 rw [e, e]

lemma swapModule_sewnOval (U : Arc) :
    swapModule T h (sewnOval T p h).cls = (AuxiliaryTorus.closedProduct
        (swappedTube T) h U K).cls := by
 apply swapModule_class; apply Reparametrization.of_agree
 · exact (core_cast_slots _ _).trans rfl
 intro x j; unfold frame; rw [core_cast_sheet]
 exact ((frame_sewnOval T p h (region_swappedTube T ▸ j)).self_of_nhds).trans
   (frame_closedProduct (swappedTube T) h j K).self_of_nhds.symm

end

end OAI.Geometry.Skein.Tube.AuxiliaryTorus

/-! ## One genuinely mixed joint relation in the ordinary finite panel -/

namespace OAI.Geometry.Skein.Tube.ConnectedTrace

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut DiskReading
open ExoticSphere.ParallelCore Sector

noncomputable section

open Sector.Meridian Sector.Meridian.Arc Sector.Region Sector.Region.Filling
  Sector.Meridian.Transport
open Sector.Meridian.Transport.Supertrace
open CoreLoop BallSplitting

open AuxiliaryTorus
variable {S : Ambient} (T : FramedTube S.X) {R : ℝ} (p : OppositeFramings.outRadius < R) (h : R < 1)
local notation "K" => admissibleLink p

local notation "Θ" => ExoticSphere.SectorClosure.semicircle
local notation "Ⓐ" => (LabelData.adaptedArc T)
private def rimHomeomorph (A : AxisChart) : (K).link.support≃ₜ(A.rimLink K).sheet.support :=
  A.embedding.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource (A.total.symm ▸ subset_univ _)
    (A.rimLink_support K).symm

private lemma connected_atRim (A : AxisChart) : ConnectedSpace (A.rimLink K).sheet.support :=
  let c := (Parametrization.contour.trans (rimHomeomorph p A))
  c.surjective.connectedSpace c.continuous

abbrev HasConnectedTrace (H : BallOperations) :=
  ∀ L : FramedLink, ConnectedSpace L.sheet.support→ supertrace (parityOperator H L) LinearMap.id = 2

lemma hasConnectedTrace_labels (F : Khovanov.DiagramChoice) (G : F.BallOperations) :
    HasConnectedTrace (F.labels G) :=
  fun L _ => EulerCharacteristic.connected_trace_eq_two _ _ L ((isConnected_iff_connectedSpace).2
      (by assumption))

variable (A : LabelData.Data S.ballData)

lemma closed_trace_eq_two (i : HasConnectedTrace S.ballData) :
    (Filling.tubeEvaluation T p h A (AuxiliaryTorus.closedProduct T h Θ K).cls).1 = 2 := by
 let k : CutData R := ⟨ExoticSphere.SectorClosure.zeroCut, ExoticSphere.SectorClosure.zeroCut, K, K⟩
 change ((TubeTrace.tubeTrace _ _ _ _ _ _ _) (k.arc.completes_complement.gluing h (E := K)
       (D := K)|>.glueFilling (productSector T h _ K) (productSector T h _ K)|>.cls)).1 = _
 rw [←Gluing.sewUnphased_cls, TubeTrace.tubeTrace_glued h p _ (LabelData.adaptedArc_conforms T) A.laws A.dotOperator (A.rankData p (LabelData.tilt T)) k, PairedTrace.pose_cls]; unfold PairedTrace.pairedSupertrace
 have e (U : Arc) :
     (Ⓐ).transportMap (LabelData.adaptedArc_conforms T) A.laws (productSector T h U K) =
       LinearMap.id :=
   (Ⓐ).transportMap_id _ _ _ rfl (fun _ _ => rfl)
 change supertrace (parityOperator S.ballData ((Ⓐ).rimLink K)) ((Ⓐ).transportMap (LabelData.adaptedArc_conforms T) A.laws _ ∘ₗ (Ⓐ).transportMap (LabelData.adaptedArc_conforms T) A.laws _) = _; rw [e _, e _, LinearMap.comp_id]
 have := connected_atRim p Ⓐ
 exact i _ inferInstance

variable (su : SplitFillingsSpan S.ballData)
include su A
-- One value from **actual** angular opening in terms of H.
lemma auxiliary_eq_two_vacuum (i : HasConnectedTrace S.ballData) :
    (sewnOval T p h).cls = (2 : ℂ) • (Filling.vacuum T h).cls := by
 obtain ⟨c, e⟩ :=
   VacuumLine.exists_vacuum_multiple su (sewnOval T p h) (sewnOval_avoidsAngle T p h)
     (lt_trans (by norm_num) (fits p)) A.ranks.vacuum
 obtain rfl : c = 2 := by
  have t := congrArg (swapModule T h) e
  rw [swapModule_sewnOval T p h Θ, map_smul, swapModule_vacuum] at t
  refine Eq.trans ?_ (closed_trace_eq_two (swappedTube T) p h A i); rw [t, map_smul, Filling.tubeEvaluation_vacuum]; simp
 exact e

end

end OAI.Geometry.Skein.Tube.ConnectedTrace
