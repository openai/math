module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Chart
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integration by parts on a truncated fundamental domain
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

open Function intervalIntegral

private theorem ct_slice {f : ℝ → ℝ → ℂ} (hf : Continuous (uncurry f)) (x) :
    Continuous (f x) :=
  hf.comp (continuous_const.prodMk continuous_id)

private theorem hinge {f d : ℝ → ℝ → ℂ}
    (hf : Continuous (uncurry f)) (hd : Continuous (uncurry d))
    (h : ∀ x y, HasDerivAt (fun z => f z y) (d x y) x) (x a b : ℝ) :
    HasDerivAt (fun z => ∫ y in a..b, f z y) (∫ y in a..b, d x y) x := by
  have v (a b : ℝ) : HasDerivAt (fun z => ∫ y in Ioc a b, f z y) (∫ y in Ioc a b, d x y) x := by
    obtain ⟨s,ks,sx⟩ := exists_compact_mem_nhds x
    obtain ⟨C,hC⟩ := (ks.prod (isCompact_Icc (a := a) (b := b)))
      |>.exists_bound_of_continuousOn hd.continuousOn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le sx
      (Eventually.of_forall fun z => (ct_slice hf z).aestronglyMeasurable)
      ((ct_slice hf x).intervalIntegrable a b).1
      (ct_slice hd x).aestronglyMeasurable ?_ (integrable_const C)
      (Eventually.of_forall fun y z _ => h z y)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy z hz
    exact hC (z,y) ⟨hz,Ioc_subset_Icc_self hy⟩
  exact (v a b).sub (v b a)

private theorem ct_left {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℂ}
    (hf : Continuous (uncurry f)) {r : X → ℝ} (hr : Continuous r) (T : ℝ) :
    Continuous (fun x => ∫ y in r x..T, f x y) := by
  have e := funext (fun x => integral_symm T (r x) (μ := volume) (f := f x))
  rw [e]
  exact (continuous_parametric_intervalIntegral_of_continuous hf hr).neg

private theorem leibniz {f d : ℝ → ℝ → ℂ}
    (hf : Continuous (uncurry f)) (hd : Continuous (uncurry d))
    (h : ∀ x y, HasDerivAt (fun z => f z y) (d x y) x)
    {r : ℝ → ℝ} {r' x} (hr : HasDerivAt r r' x) (T : ℝ) :
    HasDerivAt (fun z => ∫ y in r z..T, f z y)
      ((∫ y in r x..T, d x y) - r' * f x (r x)) x := by
  let S := ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)
  have v := hasStrictFDerivAt_uncurry_coprod (u := (x,r x))
    (f := fun z t => ∫ y in t..T, f z y)
    (f₁ := fun z t => S (∫ y in t..T, d z y))
    (f₂ := fun z t => S (- f z t))
    (Eventually.of_forall fun p => (hinge hf hd h p.1 p.2 T).hasFDerivAt)
    ?_ ?_ ?_
  · have k := v.hasFDerivAt.comp_hasDerivAt x (f := fun z => (z,r z)) (f' := (1,r'))
      ((hasDerivAt_id x).prodMk hr)
    refine k.congr_deriv ?_
    change (1:ℝ) • _ + r' • (- f x (r x)) = _
    rw [one_smul,smul_neg,Complex.real_smul,sub_eq_add_neg]
  · refine Eventually.of_forall (fun p => ?_)
    exact (integral_hasDerivAt_left ((ct_slice hf p.1).intervalIntegrable p.2 T)
      ((ct_slice hf p.1).stronglyMeasurableAtFilter _ _) (ct_slice hf p.1).continuousAt).hasFDerivAt
  · exact (S.continuous.comp (ct_left (f := fun p : ℝ × ℝ => d p.1)
      (hd.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      continuous_snd T)).continuousAt
  · exact (S.continuous.comp hf.neg).continuousAt

private def slope (x : ℝ) := -(x / arch x)
private def arc (x : ℝ) := pt x (arch x)

private theorem deriv_arch {x} (hx : x ∈ Icc left right) :
    HasDerivAt arch (slope x) x :=
  ((((hasDerivAt_id' x).pow 2).const_sub 1).sqrt
    (arch_rad hx).ne').congr_deriv (by
      unfold slope arch
      simp only [Pi.pow_apply]
      ring)

private def floorT (x y : ℝ) := pt x (max y (1/2))

private theorem floor_pos (y : ℝ) : 0 < max y (1/2) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

private theorem floor_eq {x y} (hx : x ∈ Icc left right) (hy : arch x ≤ y) :
    floorT x y = pt x y := by
  have hx' : -(1/2) ≤ x ∧ x ≤ 1/2 := hx
  have h : 1/2 ≤ arch x := by nlinarith [arch_sq hx, arch_pos hx]
  rw [floorT, max_eq_left (h.trans hy)]

private theorem floor_cont : Continuous (uncurry floorT) :=
  continuous_iff_continuousAt.mpr fun _ =>
    pt_cont continuous_fst.continuousAt
      (continuous_snd.max continuous_const).continuousAt (floor_pos _)

private def loft (T : ℝ) (f : ℍ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in arch x..T, f (floorT x y)

private theorem loft_cont (T) {f} (hf : Continuous f) :
    Continuous (loft T f) :=
  ct_left (f := fun x y => f (floorT x y)) (hf.comp floor_cont) arch_cont T

variable {f d b : ℍ → ℂ} {x y T : ℝ}

private def flux (d b : ℍ → ℂ) (z : ℍ) : ℂ :=
  stroke (d z, b z) 1

private theorem flux_cont (hf : Drawn f d b) : Continuous (flux d b) :=
  (stroke.continuous.comp (hf.up.prodMk hf.down)).clm_apply continuous_const

private theorem flux_x (hf : Drawn f d b) (x) (hy : 0 < y) :
    HasDerivAt (fun w => f (pt w y)) (flux d b (pt x y)) x := by
  have h := (hf.writes (pt x y)).has
  rw [coe_pt _ hy] at h
  refine h.comp_hasDerivAt x (f := fun w : ℝ => (w : ℂ)+ii*y) (f' := 1) ?_
  simpa using (hasDerivAt_id' x).ofReal_comp.add_const (ii * y)

private theorem flux_y (hf : Drawn f d b) (x) (hy : 0 < y) :
    HasDerivAt (fun w => f (pt x w)) (b (pt x y) + ii * flux d b (pt x y)) y := by
  have h := (hf.writes (pt x y)).has
  rw [coe_pt _ hy] at h
  have r : HasDerivAt (fun w : ℝ => x+ii*w) ii y := by
    simpa using ((hasDerivAt_id' y).ofReal_comp.const_mul ii).const_add (x : ℂ)
  refine (h.comp_hasDerivAt y (f := fun w : ℝ => x+ii*w) r).congr_deriv ?_
  simp only [flux,stroke_apply,map_one,Complex.conj_I]
  field_simp
  ring

private def jaw (f : ℍ → ℂ) (x : ℝ) : ℂ := (1 + ii * slope x) * f (arc x)

private theorem loft_eq (f) (hT : 1 ≤ T) (hx : x ∈ Icc left right) :
    loft T f x = ∫ y in arch x..T, f (pt x y) := by
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [uIcc_of_le ((arch_le_one hx).trans hT)] at hy
  rw [floor_eq hx hy.1]

private theorem sweep (hf : Drawn f d b) (hT : 1 ≤ T) (hx : x ∈ Icc left right) :
    HasDerivAt (fun u => ii * loft T f u)
      (f (pt x T) - jaw f x - loft T b x) x := by
  have dx : HasDerivAt (loft T f)
      (loft T (flux d b) x - slope x * f (arc x)) x := by
    have h := leibniz (f := fun u y => f (floorT u y)) (d := fun u y => flux d b (floorT u y))
      (hf.continuous.comp floor_cont) ((flux_cont hf).comp floor_cont)
      (fun u y => flux_x hf u (floor_pos y))
      (deriv_arch hx) T
    rwa [floor_eq hx le_rfl] at h
  have hp (y) (hy : y ∈ uIcc (arch x) T) : 0 < y := by
    rw [uIcc_of_le ((arch_le_one hx).trans hT)] at hy
    exact (arch_pos hx).trans_le hy.1
  have cp : ContinuousOn (pt x) (uIcc (arch x) T) :=
    fun y hy => (pt_cont continuousAt_const continuousAt_id (hp y hy)).continuousWithinAt
  have i1 : IntervalIntegrable (fun y => b (pt x y)) volume (arch x) T :=
    (hf.down.comp_continuousOn cp).intervalIntegrable
  have i2 : IntervalIntegrable (fun y => ii * flux d b (pt x y)) volume (arch x) T :=
    (continuousOn_const.mul ((flux_cont hf).comp_continuousOn cp)).intervalIntegrable
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => flux_y hf x (hp y hy)) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2,intervalIntegral.integral_const_mul,
    ← loft_eq _ hT hx, ← loft_eq _ hT hx] at v
  refine (dx.const_mul ii).congr_deriv ?_
  unfold jaw arc
  linear_combination v

private theorem jaw_cts (hf : Continuous f) :
    ContinuousOn (jaw f) (Icc left right) := by
  intro x hx
  have ca : ContinuousAt arc x :=
    pt_cont continuousAt_id arch_cont.continuousAt (arch_pos hx)
  have cs : ContinuousAt slope x :=
    (continuousAt_id.div arch_cont.continuousAt (arch_pos hx).ne').neg
  exact ((continuousAt_const.add (continuousAt_const.mul
    (Complex.continuous_ofReal.continuousAt.comp cs))).mul
    (hf.continuousAt.comp ca)).continuousWithinAt

private theorem arch_neg (x : ℝ) : arch (-x) = arch x := by simp [arch]

private theorem jaw_factor (hx : x ∈ Icc left right) :
    1 + ii * slope x = -ii * arc x / arch x := by
  rw [slope,arc,coe_pt _ (arch_pos hx)]
  have : (arch x : ℂ) ≠ 0 := by exact_mod_cast (arch_pos hx).ne'
  push_cast
  field_simp
  linear_combination (arch x:ℂ)*Complex.I_sq

private theorem arc_mul (hx : x ∈ Icc left right) :
    (arc (-x) : ℂ) * arc x = -1 := by
  rw [arc,arc,arch_neg,coe_pt _ (arch_pos hx),coe_pt _ (arch_pos hx)]
  have h : (arch x : ℂ)^2 = 1-(x:ℂ)^2 := by exact_mod_cast arch_sq hx
  push_cast
  linear_combination (arch x : ℂ)^2*Complex.I_sq - h

open ModularGroup (S)

private theorem arc_neg (hx : x ∈ Icc left right) :
    arc (-x) = S • arc x := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul]
  change _ = (- (arc x : ℂ))⁻¹
  exact eq_inv_of_mul_eq_one_left (by rw [mul_neg,arc_mul hx]; simp)

private theorem jaw_neg (hi : f ∣[(2:ℤ)] S = f)
    (hx : x ∈ Icc left right) : jaw f (-x) = -jaw f x := by
  have fa : f (arc (-x)) = (arc x : ℂ)^2 * f (arc x) := by
    have e : factor S (arc x) = (arc x : ℂ) := by simp [factor_eq, ModularGroup.coe_S]
    have h := congrFun hi (arc x)
    rw [slash_two,jac] at h
    rw [← e, arc_neg hx, ← h]
    field_simp [factor_ne]
  have hx' : -x ∈ Icc left right :=
    ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩
  rw [jaw,jaw,fa,jaw_factor hx',jaw_factor hx,arch_neg]
  linear_combination (-ii * arc x * f (arc x) / arch x) * arc_mul hx

private theorem jaw_integral (hi : f ∣[(2:ℤ)] S = f) :
    (∫ x in left..right, jaw f x) = 0 := by
  have e : (∫ x in left..right, jaw f (-x)) = -(∫ x in left..right, jaw f x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x hx => jaw_neg hi
      (by rwa [uIcc_of_le left_le] at hx))
  rw [intervalIntegral.integral_comp_neg, show -right = left from rfl,
    show -left = right from neg_neg _] at e
  linear_combination e / 2

private theorem loft_edges (hi : Period 1 f) (T) :
    loft T f right = loft T f left := by
  rw [loft,loft,show arch left = arch right from arch_neg _]
  refine intervalIntegral.integral_congr (fun y _ => ?_)
  rw [show floorT right y = (1:ℝ) +ᵥ floorT left y from UpperHalfPlane.ext ?_, hi]
  rw [floorT,floorT,coe_vadd,coe_pt _ (floor_pos _),coe_pt _ (floor_pos _)]
  norm_num [left,right]
  ring

private theorem stokes_full {g : ℍ → ℂ} (hf : Low f g)
    (hi : ∀ γ : SL(2,ℤ), f ∣[(2:ℤ)] γ = f)
    (hT : 1 ≤ T) :
    ∫ z in tile T, g z = band T f := by
  have hp : Period 1 f :=
    (show Invariant grp 2 f from fun γ _ => hi γ).period_one
  have cg := hf.down
  let b := fun z : ℍ => g z / (z.im : ℂ)^2
  obtain ⟨d,hd⟩ : Draws f b := hf
  have i1 := band_int hd.continuous (lt_of_lt_of_le zero_lt_one hT)
  have i2 := ((jaw_cts hd.continuous).intervalIntegrable_of_Icc left_le (μ := volume))
  have i3 := (loft_cont T hd.down).intervalIntegrable (μ := volume) left right
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => sweep hd hT (by rwa [uIcc_of_le left_le] at hx))
    ((i1.sub i2).sub i3)
  rw [intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    loft_edges hp, jaw_integral (hi _), sub_zero, sub_self, sub_eq_zero] at e
  have e' : band T f = _ := e
  rw [tile_integral cg hT,e']
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le left_le] at hx
  rw [loft_eq _ hT hx]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [uIcc_of_le ((arch_le_one hx).trans hT)] at hy
  dsimp only [b]
  rw [pt_im _ ((arch_pos hx).trans_le hy.1)]

theorem stokes {g : ℍ → ℂ} (hf : Low f g) (hi : Invariant grp 2 f)
    (hT : 1 ≤ T) :
    trunc T g = band T (chorus 2 f) := by
  rw [trunc_eq hf.down]
  exact stokes_full hf.trace (chorus_slash hi) hT

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
