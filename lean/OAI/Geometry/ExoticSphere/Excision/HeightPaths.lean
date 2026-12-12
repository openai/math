import OAI.Geometry.ExoticSphere.Excision.PausedReparametrizations
import OAI.Geometry.Skein.RegularProfiles

/-!
Short and long reparametrizations of seam height agree along the prescribed collar.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open scoped ContDiff

variable (i : Bool) (δ : OpenUnit)

def orientHeight : OpenUnit → OpenUnit := if i then backward else id

lemma orientHeight_invol : Involutive (orientHeight i) := by
  cases i
  · exact fun _ => rfl
  · exact fun _ => Subtype.ext (sub_sub_cancel ..)

def collarHeight (x : OpenUnit) : Band := depth i (CollarContraction.pull δ (orientHeight i x))

lemma collarHeight_range : range (collarHeight i δ) = depth i '' Iio δ := by
  rw [show collarHeight i δ = depth i ∘ CollarContraction.pull δ ∘ orientHeight i from rfl,
      range_comp,
    range_comp, (orientHeight_invol i).surjective.range_eq, image_univ, CollarContraction.range_pull]

lemma depth_closedBand {u} (hu : u < δ) : depth i u ∈ SeamIsotopy.openBand δ := by
  change -(δ.val) < _ ∧ _ < δ.val
  rw [← abs_lt, depth_abs]
  exact hu

lemma collarHeight_openBand (x) : collarHeight i δ x ∈ SeamIsotopy.openBand δ :=
  depth_closedBand i δ (CollarContraction.pull_lt ..)

private def endpoint (i : Bool) : ℝ := if i then 1 else 0

private lemma collarHeight_val (x : OpenUnit) :
    (collarHeight i δ x).val = δ.val * (x.val - endpoint (!i)) := by
  cases i
  · change -(δ.val * (1-x.val)) = δ.val * (x.val - 1)
    ring
  · change δ.val * (1-(1-x.val)) = δ.val * (x.val - 0)
    ring

lemma collarHeight_strict : StrictMono (collarHeight i δ) := by
  intro x y h
  change (collarHeight i δ x).val < _
  rw [collarHeight_val, collarHeight_val]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (show x.val < y.val from h) _) δ.2.1

lemma collarHeight_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.bandOrientation (collarHeight i δ) := by
  apply Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
  rw [show Subtype.val ∘ collarHeight i δ =
    (fun x => δ.val * (x-endpoint (!i))) ∘ (Subtype.val : OpenUnit → ℝ)
    from funext (collarHeight_val i δ)]
  refine Manifold.Orientation.positive_pos_val.comp (Manifold.Orientation.positive_real
      (by fun_prop) (fun x => ?_))
  rw [deriv_const_mul_field, deriv_sub_const, deriv_id'']
  simpa using δ.2.1

structure HeightPath (t : Bool → Band) extends SmoothMonotoneMap where
  low : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ y ≤ x, toFun y = (t false).val
  high : ∀ᶠ x in 𝓝 (1 : ℝ), ∀ y ≥ x, toFun y = (t true).val
  positiveOffPlateau : ∀ x, 0 < deriv toFun x ∨ (∃ i, toFun x = (t i).val)

lemma heightPath {t : Bool → Band} (lt : t false < t true) : Nonempty (HeightPath t) := by
  let a := (t false).val
  let b := (t true).val
  have gap : 0 < b - a := sub_pos.mpr (show a < b from lt)
  let f x := a + (b-a) * transition x
  have L x (h : 3*x-1 ≤ 0) : f x = a := by
    unfold f transition; rw [Real.smoothTransition.zero_of_nonpos h]; ring
  have R x (h : 1 ≤ 3*x-1) : f x = b := by
    unfold f transition; rw [Real.smoothTransition.one_of_one_le h]; ring
  have cf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))
  have mf : Monotone f := fun _ _ h =>
    add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (by linarith)) gap.le) _
  refine ⟨⟨⟨f, cf, mf⟩, ?_, ?_, ?_⟩⟩
  · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1/3 by norm_num)] with x hx y hy
    exact L y (by linarith)
  · filter_upwards [eventually_gt_nhds (show (2 : ℝ)/3 < 1 by norm_num)] with x hx y hy
    exact R y (by linarith)
  intro x
  rcases le_or_gt (3*x-1) 0 with h|h
  · exact .inr ⟨false, L x h⟩
  rcases le_or_gt 1 (3*x-1) with h'|h'
  · exact .inr ⟨true, R x h'⟩
  left
  have hd : HasDerivAt (fun z => 3*z-1) (3*1) x :=
    ((hasDerivAt_id' x).const_mul 3).sub_const 1
  have hf : HasDerivAt f ((b-a)*(deriv Real.smoothTransition (3*x-1)*(3*1))) x :=
    ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable
      (by simp) _).hasDerivAt.comp x hd).const_mul _).const_add _
  rw [show _ = _ from hf.deriv]
  exact mul_pos gap (mul_pos (Skein.PrismEvaluation.step_d ⟨h, h'⟩) (by norm_num))

variable {t : Bool → Band}

namespace HeightPath

variable (q : HeightPath t)

lemma constant_below {x : ℝ} (hx : x ≤ 0) :
    q.toFun =ᶠ[𝓝 x] fun _ => (t false).val := by
  rcases hx.eq_or_lt with rfl|h
  · exact q.low.mono fun _ h => h _ le_rfl
  exact (eventually_le_nhds h).mono fun _ h => q.low.self_of_nhds _ h

lemma constant_above {x : ℝ} (hx : 1 ≤ x) :
    q.toFun =ᶠ[𝓝 x] fun _ => (t true).val := by
  rcases hx.eq_or_lt with rfl|h
  · exact q.high.mono fun _ h => h _ le_rfl
  exact (eventually_ge_nhds h).mono fun _ h => q.high.self_of_nhds _ h

lemma bounds (x : OpenUnit) :
    q.toFun x.val ∈ Icc (t false).val (t true).val :=
  ⟨(q.constant_below le_rfl).eq_of_nhds.symm.le.trans (q.mono x.2.1.le),
    (q.mono x.2.2.le).trans (q.constant_above le_rfl).eq_of_nhds.le⟩

def run (x : OpenUnit) : Band :=
  ⟨q.toFun x.val,
    (t false).2.1.trans_le (q.bounds x).1,
    (q.bounds x).2.trans_lt (t true).2.2⟩

lemma between (x : OpenUnit) : q.run x ∈ Icc (t false) (t true) := q.bounds x

lemma smoothAt (x) : SmoothAt openUnitInterval Manifold.Gluing.openBand q.run x :=
  smoothAt_to_band
    ((smoothAt_of_global (A := R) (B := R)
      q.smooth.contMDiff x.val).comp
      (show LocalDiffeoAt openUnitInterval R Subtype.val x from Manifold.Orientation.positive_pos_val.regular x).smoothAt)

private def rescaled (q : HeightPath t) (i : Bool) (δ : OpenUnit) : SmoothMonotoneMap where
  toFun x := q.toFun (x/δ.val + endpoint i)
  smooth := q.smooth.comp (by fun_prop)
  mono := fun _ _ h => q.mono (by gcongr; exact δ.2.1.le)

variable (q : HeightPath t) (i : Bool) (δ : OpenUnit) in
private lemma rescaled_positiveOffPlateau (x : ℝ) :
    0 < deriv (q.rescaled i δ).toFun x ∨ (∃ j, (q.rescaled i δ).toFun x = (t j).val) := by
  rcases q.positiveOffPlateau (x/δ.val + endpoint i) with h|h
  · left
    have hd := (q.toSmoothMonotoneMap.diff (x/δ.val + endpoint i)).hasDerivAt.comp x
      (((hasDerivAt_id' x).div_const δ.val).add_const (endpoint i))
    change HasDerivAt (q.rescaled i δ).toFun _ _ at hd
    rw [hd.deriv]
    exact mul_pos h (one_div_pos.mpr δ.2.1)
  · exact .inr h

private lemma rescaled_low {x : ℝ} (hx : x / δ.val + endpoint i ≤ 0) :
    (q.rescaled i δ).toFun =ᶠ[𝓝 x] fun _ => (t false).val :=
  (q.constant_below hx).comp_tendsto
    (show ContinuousAt (fun z => z/δ.val + endpoint i) x from
      (continuousAt_id.div_const _).add continuousAt_const)

private lemma rescaled_high {x : ℝ} (hx : 1 ≤ x / δ.val + endpoint i) :
    (q.rescaled i δ).toFun =ᶠ[𝓝 x] fun _ => (t true).val :=
  (q.constant_above hx).comp_tendsto
    (show ContinuousAt (fun z => z/δ.val + endpoint i) x from
      (continuousAt_id.div_const _).add continuousAt_const)

private lemma rescaled_west {x : ℝ} (hx : x ≤ -δ.val) :
    (q.rescaled i δ).toFun =ᶠ[𝓝 x] fun _ => (t false).val := by
  have hx' : x / δ.val ≤ -1 := (div_le_iff₀ δ.2.1).mpr (by linarith)
  apply rescaled_low
  cases i <;> simp [endpoint] <;> linarith

private lemma rescaled_east {x : ℝ} (hx : δ.val ≤ x) :
    (q.rescaled i δ).toFun =ᶠ[𝓝 x] fun _ => (t true).val := by
  have hx' : 1 ≤ x / δ.val := (le_div_iff₀ δ.2.1).mpr (by linarith)
  apply rescaled_high
  cases i <;> simp [endpoint] <;> linarith

private lemma rescaled_head :
    (q.rescaled i δ).toFun =ᶠ[𝓝 0] fun _ => (t i).val := by
  cases i
  · apply rescaled_low; simp [endpoint]
  · apply rescaled_high; simp [endpoint]

private lemma rescaled_pieceInterior (u : OpenUnit) :
    (q.rescaled i δ).toFun (depth i u).val = (t i).val := by
  cases i
  · apply EventuallyEq.eq_of_nhds (rescaled_low ..)
    change (-u.val)/δ.val+0 ≤ 0
    linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr u.2.1.le) δ.2.1.le]
  · apply EventuallyEq.eq_of_nhds (rescaled_high ..)
    change 1 ≤ u.val/δ.val+1
    linarith [div_pos u.2.1 δ.2.1]

private lemma rescaled_collarHeight (u : OpenUnit) :
    (q.rescaled (!i) δ).toFun (collarHeight i δ u).val = (q.run u).val := by
  change q.toFun ((collarHeight i δ u).val/δ.val+endpoint (!i)) = q.toFun u.val
  rw [collarHeight_val, mul_div_cancel_left₀ _ δ.2.1.ne', sub_add_cancel]

end HeightPath

structure SliceInterpolation (d e : OpenUnit) (t : Bool → Band) where
  offset : CollarOffset d e (t false) (t true)
  heightPath : HeightPath t

lemma sliceInterpolation {d e : OpenUnit} (he : e < d) (ht : ∀ i, t i ∈ SeamIsotopy.openBand d)
    (lt : t false < t true) : Nonempty (SliceInterpolation d e t) :=
  let ⟨p⟩ := collarOffset he (ht false) (ht true)
  let ⟨q⟩ := heightPath lt
  ⟨p, q⟩

namespace SliceInterpolation

variable {d e : OpenUnit} (c : SliceInterpolation d e t)

abbrev BoundedWidth (e : OpenUnit) := {δ : OpenUnit // δ ≤ e}

abbrev top (e : OpenUnit) : BoundedWidth e := ⟨e, le_rfl⟩

variable (δ : BoundedWidth e) (i : Bool)

private def transition : HeightTransition d (t false) (t true) where
  toSmoothMonotoneMap := c.heightPath.rescaled i δ.val
  left _ hx := (c.heightPath.rescaled_west i δ.val
    (hx.trans (neg_le_neg (show δ.val.val ≤ d.val from δ.property.trans c.offset.lt.le)))).eq_of_nhds
  right _ hx := (c.heightPath.rescaled_east i δ.val
    ((show δ.val.val ≤ d.val from δ.property.trans c.offset.lt.le).trans hx)).eq_of_nhds

def collarPause : CollarPause d := c.offset.pause (c.transition δ i)

abbrev timeMap : Band → Band := (c.collarPause δ i).run

private lemma center {x : Band} (hx : x ∈ closedBand e) :
    (c.timeMap δ i x).val = (c.heightPath.rescaled i δ.val).toFun x.val :=
  c.offset.center _ hx

lemma admissibleReparam {a : UnrestrictedSheet K W} (hr : ∀ j, RegularSlice s a (t j)) :
    AdmissibleReparam s d a (c.timeMap δ i) := by
  apply CollarPause.admissibleReparam
  intro x
  by_cases hx : x ∈ closedBand e
  · rcases c.heightPath.rescaled_positiveOffPlateau i δ.val x.val with h|⟨j,h⟩
    · left; exact c.offset.pause_positiveDerivative _ x (.inr h)
    right
    have he : (c.collarPause δ i).run x = t j :=
      Subtype.ext ((c.center δ i hx).trans h)
    rw [he]
    exact hr j
  exact .inl (c.offset.pause_positiveDerivative _ x (.inl hx))

lemma holds : LocallyConstantAtZero (c.timeMap δ i) (t i) := by
  have hv : Tendsto Subtype.val (𝓝 (0 : Band)) (𝓝 (0 : ℝ)) :=
    continuous_subtype_val.continuousAt
  filter_upwards [hv.eventually (c.heightPath.rescaled_head i δ.val), openBand_nhds e]
    with x hx k
  exact Subtype.ext ((c.center δ i (openBand_closedBand k)).trans hx)

lemma short (δ' : BoundedWidth e) (u : OpenUnit) :
    c.timeMap δ i (depth i u) = c.timeMap δ' i (depth i u) :=
  Subtype.ext (congrArg (fun x => c.offset.toFun (depth i u).val + x)
    ((c.heightPath.rescaled_pieceInterior i δ.val u).trans (c.heightPath.rescaled_pieceInterior i δ'.val u).symm))

lemma short_collarHeight (u : OpenUnit) :
    c.timeMap δ i (collarHeight i δ.val u) = t i :=
  Subtype.ext ((c.center δ i (closedBand_mono δ.property
    (openBand_closedBand (collarHeight_openBand i δ.val u)))).trans (c.heightPath.rescaled_pieceInterior i δ.val _))

lemma long_collarHeight (u : OpenUnit) :
    c.timeMap δ (!i) (collarHeight i δ.val u) = c.heightPath.run u :=
  Subtype.ext ((c.center δ (!i) (closedBand_mono δ.property
    (openBand_closedBand (collarHeight_openBand i δ.val u)))).trans (c.heightPath.rescaled_collarHeight i δ.val u))

lemma same (j : Bool) {x} (hx : x ∉ SeamIsotopy.openBand δ.val) :
    c.timeMap δ i =ᶠ[𝓝 x] c.timeMap δ j := by
  have h :
      (c.heightPath.rescaled i δ.val).toFun =ᶠ[𝓝 x.val] (c.heightPath.rescaled j δ.val).toFun := by
    change ¬ (-δ.val.val < x.val ∧ x.val < δ.val.val) at hx
    rcases not_and_or.mp hx with h|h
    · exact (c.heightPath.rescaled_west i _ (le_of_not_gt h)).trans
        (c.heightPath.rescaled_west j _ (le_of_not_gt h)).symm
    · exact (c.heightPath.rescaled_east i _ (le_of_not_gt h)).trans
        (c.heightPath.rescaled_east j _ (le_of_not_gt h)).symm
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with z hz
  exact Subtype.ext (congrArg (fun u => c.offset.toFun z.val + u) hz)

end SliceInterpolation

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere
