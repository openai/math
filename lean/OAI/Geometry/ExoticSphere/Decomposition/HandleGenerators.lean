import OAI.Geometry.ExoticSphere.Decomposition.HandleLoops
import OAI.Geometry.ExoticSphere.Holonomy.BicollaredSeams
import OAI.Geometry.ExoticSphere.Holonomy.PeripheralLoops

/-!
Shrinking the puncture identifies the handle generators with circuits in a cover of the punctured
torus.
-/

/-! Transfer the ideal triangle `HeightDecomposition` from the point-puncture model by radial
diffeomorphism, fixed on the chosen axes. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Bars
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Manifold.Surface Manifold.TangentOrientation
open Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Decomposition.Bars
open Real Holonomy
open PuncturedTorus

abbrev orientedInterior : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := surfaceInterior
  orientation := surface.cell.orientation
  hausdorff := by infer_instance
  secondCountable := by infer_instance

namespace ShrinkPuncture
open Holonomy.AvoidedLevels (torus puncturedTorus orientedPuncturedTorus)

abbrev angleCoords (z : torus) : ℂ := ⟨arg z.1, arg z.2⟩

lemma exp_angleCoords (z) : Manifold.Orientation.TorusMap.exp (angleCoords z) = z :=
  Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)

lemma angleCoords_exp {w} (h : ‖w‖ < π) :
    angleCoords (Manifold.Orientation.TorusMap.exp w) = w := by
  obtain ⟨l, r⟩ := abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt h)
  obtain ⟨x, y⟩ := abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt h)
  exact Complex.ext (Circle.arg_exp l r.le) (Circle.arg_exp x y.le)

lemma closed : IsClosed {z | rad z ≤ 1/2} := by
  have e : {z | rad z ≤ 1/2} = Manifold.Orientation.TorusMap.exp '' Metric.closedBall 0 (1/2) := by
    ext z
    simp only [mem_ofPred, mem_image, Metric.mem_closedBall, dist_zero_right]
    change ‖angleCoords z‖ ≤ _ ↔ _
    exact ⟨fun h => ⟨_, h, exp_angleCoords _⟩,
      by rintro ⟨w,h,rfl⟩; rwa [angleCoords_exp (by linarith [pi_gt_three])]⟩
  rw [e]
  exact ((isCompact_closedBall _ _).image
    Manifold.Orientation.TorusMap.positive_exp.regular.contMDiff.continuous).isClosed

lemma rad_pos {z} : 0 < rad z ↔ z ∈ puncturedTorus := by
  rw [rad, norm_pos_iff]
  change angleCoords z ≠ 0 ↔ z ≠ (1, 1)
  exact ⟨by rintro h rfl; simp [angleCoords,arg] at h; exact h rfl,
    fun h g => h (by rw [← exp_angleCoords z,g]; simp [Manifold.Orientation.TorusMap.exp])⟩

def polar (p : Circle × ℝ) : torus := Manifold.Orientation.TorusMap.exp (p.2 • (p.1 : ℂ))

lemma pos {u : Circle} {r : ℝ} (h : 0 < r) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.torusOrientation polar (u, r) :=
  (Manifold.Orientation.positiveAt_polar u h).comp
    (Manifold.Orientation.TorusMap.positive_exp.pointwise _)

lemma norm (u : Circle) {r : ℝ} (h : 0 < r) : ‖r • (u : ℂ)‖ = r := by
  simp [abs_of_pos h]

lemma realize {z} (h : 0 < rad z) : ∃ u : Circle, angleCoords z = rad z • (u : ℂ) :=
  ⟨⟨(rad z)⁻¹ • angleCoords z, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ h.ne'⟩, (smul_inv_smul₀ h.ne' _).symm⟩

lemma angleCoords_polar (u : Circle) {r} (h : 0 < r) (l : r < 1) :
    angleCoords (polar (u, r)) = r • (u : ℂ) :=
  angleCoords_exp ((norm u h).trans_lt (by linarith [pi_gt_three]))

lemma rad_polar (u : Circle) {r} (h : 0 < r) (l : r < 1) :
    rad (polar (u, r)) = r := (congrArg _ (angleCoords_polar u h l)).trans (norm u h)

private lemma exists_radiusProfile :
    ∃ p : Manifold.Collars.IncreasingDiffeo, p (1/4) = 0 ∧ ∀ x ≥ 1/2, p x = x := by
  obtain ⟨p, f, g⟩ :=
    (Manifold.Collars.IncreasingDiffeo.translate (-(1/4))).splice'
      Manifold.Collars.IncreasingDiffeo.refl
    (show (1 : ℝ)/4 < 1/2 by norm_num)
    (by change 1/4 + -(1/4) < (1 : ℝ)/2; norm_num)
  exact ⟨p, (f _ le_rfl).trans (add_neg_cancel _), g⟩

def radiusProfile := exists_radiusProfile.choose

lemma radiusProfile_pos {x} : 0 < radiusProfile x ↔ 1/4 < x :=
  (show radiusProfile (1/4) = 0 from exists_radiusProfile.choose_spec.1) ▸
    radiusProfile.strict.lt_iff_lt

lemma radiusProfile_far {x} (h : 1/2 ≤ x) : radiusProfile x = x :=
  exists_radiusProfile.choose_spec.2 _ h

lemma radiusProfile_lt {x} : radiusProfile x < 1 ↔ x < 1 :=
  by simpa only [radiusProfile_far (show (1:ℝ)/2 ≤ 1 by norm_num)] using radiusProfile.strict.lt_iff_lt (a := x) (b := 1)

def radialMap (z : torus) : torus :=
  Manifold.Orientation.TorusMap.exp ((radiusProfile (rad z) / rad z) • angleCoords z)

lemma radialMap_far {z} (h : 1/2 ≤ rad z) : radialMap z = z := by
  rw [radialMap, radiusProfile_far h, div_self (by linarith), one_smul, exp_angleCoords]

lemma radialMap_polar (u : Circle) {r} (h : 0 < r) (l : r < 1) :
    radialMap (polar (u, r)) = polar (u, radiusProfile r) := by
  rw [radialMap, rad_polar _ h l, angleCoords_polar _ h l, smul_smul, div_mul_cancel₀ _ h.ne']
  rfl

lemma angleCoords_radialMap {z} (h : 1/4 < rad z) :
    angleCoords (radialMap z) = (radiusProfile (rad z)/rad z) • angleCoords z := by
  have hp : 0 < rad z := by linarith
  rcases lt_or_ge (rad z) 1 with k|k
  · apply angleCoords_exp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (radiusProfile_pos.mpr h) hp),
      show ‖angleCoords z‖ = rad z from rfl, div_mul_cancel₀ _ hp.ne']
    exact (radiusProfile_lt.mpr k).trans (by linarith [pi_gt_three])
  · have l : 1/2 ≤ rad z := by linarith
    rw [radialMap_far l, radiusProfile_far l, div_self hp.ne', one_smul]

lemma rad_radialMap {z} (h : 1/4 < rad z) : rad (radialMap z) = radiusProfile (rad z) := by
  have hp : 0 < rad z := by linarith
  change ‖angleCoords _‖ = _
  rw [angleCoords_radialMap h, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (radiusProfile_pos.mpr h) hp)]
  exact div_mul_cancel₀ _ hp.ne'

lemma radialMap_pos {z} (h : 1/4 < rad z) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.torusOrientation
      Manifold.Orientation.torusOrientation radialMap z := by
  rcases le_or_gt (rad z) (1/2) with k|k
  · have r : 0 < rad z := by linarith
    obtain ⟨u, e⟩ := realize r
    have eq : polar (u,rad z) = z := by rw [polar, ← e, exp_angleCoords]
    rw [← eq]
    apply (pos r).of_comp_right
    apply ((((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.circleOrientation).prod radiusProfile.positive).pointwise _).comp
      (pos (radiusProfile_pos.mpr h))).germ
    have small : rad z < 1 := by linarith
    filter_upwards [continuous_snd.continuousAt (Ioo_mem_nhds r small)]
    exact fun a j => (radialMap_polar _ j.1 j.2).symm
  · apply ((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.torusOrientation).pointwise _).germ
    filter_upwards [closed.isOpen_compl.mem_nhds (show z ∉ _ from k.not_ge)]
    exact fun x k => (radialMap_far (le_of_not_ge k)).symm

def puncturedTorusMap : Manifold.Collars.OrientedEmbedding orientedInterior orientedPuncturedTorus where
  f x := ⟨radialMap x.val, rad_pos.mp (by rw [rad_radialMap (large x)]; exact radiusProfile_pos.mpr (large x))⟩
  preservesOrientation := AvoidedLevels.positive_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_of fun x => (positive_surface.pointwise x).comp (radialMap_pos (large x)))
  inj := by
    intro x y e
    have e' : radialMap x.val = radialMap y.val := congrArg Subtype.val e
    have k := congrArg rad e'
    rw [rad_radialMap (large x), rad_radialMap (large y)] at k
    have g := congrArg angleCoords e'
    rw [angleCoords_radialMap (large x), angleCoords_radialMap (large y),
        ← radiusProfile.inj k] at g
    have w := smul_right_injective _ (div_pos (radiusProfile_pos.mpr (large x))
      (by linarith [large x])).ne' g
    exact Subtype.ext (by rw [← exp_angleCoords x.val, w, exp_angleCoords])

lemma surjective : Surjective puncturedTorusMap.f := by
  rintro ⟨z, hz⟩
  by_cases far : 1/2 ≤ rad z
  · exact ⟨point z (by linarith), Subtype.ext (radialMap_far far)⟩
  have pos := rad_pos.mpr hz
  obtain ⟨u, e⟩ := realize pos
  obtain ⟨r, k⟩ := radiusProfile.onto (rad z)
  have h : 1/4 < r := radiusProfile_pos.mp (k.symm ▸ pos)
  have h' : 0 < r := by linarith
  have l : r < 1 := radiusProfile_lt.mp (by linarith)
  exact ⟨point (polar (u, r)) (by rw [rad_polar _ h' l]; exact h),
    Subtype.ext ((radialMap_polar u h' l).trans (by rw [k,polar,← e,exp_angleCoords]))⟩

end ShrinkPuncture

def torusCover : HeightDecomposition orientedInterior :=
  AvoidedLevels.heightDecomposition.back ShrinkPuncture.puncturedTorusMap ShrinkPuncture.surjective

namespace GeneratorCircuits
open scoped unitInterval PathOrder
open OAI.AlgebraicTopology.GroupoidVanKampen
open Holonomy.AvoidedLevels (torusCoords circleParam)

abbrev half : I := ⟨1/2, by constructor <;> norm_num⟩

abbrev path (b : Bool) : Path basepoint basepoint := generatorPath b anglePath

abbrev bRegion : torusCover.Seam := (0 : Fin 3)

abbrev aRegion : torusCover.Seam := (1 : Fin 3)

abbrev baseRegion : torusCover.Seam := (2 : Fin 3)

def markedPoint : torusCover.Seam → surfaceInterior.X :=
  ![path true GeneratorCircuits.half, path false GeneratorCircuits.half, basepoint]

lemma fixes_generator (b t) :
    (ShrinkPuncture.puncturedTorusMap.f (path b t)).val = (path b t).val := by
  apply ShrinkPuncture.radialMap_far
  have h : 1/2 ≤ |arg antipode| := by rw [arg_antipode]; linarith [pi_gt_three,le_abs_self π]
  cases b
  · exact h.trans (x_le (path false t).val)
  · exact h.trans (y_le (path true t).val)

lemma half_tip : circleParam (1/2) = antipode := by
  rw [AvoidedLevels.circleParam, show 2*π*(1/2) = π by ring]

lemma alongA (t) :
    (ShrinkPuncture.puncturedTorusMap.f (path false t)).val = torusCoords (1/2) (-1/2 + t.val) := by
  rw [fixes_generator, AvoidedLevels.torusCoords, half_tip, AvoidedLevels.circleParam,
    show 2*π*(-1/2+t.val) = -π + 2*π*t.val by ring]
  rfl

lemma alongB (t) :
    (ShrinkPuncture.puncturedTorusMap.f (path true t)).val = torusCoords (1/2 - t.val) (1/2) := by
  rw [fixes_generator, AvoidedLevels.torusCoords, half_tip, AvoidedLevels.circleParam,
    show 2*π*(1/2-t.val) = -(-π + 2*π*t.val) by ring, Circle.exp_neg]
  rfl

lemma center (i : torusCover.Seam) :
    ShrinkPuncture.puncturedTorusMap.f (markedPoint i) = AvoidedLevels.center i := by
  change Fin 3 at i
  fin_cases i
  · apply Subtype.ext
    change (ShrinkPuncture.puncturedTorusMap.f (path true GeneratorCircuits.half)).val =
      (AvoidedLevels.center 0).val
    rw [AvoidedLevels.center0, alongB]
    norm_num [GeneratorCircuits.half]
  · apply Subtype.ext
    change (ShrinkPuncture.puncturedTorusMap.f (path false GeneratorCircuits.half)).val =
      (AvoidedLevels.center 1).val
    rw [AvoidedLevels.center1, alongA]
    norm_num [GeneratorCircuits.half]
  · apply Subtype.ext
    change (ShrinkPuncture.puncturedTorusMap.f basepoint).val = (AvoidedLevels.center 2).val
    rw [AvoidedLevels.center2, ← (path true).source, alongB]
    norm_num

lemma markedPoint_mem (i) : markedPoint i ∈ torusCover.M i := by
  obtain ⟨p, e⟩ := AvoidedLevels.center_mem i
  refine ⟨p, ?_⟩
  let d :=
    Equiv.ofBijective ShrinkPuncture.puncturedTorusMap.f ⟨ShrinkPuncture.puncturedTorusMap.inj,
        ShrinkPuncture.surjective⟩
  exact (congrArg d.symm (e.trans (GeneratorCircuits.center i).symm)).trans (d.left_inv _)

lemma enters (b t) (a : (0 : I) < t) (k : t < GeneratorCircuits.half) :
    path b t ∈ torusCover.R := by
  rw [HeightDecomposition.R, torusCover.right_range]
  suffices ShrinkPuncture.puncturedTorusMap.f (path b t) ∈ AvoidedLevels.U from
    (show -1 < (0 : ℝ) by norm_num).trans (AvoidedLevels.diskSeams.upper this)
  rw [AvoidedLevels.upper]
  change 0 < t.val at a
  change t.val < 1/2 at k
  cases b
  · exact ⟨1/2,1+(-1/2+t.val),by linarith,by linarith,by linarith,by
      rw [alongA]
      exact Prod.ext rfl (AvoidedLevels.wave_periodic _)⟩
  · exact ⟨_, _, by linarith, by linarith, by linarith, (alongB t).symm⟩

lemma leaves (b t) (a : GeneratorCircuits.half < t) (k : t < (1 : I)) :
    path b t ∈ torusCover.L := by
  rw [HeightDecomposition.L, torusCover.left_range]
  suffices ShrinkPuncture.puncturedTorusMap.f (path b t) ∈ AvoidedLevels.V from
    (AvoidedLevels.diskSeams.lower this).trans (by norm_num)
  rw [AvoidedLevels.lower]
  change 1/2 < t.val at a
  change t.val < 1 at k
  cases b
  · exact ⟨_, _, by linarith, by linarith, by linarith, (alongA t).symm⟩
  · exact ⟨1+(1/2-t.val),1/2,by linarith,by linarith,by linarith,by
      rw [alongB]
      exact Prod.ext (AvoidedLevels.wave_periodic _) rfl⟩

def generatorIndex : Bool ≃ torusCover.Teeth baseRegion where
  toFun b := cond b ⟨bRegion, by decide⟩ ⟨aRegion, by decide⟩
  invFun i := ![true, false, false] i.val
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by
    rintro ⟨(i : Fin 3), h⟩
    fin_cases i
    · rfl
    · rfl
    · exact (h rfl).elim

lemma reachMid (b) : path b GeneratorCircuits.half ∈ torusCover.M (generatorIndex b).val := by
  cases b
  · exact markedPoint_mem aRegion
  · exact markedPoint_mem bRegion

lemma basepoint_mem : basepoint ∈ torusCover.M baseRegion := markedPoint_mem baseRegion

lemma generator_eq_circuit (b) :
    generator b = torusCover.circuit markedPoint markedPoint_mem baseRegion
      (generatorIndex b).val := by
  have e :=
    HeightDecomposition.split_diskPath torusCover.right torusCover.left
      (path b) GeneratorCircuits.half (by
    intro t k
    rcases k.eq_or_lt with rfl|k
    · exact torusCover.mr _ (reachMid b)
    rcases (show 0 ≤ t from t.prop.1).eq_or_lt with rfl|a
    · rw [(path b).source]
      exact torusCover.mr _ basepoint_mem
    exact enters b t a k) (by
    intro t k
    rcases k.eq_or_lt with rfl|k
    · exact torusCover.ml _ (reachMid b)
    rcases (show t ≤ 1 from t.prop.2).eq_or_lt with rfl|a
    · rw [(path b).target]
      exact torusCover.ml _ basepoint_mem
    exact leaves b t k a)
    (torusCover.mr _ basepoint_mem) (torusCover.ml _ basepoint_mem)
  cases b <;> exact e

end GeneratorCircuits

theorem axis_free : FreeLoops basepoint generator :=
  (torusCover.free GeneratorCircuits.markedPoint GeneratorCircuits.markedPoint_mem
      GeneratorCircuits.baseRegion).reindex GeneratorCircuits.generatorIndex
    GeneratorCircuits.generator_eq_circuit

end Decomposition.Bars

end

end OAI.Geometry.ExoticSphere
