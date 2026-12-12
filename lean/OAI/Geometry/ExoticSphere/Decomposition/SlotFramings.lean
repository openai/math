import OAI.Geometry.ExoticSphere.Decomposition.CalibratedTori
import OAI.Geometry.ExoticSphere.Decomposition.SeamOrientations

/-!
The framed tori in the slots realize the prescribed calibrations. Their phases are trivial off the
corresponding vertex or slot patches.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Calibration
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation

open Detection.Cutting Seams
open Skein.ChartIsotopy
open SeamTori
open scoped _root_.Manifold

lemma slotIndex_eq : slotEquivCorridor = slotIndex := by
  have a : ∀ k, rowEquivCorridor k = slotIndex (rowEquivSlot k) := by decide
  ext s
  obtain ⟨k, rfl⟩ := rowEquivSlot.surjective s
  exact congrArg Fin.val ((slotEquivCorridor_row k).trans (a k))

def footEquiv : SlotEnd ≃ CorridorEnd where
  toFun d := (slotIndex d.slot, slotReversed d.slot ^^ d.high)
  invFun f := ⟨slotIndex.symm f.corridor, slotReversed (slotIndex.symm f.corridor) ^^ f.isTarget⟩
  left_inv d := by rcases d with ⟨s,h⟩; simp [CorridorEnd.corridor,CorridorEnd.isTarget]
  right_inv f := by simp [CorridorEnd.corridor,CorridorEnd.isTarget]

lemma footEquiv_vertex (d : SlotEnd) : (footEquiv d).seam = d.seam := by
  have a : ∀ s h, (footEquiv ⟨s,h⟩).seam = (⟨s,h⟩ : SlotEnd).seam := by decide
  exact a _ _

lemma footEquiv_mark (a : TorusFactor) (d : SlotEnd) :
    footEquiv d ∈ a.ends ↔ d ∈ slotEnds a := by
  rw [TorusFactor.mem_ends]
  cases a with
  | seam i =>
    change (footEquiv d).seam = i ↔ d.seam = i
    rw [footEquiv_vertex]
  | slot s =>
    change slotEquivCorridor.symm (slotIndex d.slot) = s ↔ d.slot = s
    rw [slotIndex_eq, slotIndex.symm_apply_apply]

open CylinderOperators.Action (quarter)

abbrev torusSheet (a : TorusFactor) := torusUnion a.ends (fun _ => quarter)

lemma calibration_sheet (a : TorusFactor) : (traceCylinder a).rep.sheet = torusSheet a := rfl

lemma calibration_empty (a : TorusFactor) : (traceCylinder a).rep.slots = [] := rfl

def normalHeight (b : Bool) (t : ℝ) := if b then 1/2 - t else -(1/2) + t

lemma normalHeight_eq (d : SlotEnd) (t : ℝ) (h : |t| ≤ 1/2) :
    (Manifold.Collars.Cylinder.reverseInterval (slotReversed d.slot) (d.outwardHeight t)).val =
      normalHeight (footEquiv d).isTarget t := by
  rw [abs_le] at h
  rcases d with ⟨s, b⟩
  have ht : normalHeight b t ∈ ClosedBand := by unfold normalHeight; split <;> constructor <;> linarith
  change (Manifold.Collars.Cylinder.reverseInterval (slotReversed s)
      (Manifold.Collars.intervalOrZero (normalHeight b t))).val = normalHeight
    (slotReversed s ^^ b) t
  rw [Manifold.Collars.intervalOrZero, dite_eq_left ht]
  cases slotReversed s
  · cases b <;> rfl
  change -(normalHeight b t) = normalHeight _ t
  cases b
  · change -(-(1/2) + t) = 1/2 - t; ring
  change -(1/2 - t) = -(1/2) + t; ring

open Manifold.SupportedIsotopy (axes axes_symm_zero axes_symm_one)

abbrev shiftBy (f : CorridorEnd) (p : NormalPlane) := position f quarter + normalFrame f p

lemma shift_zero (f) : shiftBy f 0 = position f quarter := by
  rw [shiftBy, map_zero, add_zero]

lemma shiftBy_axes (f) (p) :
    axes (shiftBy f p) = (1/4 + p 0, normalHeight f.isTarget (p 1)) := by
  rw [shiftBy, map_add, position, axes.apply_symm_apply, normalFrame]
  cases f.isTarget
  · rfl
  rw [ite_eq_left rfl, reflectNormal_apply, axes.apply_symm_apply]
  exact Prod.ext rfl (sub_eq_add_neg ..).symm

abbrev normalCoords (d : SlotEnd) (z : Angles) (p : NormalPlane) : Skein.TorusTube :=
  ((slotBasisChange d.slot).act z, shiftBy (footEquiv d) p)

abbrev slotChart (d : SlotEnd) := corridorChart (footEquiv d).corridor

lemma slotChart_normalCoords (d : SlotEnd) :
    ∀ᶠ p in 𝓝 (0 : NormalPlane), ∀ z, normalCoords d z p ∈ (slotChart d).source ∧
      slotChart d (normalCoords d z p) = decomposition.normalMap d z p := by
  have c : Continuous (shiftBy (footEquiv d)) :=
    continuous_const.add (normalFrame _).continuous
  filter_upwards [
    (axes.continuous.snd.abs.continuousAt (x := (0 : NormalPlane))).eventually
      (ge_mem_nhds (a := (1 : ℝ)/2) (by simp)),
    c.continuousAt (SeamTori.isOpen_chartDomain.mem_nhds (by rw [shift_zero]; exact position_mem_chartDomain ..))]
    with p hp hr z
  constructor
  · exact ⟨trivial, hr⟩
  let u := shiftBy (footEquiv d) p
  have e₀ : u 0 = 1/4 + p 0 := congrArg Prod.fst (shiftBy_axes _ _)
  have e₁ :
      u 1 = (Manifold.Collars.Cylinder.reverseInterval (slotReversed d.slot)
          (d.outwardHeight (p 1))).val := by
    rw [normalHeight_eq d (p 1) hp]
    exact congrArg Prod.snd (shiftBy_axes _ _)
  change collarPoint _ _ (u 0) (ClosedBand.into (toOpenInterval (u 1))) = _
  rw [e₀,
    show ClosedBand.into (toOpenInterval (u 1)) = Manifold.Collars.Cylinder.reverseInterval
      (slotReversed d.slot) (d.outwardHeight (p 1))
      from Subtype.ext ((coe_toOpenInterval ((mem_chartDomain u).mp hr).2).trans e₁)]
  rfl

open scoped Cap

abbrev framedTorus (d) := SeamTori.framedTorus (footEquiv d) quarter

lemma normalMap_zero (d : SlotEnd) (z : Angles) :
    decomposition.normalMap d z 0 = (Calibration.framedTorus d).param
      ((slotBasisChange d.slot).act z) := by
  rw [← ((slotChart_normalCoords d).self_of_nhds z).2, normalCoords, shift_zero]
  rfl

lemma torusSupport (a : TorusFactor) :
    (traceCylinder a).rep.sheet.support =
      {x | ∃ d ∈ slotEnds a, ∃ z, decomposition.normalMap d z 0 = x} := by
  rw [calibration_sheet, torusSheet, support_torusUnion]
  ext x
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨f, h, hx⟩
    obtain ⟨d, rfl⟩ := footEquiv.surjective f
    rw [← show Calibration.framedTorus d = SeamTori.framedTorus (footEquiv d) quarter from rfl,
        (Calibration.framedTorus d).support_eq_range] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := (slotBasisChange d.slot).diffeomorph.surjective y
    exact ⟨d, (footEquiv_mark _ d).mp h, z, normalMap_zero _ _⟩
  rintro ⟨d, h, z, rfl⟩
  refine ⟨footEquiv d, (footEquiv_mark _ d).mpr h, ?_⟩
  rw [normalMap_zero, (Calibration.framedTorus d).support_eq_range]
  exact mem_range_self _

open Manifold.PartialDiffeomorph

lemma chart_frame (a : TorusFactor) {d : SlotEnd} (h : d ∈ slotEnds a) (z : Angles)
    (v : Skein.TubeModel) :
    (traceCylinder a).rep.sheet.frame (decomposition.normalMap d z 0)
      ((slotChart d).tangent (normalCoords d z 0) v) =
        (normalFrame (footEquiv d)).symm v.2 := by
  rw [normalMap_zero, normalCoords, shift_zero, calibration_sheet, torusSheet]
  rw [frame_torusUnion _ _ ((footEquiv_mark _ d).mpr h)]
  · exact (Calibration.framedTorus d).frame_apply ((slotBasisChange d.slot).act z) v
  rw [(Calibration.framedTorus d).support_eq_range]
  exact mem_range_self _

lemma shift_deriv (f : CorridorEnd) (p : NormalPlane) :
    HasFDerivAt (shiftBy f) (normalFrame f).toContinuousLinearMap p :=
  (normalFrame f).hasFDerivAt.const_add _

local notation "ITub" => 𝓘(ℝ,Skein.TubeModel)

/-- Frame tested on a differentiable family. -/
lemma frame (a : TorusFactor) {d : SlotEnd} (h : d ∈ slotEnds a)
    {V H Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    [TopologicalSpace Z] [ChartedSpace H Z] (I : ModelWithCorners ℝ V H)
    {r : Z → closedStage.X} {p : Z → NormalPlane} {x : Z}
    (dr : MDifferentiableAt I (𝓡 4) r x)
    (dp : MDifferentiableAt I (𝓡 2) p x)
    (zero : p x = 0) (z : Z → Angles)
    (e : ∀ᶠ y in 𝓝 x, r y = decomposition.normalMap d (z y) (p y))
    (v : V) :

    (traceCylinder a).rep.sheet.frame (r x) (mfderiv I (𝓡 4) r x v) = mfderiv I (𝓡 2) p x v := by
  let q (y : Z) := normalCoords d (z y) (p y)
  have n : ∀ᶠ y in 𝓝 x, q y ∈ (slotChart d).source ∧ r y = slotChart d (q y) := by
    filter_upwards [dp.continuousAt.eventually (zero.symm ▸ slotChart_normalCoords d), e] with y g l
    exact ⟨(g (z y)).1, l.trans (g (z y)).2.symm⟩
  obtain ⟨u, w⟩ := n.self_of_nhds
  have ee : r =ᶠ[𝓝 x] slotChart d ∘ q := n.mono fun _ g => g.2
  have dq : MDifferentiableAt I ITub q x := by
    have t : r x ∈ (slotChart d).target := w.symm ▸ (slotChart d).mem_target u
    apply (((slotChart d).symm.mdifferentiableAt (by simp) t).comp x dr).congr_of_eventuallyEq
    filter_upwards [n] with y g
    rw [comp_apply, g.2, (slotChart d).symm_apply_apply g.1]
  have proj := mfderiv_comp x (Skein.SeparatingCut.ParallelTori.projection_sm.mdifferentiable
    (by simp) _) dq
  rw [Skein.SeparatingCut.ParallelTori.projection_tangent,
    show Prod.snd ∘ q = shiftBy (footEquiv d) ∘ p from rfl,
    mfderiv_comp x ((shift_deriv (footEquiv d) _).differentiableAt.mdifferentiableAt) dp,
    mfderiv_eq_fderiv, (shift_deriv ..).fderiv] at proj
  rw [ee.mfderiv_eq, mfderiv_comp x ((slotChart d).mdifferentiableAt (by simp) u) dq]
  let u' : Skein.TubeModel := mfderiv I ITub q x v
  change (traceCylinder a).rep.sheet.frame (r x) ((slotChart d).tangent (q x) u') = _
  rw [show q x = normalCoords d (z x) 0 from congrArg (normalCoords d (z x)) zero,
      e.self_of_nhds, zero, chart_frame a h]
  apply (normalFrame (footEquiv d)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun proj.symm v

lemma normalMap_mdifferentiableAt (d : SlotEnd) (z : Angles) :
    MDifferentiableAt (𝓡 2) (𝓡 4) (decomposition.normalMap d z) 0 := by
  have u := ((slotChart_normalCoords d).self_of_nhds z).1
  have dl : MDifferentiableAt (𝓡 2) ITub (normalCoords d z) 0 := by
    change MDifferentiableAt (𝓡 2) 𝓘(ℝ, Skein.TorusModel × NormalPlane) (normalCoords d z) 0
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_const.prodMk
      ((shift_deriv ..).differentiableAt.mdifferentiableAt)
  exact (((slotChart d).mdifferentiableAt (by simp) u).comp _ dl).congr_of_eventuallyEq
    ((slotChart_normalCoords d).mono fun _ hp => (hp z).2.symm)

lemma normalFrame_eq (a : TorusFactor) (d : SlotEnd) (h : d ∈ slotEnds a) (z : Angles)
    (v : NormalPlane) :
    (traceCylinder a).rep.sheet.frame (decomposition.normalMap d z 0)
      (mfderiv (𝓡 2) (𝓡 4) (decomposition.normalMap d z) 0 v) = v := by
  rw [frame a h _ (normalMap_mdifferentiableAt d z) mdifferentiableAt_id rfl (fun _ => z)
      (by exact Eventually.of_forall fun _ => rfl),
    mfderiv_id]
  rfl

lemma vertex_index (i) (x) : seamOfPoint ((vertexPieces.item i).point x) = i := by
  fin_cases i <;> rfl

lemma slot_ends (s : Incidence.Slot) :
    sourceSeam (slotIndex s) = cond (slotReversed s) (hi s) (lo s) ∧
    targetSeam (slotIndex s) = cond (slotReversed s) (lo s) (hi s) := by
  revert s; decide

lemma endpoints_ne (s : Incidence.Slot) : lo s ≠ hi s := by revert s; decide

open SeamTori.TorusFactor

lemma slotField_on_vertex (s i) (x) :
    (TorusFactor.slot s).definingFunction (heightSplitting.seamInclusion
        ((vertexPieces.item i).point x)) = -(1/2) := by
  unfold definingFunction
  exact ClosedSpan.IsPushout.lift_left ..

lemma vertexField_on_vertex (i j) (x) :
    (seam i).definingFunction (heightSplitting.seamInclusion ((vertexPieces.item j).point x)) =
      if i = j then -(1/2) else 1/2 := by
  unfold definingFunction
  conv => rhs; rw [← vertex_index j x]
  exact ClosedSpan.IsPushout.lift_left ..

lemma slotField_on_slot (s j) (z h) :
    (TorusFactor.slot s).definingFunction (decomposition.inSlot j z h) =
      if s=j then 1/2 - |h.val| else -(1/2) := by
  trans (if slotEquivCorridor s = slotIndex j then 1/2 - |(Manifold.Collars.Cylinder.reverseInterval (slotReversed j) h).val| else -(1/2))
  · exact ClosedSpan.IsPushout.lift_right ..
  simp only [slotIndex_eq, slotIndex.injective.eq_iff,
    show |(Manifold.Collars.Cylinder.reverseInterval (slotReversed j) h).val| = |h.val| by
      cases slotReversed j <;> [rfl; exact abs_neg _]]

lemma vertexField_on_slot (i s) (z h) :
    (seam i).definingFunction (decomposition.inSlot s z h) =
      if i = lo s then min (1/2) (1/2+h.val)
      else if i = hi s then min (1/2) (1/2-h.val)
      else 1/2 := by
  trans (
    if i = sourceSeam (slotIndex s) then min (1/2) (1/2+(Manifold.Collars.Cylinder.reverseInterval (slotReversed s) h).val)
    else if i = targetSeam (slotIndex s) then min (1/2) (1/2-(Manifold.Collars.Cylinder.reverseInterval (slotReversed s) h).val)
    else 1/2)
  · exact ClosedSpan.IsPushout.lift_right ..
  rw [(slot_ends s).1, (slot_ends s).2]
  cases slotReversed s
  · rfl
  rw [show (Manifold.Collars.Cylinder.reverseInterval true h).val = -h.val from rfl, sub_neg_eq_add,
      ← sub_eq_add_neg]
  by_cases e : i = lo s
  · subst i; simp [endpoints_ne s]
  simp [e]

lemma patch_vertex_low (s z h) (k : (h : ClosedBand).val ≤ -(1/4)) :
    decomposition.inSlot s z h ∈ decomposition.patch (seam (lo s)) := by
  refine Or.inr ⟨⟨s, false⟩, rfl, z, h.val+1/2,
    ⟨by linarith [h.prop.1], by linarith⟩,?_⟩
  change decomposition.inSlot s z (Manifold.Collars.intervalOrZero (-(1/2)+(h.val+1/2))) = _
  rw [show -(1/2)+(h.val+1/2) = h.val by ring, Manifold.Collars.intervalOrZero, dite_eq_left h.prop]

lemma patch_vertex_high (s z h) (k : 1/4 ≤ (h : ClosedBand).val) :
    decomposition.inSlot s z h ∈ decomposition.patch (seam (hi s)) := by
  refine Or.inr ⟨⟨s, true⟩, rfl, z, 1/2-h.val,
    ⟨by linarith [h.prop.2], by linarith⟩,?_⟩
  change decomposition.inSlot s z (Manifold.Collars.intervalOrZero (1/2-(1/2-h.val))) = _
  rw [sub_sub_cancel, Manifold.Collars.intervalOrZero, dite_eq_left h.prop]

lemma field_bound_off_patch (a : TorusFactor) (y : closedStage.Y) (h : y ∉ decomposition.patch a) :
    1/4 < a.sign * a.definingFunction y := by
  rcases HeightCuts.separatorCut.gluing.pushout.onto y with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · obtain ⟨⟨j, x⟩, rfl⟩ := vertexPieces.union.surjective x
    change 1/4 < _ * a.definingFunction (heightSplitting.seamInclusion
        ((vertexPieces.item j).point x))
    cases a with
    | slot s => rw [slotField_on_vertex]; norm_num [sign]
    | seam i =>
      have e : i ≠ j := by
        rintro rfl; exact h (Or.inl ⟨x, rfl⟩)
      rw [vertexField_on_vertex, ite_eq_right e]; norm_num [sign]
  obtain ⟨⟨s, z, t⟩, rfl⟩ := decomposition.slot.union.surjective x
  change 1/4 < _ * a.definingFunction (decomposition.inSlot s z t)
  cases a with
  | slot i =>
    rw [slotField_on_slot, sign]
    split
    · subst i
      have e : 3/4 < |t.val| := lt_of_not_ge fun he => h ⟨z,t,he,rfl⟩
      linarith
    norm_num
  | seam i =>
    rw [vertexField_on_slot, sign, one_mul]
    split_ifs
    · subst i
      have e : -(1/4) < t.val := lt_of_not_ge fun he => h (patch_vertex_low s z t he)
      exact lt_min (by norm_num) (by linarith)
    · subst i
      have e : t.val < 1/4 := lt_of_not_ge fun he => h (patch_vertex_high s z t he)
      exact lt_min (by norm_num) (by linarith)
    norm_num

open Skein.Retiming.Fixed in
lemma phase_eq_one (a : TorusFactor) (y : closedStage.Y) (h : 1/4 ≤ a.sign * a.definingFunction y)
    (v : ℝ) (good : v ∈ Ioo (-2 : ℝ) 2) :
    (traceCylinder a).u (closedStage.collar (v, y)) = 1 := by
  have pos : zero < late := by change 0 < (1:ℝ)/2; norm_num
  exact TorusFactor.phase_eq_one (t := quarter) (J := CylinderOperators.Insertion.band pos)
    a (show (1 : ℝ)/4 ∈ Ioo (0 : ℝ) (1/2) by constructor <;> norm_num) v y good h

lemma phase_off_patch (a : TorusFactor) (y : closedStage.Y) (h : y ∉ decomposition.patch a) (v : ℝ)
    (good : v ∈ Icc 0 (1/2)) :
    (traceCylinder a).u (closedStage.collar (v, y)) = 1 :=
  Calibration.phase_eq_one _ _ (field_bound_off_patch a y h).le v (by rcases good with ⟨_, _⟩; constructor <;> linarith)

end Decomposition.Calibration

open OAI.CategoryTheory.BigradedDG.Morita Decomposition.Calibration in
theorem Decomposition.calibratedTori : Decomposition.CalibratedTori Decomposition.Seams.decomposition :=
  ⟨calibration_empty, torusSupport, normalFrame_eq, phase_off_patch⟩

end

end OAI.Geometry.ExoticSphere
