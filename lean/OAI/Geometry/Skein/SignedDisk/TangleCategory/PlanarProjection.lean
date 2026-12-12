import OAI.Geometry.ExoticSphere.Disk.BarrelInsertion
import OAI.Geometry.Skein.SignedDisk.TangleCategory.BraidDiagram

/-!
The planar projection and boundary pairing of a tangle agree in the disk and box coordinates.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Set Function Filter _root_.Topology
open Projection (Space TransversePlane)
open Manifold.Gluing Manifold.Cutting
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory ExoticSphere.Diagram Skein ExoticSphere.Disk.Barrel
open MovieMap

abbrev coordinateHomeo : Space ≃ₜ Solid := (Homeomorph.prodAssoc ..).symm

lemma planeEquiv_projection (z : Space) :
    TangleCategory.planeEquiv (normalCoords (coordinateHomeo z)) = z.2 := by
  change _ = (z.2.1, z.2.2)
  rfl

lemma inDisk_iff (z : Space) : z.2 ∈ openDisk ↔ ‖normalCoords (coordinateHomeo z)‖ < 1 := by
  rw [← planeEquiv_projection z, planeEquiv_mem_openDisk]
  change dist _ 0 < 1 ↔ _
  rw [dist_zero_right]

lemma projection_planeEquiv (x : ℝ) (v : Skein.Euclidean 2) :
    normalCoords (coordinateHomeo (x, TangleCategory.planeEquiv v)) = v :=
  TangleCategory.planeEquiv.injective (planeEquiv_projection _)

lemma orderedPoints_eq (r : ExoticSphere.Disk.Barrel.Boundary) :
    r.toOrderedConfig.orderedDiagram.ends.pts = plateCoords ∘ r.point :=
  Ends.identify _ r.y_strict fun i => (extendEnds_mark ..).mpr (r.point_site i)

lemma pts_y (r : ExoticSphere.Disk.Barrel.Boundary) (i) :
    r.toOrderedConfig.orderedDiagram.ends.pts i = (r.y i, 0) := by
  rw [orderedPoints_eq]
  exact Prod.ext rfl (r.level _ (r.point_site i))

variable {p : ExoticSphere.Disk.Barrel.Ends} {w : BarrelFrame}
  (j : ExoticSphere.Disk.Barrel.Tangle p w)

/-- Rod in barrel. -/
abbrev basedTangle : TangleWithEnds p.l.toOrderedConfig p.r.toOrderedConfig :=
  tangleEquiv j.diskTangle

lemma far {x : ℝ} (b : Bool) (h : if b then 1 ≤ x else x ≤ -1) :
    IsProductAt (basedTangle j).field x (p.side b).toOrderedConfig.orderedDiagram.s := by
  obtain ⟨_, g, l, r⟩ := (basedTangle j).tangleFamily.productEnds
  cases b
  · have e := l 0 _ ((show x ≤ -1 from h).trans_lt (neg_lt_neg g))
    change IsProductAt _ _ (basedTangle j).leftEnd at e
    erw [(basedTangle j).lhs] at e
    exact e
  · have e := r 0 _ (g.trans_le (show 1 ≤ x from h))
    change IsProductAt _ _ (basedTangle j).rightEnd at e
    erw [(basedTangle j).rhs] at e
    exact e

lemma atEnd (b) :
    IsProductAt (basedTangle j).field (endpt b) (p.side b).toOrderedConfig.orderedDiagram.s :=
  far j b (by cases b <;> exact le_rfl)

lemma tipW (i) :
    coordinateHomeo (Generators.leftEndpoint (basedTangle j).toTangle i) =
      p.l.endpoint false i := by
  have eq : (basedTangle j).source = p.l.toOrderedConfig.orderedDiagram.ends :=
    Ends.ext (basedTangle j).lhs
  change coordinateHomeo (-1, (basedTangle j).source.pts i) = _
  rw [eq, pts_y]
  rfl

lemma tipE (i) :
    coordinateHomeo (Generators.rightEndpoint (basedTangle j).toTangle i) =
      p.r.endpoint true i := by
  have eq : (basedTangle j).target = p.r.toOrderedConfig.orderedDiagram.ends :=
    Ends.ext (basedTangle j).rhs
  change coordinateHomeo (1, (basedTangle j).target.pts i) = _
  rw [eq, pts_y]
  rfl

/-! ## Frames -/

private lemma ends {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    x ∈ Ioo (-1) 1 ∨ ∃ b, x = endpt b := by
  rcases hx.1.eq_or_lt with e|e
  · exact Or.inr ⟨false, e.symm⟩
  rcases hx.2.eq_or_lt with f|f
  · exact Or.inr ⟨true, f⟩
  exact Or.inl ⟨e, f⟩

lemma inDisk_frame (z : Space) (h : z.1 ∈ Icc (-1) 1) (m : z.2 ∈ openDisk) (v : Space) :
    (basedTangle j).field z v = TangleCategory.planeEquiv (w (coordinateHomeo z)
        (coordinateHomeo v)) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨y, rfl⟩ := plateCoords_range.symm.subset m
  obtain ⟨u, t⟩ := v
  obtain ⟨t, rfl⟩ := TangleCategory.planeEquiv.surjective t
  rcases ends (x:=x) h with b|⟨b,rfl⟩
  · refine (strand_frame j.diskTangle y ⟨x, b⟩ t u).trans ?_
    change TangleCategory.planeEquiv (w (chamberCoords (y, ⟨x, b⟩))
        (FramedFamily.derivAt Manifold.Collars.planeCylinder.inside.toOpenManifold ambientSpace
          chamberCoords (y, ⟨x, b⟩) (t, u))) = _
    rw [d_chamberCoords]; rfl
  rw [(atEnd j b).apply, orderedDiagram_frame]
  let z : Space := (endpt b, plateCoords y)
  have hx : |axisCoord (coordinateHomeo z)| = 1 := by
    change |endpt b| = 1
    cases b <;> simp [endpt]
  have r : coordinateHomeo z ∈ rim :=
    ⟨⟨hx.le, ((inDisk_iff z).mp m).le⟩, fun k => k.1.ne hx⟩
  have hw : w (coordinateHomeo z) = (p.side b).line (coordinateHomeo z) := by
    rw [(j.boundaryGerm.eventuallyEq_on_rim r).eq_of_nhds]
    cases b
    · exact (p.lining_left (x := coordinateHomeo z) (show (-1 : ℝ) < 0 by norm_num)).eq_of_nhds
    · exact (p.lining_right (x := coordinateHomeo z) (show (0 : ℝ) < 1 by norm_num)).eq_of_nhds
  change _ = TangleCategory.planeEquiv (w (coordinateHomeo z) _)
  rw [hw, Boundary.line_apply, projection_planeEquiv,
    show normalCoords (coordinateHomeo z) = y.val from projection_planeEquiv .., Boundary.pointFrame_val]
  rfl

include j in
private lemma dry {z : Space} (h : coordinateHomeo z ∈ barrel) (m : z.2 ∉ openDisk) :
    w (coordinateHomeo z) = 0 := by
  have t := le_of_not_gt ((inDisk_iff z).not.mp m)
  have r : coordinateHomeo z ∈ rim := ⟨h, fun k => not_lt_of_ge t k.2⟩
  exact ((j.boundaryGerm.eventuallyEq_on_rim r).trans (p.lining_zero t)).eq_of_nhds

lemma frame (z : Space) (h : coordinateHomeo z ∈ barrel) (v : Space) :
    (basedTangle j).field z v = TangleCategory.planeEquiv (w (coordinateHomeo z)
        (coordinateHomeo v)) := by
  by_cases m : z.2 ∈ openDisk
  · exact inDisk_frame j z (abs_le.mp h.1) m v
  rw [dry j h m, show (basedTangle j).field z = 0 from not_not.mp
      (fun q => m ((basedTangle j).inDisk q))]
  exact (map_zero TangleCategory.planeEquiv).symm

lemma mark_iff (z : Space) (h : coordinateHomeo z ∈ barrel) :
    z ∈ MovieMap.support (basedTangle j).field ↔ coordinateHomeo z ∈ TangleCategory.support w := by
  apply not_congr
  constructor
  · intro e
    apply DFunLike.ext
    rintro v
    obtain ⟨v, rfl⟩ := coordinateHomeo.surjective v
    apply TangleCategory.planeEquiv.injective
    rw [← frame j z h, e]
    exact (map_zero TangleCategory.planeEquiv).symm
  intro e
  apply DFunLike.ext
  intro v
  rw [frame j z h, e]
  exact map_zero TangleCategory.planeEquiv

lemma support_iff (z : Space) :
    z ∈ Generators.TangleSupport (basedTangle j).toTangle ↔ coordinateHomeo z ∈ j.support := by
  constructor
  · rintro ⟨m, hx⟩
    have h : coordinateHomeo z ∈ barrel :=
      ⟨abs_le.mpr hx, ((inDisk_iff z).mp ((basedTangle j).inDisk m)).le⟩
    exact ⟨h, (mark_iff j z h).mp m⟩
  rintro ⟨h, m⟩
  exact ⟨(mark_iff j z h).mpr m, abs_le.mp h.1⟩

def supportHomeo : Generators.TangleSupport (basedTangle j).toTangle ≃ₜ j.support :=
  coordinateHomeo.subtype (support_iff j)

private lemma far_side {x : ℝ} (h : x ∉ Icc (-1) 1) :
    ∃ b, if b = true then 1 ≤ x else x ≤ -1 := by
  rcases not_and_or.mp h with h|h
  · exact ⟨false, le_of_not_ge h⟩
  · exact ⟨true, le_of_not_ge h⟩

lemma level (f : Flat w) (z : Space) (m : z ∈ MovieMap.support (basedTangle j).field) :
    z.2.2 = 0 := by
  by_cases hz : z.1 ∈ Icc (-1) 1
  · obtain ⟨h, g⟩ := (support_iff j z).mp ⟨m, hz⟩
    exact f _ h g
  obtain ⟨b, hb⟩ := far_side hz
  have g : z.2 ∈ MovieMap.support (p.side b).toOrderedConfig.orderedDiagram.ends.field :=
    (far j b hb).mem.mp m
  rw [Ends.marked] at g
  obtain ⟨i, e⟩ := g
  rw [← e, pts_y]

lemma silhouette (f : Flat w) : Generators.InjectiveProjection (basedTangle j).toTangle := by
  refine ⟨fun x mx y my e => ?_, fun x m t => ?_⟩
  · have a := congrArg Prod.fst e; have b := congrArg Prod.snd e
    exact Prod.ext a (Prod.ext b
      ((level j f x mx).trans (level j f y my).symm))
  · let L : Space →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ TransversePlane)
    obtain ⟨_, d, n, h⟩ := (basedTangle j).regularFamily.normal m
    have k := kernel_le (d.of_le (by simp)) L.differentiableAt
      (n.self_of_nhds.mp m) (by rw [h]; exact (basedTangle j).regularFamily.rank m)
      (n.mono (fun y hy g => level j f y (hy.mpr g))) (h.symm ▸ t)
    rw [L.fderiv] at k
    exact one_ne_zero k

lemma upward (s : PositiveVertical w) (z : Space) (m : z ∈ MovieMap.support (basedTangle j).field) :
    0 < ((basedTangle j).field z (0, 0, 1)).1 := by
  by_cases hz : z.1 ∈ Icc (-1) 1
  · obtain ⟨h, g⟩ := (support_iff j z).mp ⟨m, hz⟩
    rw [frame j z h]
    exact s _ h g
  obtain ⟨b, hb⟩ := far_side hz
  have e := far j b hb
  change 0 < ((basedTangle j).field (z.1, z.2) _).1
  rw [e.apply]
  exact ((p.side b).toOrderedConfig.orderedDiagram.hasBlackboardEnds _ (e.mem.mp m)).1

def strandColoring (a : LocallyConstantColor j.support) :
    C(Generators.TangleSupport (basedTangle j).toTangle, Bool) :=
  ⟨fun z => a.color (coordinateHomeo z),
    (continuousOn_iff_continuous_domRestrict.mp a.continuousOn).comp (supportHomeo j).continuous⟩

lemma strandColoring_bij : Bijective (strandColoring j) := by
  constructor
  · intro _ _ e
    apply LocallyConstantColor.ext
    intro x h
    obtain ⟨z, rfl⟩ := coordinateHomeo.surjective x
    exact DFunLike.congr_fun e ⟨z, (support_iff j z).mpr h⟩
  intro f
  classical
  let g := f ∘ (supportHomeo j).symm
  let p (x : Solid) := if h : x ∈ j.support then g ⟨x, h⟩ else false
  have eq (x : j.support) : p x = g x := dite_eq_left x.property
  have c : ContinuousOn p j.support := by
    rw [continuousOn_iff_continuous_domRestrict,
      show j.support.domRestrict p = g from funext eq]
    exact f.continuous.comp (supportHomeo j).symm.continuous
  refine ⟨⟨p, c, fun x h => dite_eq_right h⟩, ?_⟩
  ext z
  change p (supportHomeo j z) = _
  rw [eq]
  exact congrArg f ((supportHomeo j).symm_apply_apply z)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid
