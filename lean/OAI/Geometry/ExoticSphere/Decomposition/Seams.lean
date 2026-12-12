import OAI.Geometry.ExoticSphere.CircleAction
import OAI.Geometry.ExoticSphere.Decomposition.HeightCuts
import OAI.Geometry.Manifold.Collars.BodyFilling
import OAI.Geometry.Manifold.Collars.PiecePartitions

/-!
The separator consists of eight vertex pieces and eleven torus cylinders. The endpoint charts
specify how the fiber and leg coordinates meet across each cylinder.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Sum (inl inr)

/-- Slot numbers in the order of (free) legs at each seam. -/
def incidentSlots : Seam → List Incidence.Slot := ![
  [0, 1, 3],
  [6, 7, 4],
  [9, 10, 5],
  [0, 4, 5],
  [6, 9, 8],
  [3, 10, 2],
  [1, 8],
  [7, 2]
]

abbrev LegIndex (i : Seam) := Fin (Seams.incidentSlots i).length

lemma legIndex_spec :
    ∀ i (d : IncidentSlots i), (Seams.incidentSlots i).idxOf d.val <
      (Seams.incidentSlots i).length := by
  decide

lemma leg_touches : ∀ i (j : LegIndex i), Incident i ((Seams.incidentSlots i).get j) := by decide

def legIndex (i) : IncidentSlots i ≃ LegIndex i where
  toFun d := ⟨_, legIndex_spec i d⟩
  invFun j := ⟨_, leg_touches i j⟩
  left_inv := by revert i; unfold LeftInverse; decide
  right_inv := by revert i; unfold RightInverse LeftInverse; decide

def jointIndex : (i : Seam) → LegIndex i → AttachingRegions.Port
  | 0 => port0
  | 1 => port1
  | 2 => port2
  | 3 => port3
  | 4 => port4
  | 5 => port5
  | 6 => port6
  | 7 => port7

def punctureChartsAt (i) (j : LegIndex i) : Port := ⟨i, (legIndex i).symm j⟩

def jointIndexEquiv : Decomposition.Port ≃ AttachingRegions.Port where
  toFun p := jointIndex p.1 (legIndex p.1 p.2)
  invFun := Sum.elim (Sum.elim (punctureChartsAt 0) (punctureChartsAt 3))
    (Sum.elim (Sum.elim (punctureChartsAt 1) (punctureChartsAt 2))
      (Sum.elim (Sum.elim (punctureChartsAt 4) (punctureChartsAt 5)) (Sum.elim (punctureChartsAt 6) (punctureChartsAt 7))))
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

def jointCharts : Parametrization AttachingRegions.boundary Port :=
  Manifold.Collars.Cylinder.relabel charts jointIndexEquiv

/-- Two ends 0/1 of a bar. -/
abbrev EndPair := Unit ⊕ Unit
/-- Four bars, each with two ends. -/
abbrev FourEndPairs := EndPair ⊕ EndPair ⊕ EndPair ⊕ EndPair

def vertexIndex : Seam ≃ FourEndPairs where
  toFun := ![inl (inl ()), inr (inl (inl ())), inr (inl (inr ())), inl (inr ()),
    inr (inr (inl (inl ()))), inr (inr (inl (inr ()))),
    inr (inr (inr (inl ()))), inr (inr (inr (inr ())))]
  invFun :=
    let f (x y : Seam) : EndPair → Seam := Sum.elim (fun _ => x) (fun _ => y)
    Sum.elim (f 0 3) (Sum.elim (f 1 2) (Sum.elim (f 4 5) (f 6 7)))
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

def vertexPieces : Manifold.Collars.BodyDecomposition Seam body :=
  let a := (Manifold.Collars.BodyDecomposition.one FourthHoleFilling.filledBody).plus (.one region3)
  let b :=
    (Manifold.Collars.BodyDecomposition.one FaceDecomposition.baseProduct).plus
      (.one FaceDecomposition.baseProduct)
  let c := (Manifold.Collars.BodyDecomposition.one region4).plus (.one region5)
  let d := (Manifold.Collars.BodyDecomposition.one region6).plus (.one region7)
  (a.plus (b.plus (c.plus d))).reindex vertexIndex

abbrev vertexPiece := vertexPieces.part

/-- Free lens in local leg order. -/
def legCharts : (i : Seam) → Parametrization (vertexPiece i).bd (LegIndex i)
  | 0 => shearCharts height0
  | 1 => shearCharts height1
  | 2 => shearCharts height2
  | 3 => shearCharts height3
  | 4 => shearCharts height4
  | 5 => shearCharts height5
  | 6 => CableFilling.freeCharts
  | 7 => CableFilling.freeCharts

lemma boundaryChart_index (i) (j : LegIndex i) (x) :
    (vertexPieces.item i).edge ((legCharts i).chart j x) = charts.chart (jointIndex i j) x := by
  fin_cases i <;> rfl

def boundaryCharts (i) : Parametrization (vertexPiece i).bd (IncidentSlots i) :=
  Manifold.Collars.Cylinder.relabel (legCharts i) (legIndex i)

lemma boundaryChart_compatibility (i) (d : IncidentSlots i) (x : Angles) :
    (vertexPieces.item i).edge ((boundaryCharts i).chart d x) = jointCharts.chart ⟨i, d⟩ x :=
  boundaryChart_index i (legIndex i d) x

lemma boundaryCharts_chart (i) (j : LegIndex i) (x) :
    (boundaryCharts i).chart ((legIndex i).symm j) x = (legCharts i).chart j x :=
  congrArg (fun j => (legCharts i).chart j x) ((legIndex i).apply_symm_apply j)

def slotIndex : Incidence.Slot ≃ AttachingRegions.Slot where
  toFun := ![0, 3, 10, 6, 1, 2, 4, 7, 9, 5, 8]
  invFun := ![0, 4, 5, 1, 6, 9, 3, 7, 10, 8, 2]
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

def slotReversed (s : Incidence.Slot) : Bool := s == 2 || s == 8

def slotBasisChange (s : Incidence.Slot) : TorusMatrix :=
  cond (slotReversed s) (flipSlot s) 1

lemma source_index : ∀ s,
    source.index (slotIndex s) = jointIndexEquiv (cond (slotReversed s) (high s) (low s)) := by decide

lemma target_index : ∀ s,
    target.index (slotIndex s) = jointIndexEquiv (cond (slotReversed s) (low s) (high s)) := by decide

lemma target_matrix : ∀ s,
    target.matrix (slotIndex s) = flipSlot s := by decide

lemma flip_sq : ∀ s, flipSlot s * flipSlot s = 1 := by decide

def slotCharts : Parametrization (tori AttachingRegions.Slot) Incidence.Slot :=
  (Manifold.Collars.Cylinder.relabel AttachingRegions.slotCharts slotIndex).reparametrize
    slotBasisChange

def slot (s : Incidence.Slot) :
    Manifold.Collars.BodyMap (Cylinder.manifold smoothTorus) corridors :=
  Manifold.Collars.Cylinder.Tube.incl gluing Seams.slotCharts slotReversed s

lemma slot_point (s : Incidence.Slot) (x t) :
    (slot s).point (x, t) = ((slotIndex s, (slotBasisChange s).act x),
        Manifold.Collars.Cylinder.reverseInterval (slotReversed s) t) := rfl

lemma source_chart (s : Incidence.Slot) (x : Angles) :
    gluing.left (slotIndex s, x) = jointCharts.chart (cond (slotReversed s) (high s) (low s))
      x := by
  have h := realizes_gluing.src.map_chart (slotIndex s) x
  change _ = charts.chart (source.index (slotIndex s)) ((1 : TorusMatrix).act x) at h
  rw [source_index, TorusMatrix.one_act] at h
  exact h

lemma target_chart (s : Incidence.Slot) (x : Angles) :
    gluing.right (slotIndex s, x) =
      jointCharts.chart (cond (slotReversed s) (low s) (high s)) ((flipSlot s).act x) := by
  have h := realizes_gluing.dest.map_chart (slotIndex s) x
  change _ = charts.chart (target.index (slotIndex s)) ((target.matrix (slotIndex s)).act x) at h
  rw [target_index, target_matrix] at h
  exact h

lemma slot_foot (s : Incidence.Slot) (x : Angles) :
    (slot s).edge (inl x) = jointCharts.chart (low s) x := by
  rw [slot, Manifold.Collars.Cylinder.Tube.foot]
  change (cond _ _ _ : (tori AttachingRegions.Slot).X → AttachingRegions.boundary.X) (slotIndex s,
      (slotBasisChange s).act x) = _
  unfold slotBasisChange
  cases h : slotReversed s
  · simp only [Bool.cond_false, source_chart, h, TorusMatrix.one_act]
  · simp only [Bool.cond_true, target_chart, h, ←TorusMatrix.mul_act, flip_sq, TorusMatrix.one_act]

lemma slot_head (s : Incidence.Slot) (x : Angles) :
    (slot s).edge (inr x) = jointCharts.chart (high s) ((flipSlot s).act x) := by
  rw [slot, Manifold.Collars.Cylinder.Tube.head]
  change (cond _ _ _ : (tori AttachingRegions.Slot).X → AttachingRegions.boundary.X) (slotIndex s,
      (slotBasisChange s).act x) = _
  unfold slotBasisChange
  cases h : slotReversed s
  · simp only [Bool.cond_false, target_chart, h, TorusMatrix.one_act]
  · simp only [Bool.cond_true, source_chart, h]

lemma slot_union :
    Bijective (fun z : Incidence.Slot × Cylinder.Space smoothTorus => (slot z.1).point z.2) :=
  Manifold.Collars.Cylinder.Tube.union gluing Seams.slotCharts slotReversed

end Decomposition.Seams
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Lattice.CableFilling Manifold.Surface Lattice.SolidTorus

abbrev SpherePants := DiskFamily RiemannSphere.smoothStructure (Fin 3)

/-- Orbit pants of each seam (before cone filling). -/
def pants : Seam → SpherePants := ![
  FourthHoleFilling.pants, Pants.pants, Pants.pants, CuspA.pants,
  CuspB.nodePants.pants, CuspC.nodePants.pants, CuspB.cableProfile.pants, CuspC.innerPants
]

def twistNumbers : Seam → Fin 3 → ℤ :=
  ![height0, height1, height2, height3, height4, height5, height6, height7]

abbrev baseBody (i) := CircleProduct.body (pants i)

abbrev twistedCharts (i) := shearCharts (twistNumbers i)

def leg : (i : Seam) → LegIndex i → Fin 3
  | 0 => id
  | 1 => id
  | 2 => id
  | 3 => id
  | 4 => id
  | 5 => id
  | 6 => freeIndex6
  | 7 => freeIndex7

def boundaryIndex (i) (d : IncidentSlots i) := leg i (legIndex i d)

def cableVertex : Bool → Seam
  | false => 6
  | true => 7

def filledLeg : Bool → Fin 3
  | false => 1
  | true => 0

lemma cableVertex_inj : Injective cableVertex := by unfold Injective; decide

lemma holes : ∀ i j, (∃ d, boundaryIndex i d = j) ∨ (∃ b, cableVertex b = i ∧ filledLeg b = j) := by decide

/-- From tube torus (positive longitude, positive meridian) to raw product leg. -/
def fillingMatrix : TorusMatrix := ⟨0, 1, -1, 2, rfl⟩

lemma vertical (x : Angles) :
    TorusMatrix.invertFirst.act x = (x.1⁻¹, x.2) := by
  simp [TorusMatrix.act, TorusMatrix.invertFirst]

def filledLeg_map (b : Bool) : smoothTorus.X → (CircleProduct.boundary 3).X :=
  (CircleProduct.parametrization 3).chart (filledLeg b) ∘ fillingMatrix.act

lemma filledLeg_local (b) :
    smoothTorus.atlas.LocalDiffeo (CircleProduct.boundary 3).atlas (filledLeg_map b) :=
  SmoothStructure.LocalDiffeo.comp fillingMatrix.isLocalDiffeomorph
    ((CircleProduct.parametrization 3).chart_local _)

lemma filledLeg_emb (b) : IsClosedEmbedding (filledLeg_map b) :=
  ((CircleProduct.parametrization 3).chart_closedEmbedding _).comp
    fillingMatrix.diffeomorph.toHomeomorph.isClosedEmbedding

def reverseLongitude : SolidTorus.Space ≃ₜ SolidTorus.Space :=
  (Homeomorph.inv Circle).prodCongr (.refl _)

lemma reversal :
    solid.PreservesCollar solid TorusMatrix.invertFirst.diffeomorph reverseLongitude := by
  refine CollaredManifold.PreservesCollar.certify (g := Prod.map Manifold.Surface.reflection id) ?_
    ?_ ?_
  · intro x t
    change _ = solid.collar.map (TorusMatrix.invertFirst.act x, t)
    rw [Seams.vertical]; rfl
  · exact fun _ => rfl
  · exact SmoothStructure.LocalDiffeo.prod Manifold.Surface.reflection.isLocalDiffeomorph
      CollarWidth.thickness.collaredDisk.inner.domain.atlas.id_local

open Sum (inl inr)

lemma target_six x : seam6.right x = inl (filledLeg_map false x) :=
  realizes_seam6.dest.map_chart () x

lemma source_six x : seam6.left x = inr x :=
  (realizes_seam6.src.map_chart () x).trans (congrArg inr (TorusMatrix.one_act x))

lemma target_seven x : seam7.right x = inr x :=
  (realizes_seam7.dest.map_chart () x).trans (congrArg inr (TorusMatrix.one_act x))

lemma source_seven x : seam7.left (TorusMatrix.invertFirst.act x) = inl (filledLeg_map true x) :=
  (realizes_seam7.src.map_chart () (TorusMatrix.invertFirst.act x)).trans
    (congrArg (inl ∘ (CircleProduct.parametrization 3).chart 0)
      (show slope7.act _ = fillingMatrix.act x by rw [← TorusMatrix.mul_act]; rfl))

def fill : (b : Bool) →
    Manifold.Collars.BodyFilling (baseBody (cableVertex b)) solid (vertexPiece (cableVertex b)).body
      (filledLeg_map b)
| false => Manifold.Collars.BodyFilling.ofGluing quotient6 (filledLeg_local false) (filledLeg_emb false)
    (CollaredManifold.PreservesCollar.refl _) (Diffeomorph.refl ..) false target_six source_six
| true => Manifold.Collars.BodyFilling.ofGluing quotient7 (filledLeg_local true) (filledLeg_emb true)
    reversal TorusMatrix.invertFirst.diffeomorph true source_seven (fun _ => target_seven _)

def unfilledPart : (i : Seam) → Manifold.Collars.BodyEmbedding (baseBody i) (vertexPiece i).body
  | 0 => .refl _
  | 1 => .refl _
  | 2 => .refl _
  | 3 => .refl _
  | 4 => .refl _
  | 5 => .refl _
  | 6 => (fill false).base
  | 7 => (fill true).base

lemma raw_fill (b) : unfilledPart (cableVertex b) = (fill b).base := by cases b <;> rfl

lemma leg_collar (i) (j : LegIndex i) (x) (t) :
    (vertexPiece i).body.collar.map ((legCharts i).chart j x, t) =
      (unfilledPart i).point ((baseBody i).collar.map ((twistedCharts i).chart (leg i j) x,
            t)) := by
  fin_cases i <;> rfl

lemma boundaryCharts_collar (i) (d : IncidentSlots i) (x) (t) :
    (vertexPiece i).body.collar.map ((boundaryCharts i).chart d x, t) =
      (unfilledPart i).point ((baseBody i).collar.map ((twistedCharts i).chart
            (boundaryIndex i d) x, t)) :=
  leg_collar i (legIndex i d) x t

lemma boundaryCharts_collar_rise (i) (d : IncidentSlots i) (x) (t) :
    (vertexPiece i).body.innerCollar ((boundaryCharts i).chart d x, t) =
      (unfilledPart i).inside ((baseBody i).innerCollar ((twistedCharts i).chart
            (boundaryIndex i d) x, t)) := by
  apply (vertexPiece i).body.inner.open_emb.injective
  rw [(vertexPiece i).body.map_innerCollar, (unfilledPart i).formula, (baseBody i).map_innerCollar]
  exact boundaryCharts_collar ..

lemma raw_all (i : Seam) (h : i ≠ 6 ∧ i ≠ 7) :
    Surjective (unfilledPart i).point ∧ Surjective (unfilledPart i).inside := by
  fin_cases i
  all_goals first
    | exact ⟨surjective_id,surjective_id⟩
    | exact (h.1 rfl).elim
    | exact (h.2 rfl).elim

end Decomposition.Seams
end

/-! ## Flows on each seam -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Lattice.CableFilling CircleAction

def fiberWeights : Seam → FramedFamily :=
  ![circleFamily, circleFamily, circleFamily, circleFamily, circleFamily, circleFamily, cableFamily,
      cableFamily.reverse]

def fiberAction : (i : Seam) → EquivariantPiece (fiberWeights i) (vertexPiece i).body
  | 0 => fourthHoleAction
  | 1 => firstPantsAction
  | 2 => secondPantsAction
  | 3 => cuspAAction
  | 4 => cuspBAction
  | 5 => cuspCAction
  | 6 => firstCableAction
  | 7 => secondCableAction

abbrev circleAction (i : Seam) : MulAction Circle (vertexPiece i).X where
  smul a := (fiberAction i).action a
  one_smul := (fiberAction i).one
  mul_smul := (fiberAction i).comp

lemma smooth_pants : ∀ i, Pants.HolomorphicCharts (pants i)
  | 0 => FourthHoleFilling.regular
  | 1 => Pants.regular
  | 2 => Pants.regular
  | 3 => CuspA.profile.regular
  | 4 => CuspB.nodePants.regular
  | 5 => CuspC.nodePants.regular
  | 6 => CuspB.cableProfile.regular
  | 7 => CuspC.regular

lemma fiberAction_base (i) (a) (x : Circle) (y) :
    (fiberAction i).action a ((unfilledPart i).point (x, y)) = (unfilledPart i).point (a*x, y) := by
  fin_cases i
  · exact pantsAction_apply (smooth_pants 0) (x, y) a
  · exact pantsAction_apply (smooth_pants 1) (x, y) a
  · exact pantsAction_apply (smooth_pants 2) (x, y) a
  · exact pantsAction_apply (smooth_pants 3) (x, y) a
  · exact pantsAction_apply (smooth_pants 4) (x, y) a
  · exact pantsAction_apply (smooth_pants 5) (x, y) a
  · exact firstCable_inl a _
  · exact secondCable_inl a _

open Bars
open Lattice.SolidTorus

lemma fiberAction_along (i : Seam) (d : IncidentSlots i) (x : Angles) (t : Half) (a : Circle) :
    let rim := fun p => (vertexPiece i).body.collar.map ((boundaryCharts i).chart d p, t)
    (fiberAction i).action a (rim x) = rim (a*x.1, x.2) := by
  dsimp only
  rw [boundaryCharts_collar, boundaryCharts_collar]
  let m := boundaryIndex i d
  obtain ⟨x, y⟩ := x
  change
    (fiberAction i).action a ((unfilledPart i).point ((baseBody i).collar.map
      ((CircleProduct.parametrization 3).chart m ((TorusMatrix.shear (twistNumbers i m)).act (x, y)), t))) =
    (unfilledPart i).point ((baseBody i).collar.map
      ((CircleProduct.parametrization 3).chart m ((TorusMatrix.shear (twistNumbers i m)).act (a*x, y)), t))
  rw [TorusMatrix.shear_act, TorusMatrix.shear_act, mul_assoc]
  exact fiberAction_base i a _ _

end Decomposition.Seams
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions

def decomposition : SeamDecomposition heightSplitting where
  cut := Manifold.Collars.BodyDecomposition.split vertexPieces
  slot := {
    component s := Manifold.Collars.BodyMap.partition (slot s)
    union := slot_union }
  commonBoundary := jointCharts
  seamBoundary := boundaryCharts
  boundary_eq := boundaryChart_compatibility
  lower_eq := slot_foot
  upper_eq := slot_head
  rotation := circleAction
  continuousRotation i := by
    let := circleAction i
    change ContinuousSMul Circle (vertexPiece i).X
    exact ⟨(fiberAction i).continuous_action⟩
  rotation_collar i d x t a := fiberAction_along i d x t a

end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere
