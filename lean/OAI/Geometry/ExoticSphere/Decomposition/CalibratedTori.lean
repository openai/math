import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams
import OAI.Geometry.ExoticSphere.Detection.Cutting

/-!
At the ends of the slots, transverse probes specify the supports and conormal framings of the
nineteen torus diagrams.
-/

namespace OAI.Geometry

noncomputable section

open Manifold.Gluing Manifold.Cutting
open Function Set

open ExoticSphere.Detection.Cutting
open ExoticSphere.Incidence
open scoped _root_.Manifold

variable {r : ExoticSphere.Decomposition.HeightSplitting}

abbrev ExoticSphere.Decomposition.SeamDecomposition.inSlot
    (p : ExoticSphere.Decomposition.SeamDecomposition r) (s : Slot)
    (z : ExoticSphere.Decomposition.Angles) (h : ClosedBand) :
    closedStage.Y :=
  r.slotInclusion ( (p.slot.component s).point (z, h) )

structure ExoticSphere.Decomposition.SlotEnd where
  slot : Slot
  high : Bool

abbrev ExoticSphere.Decomposition.SlotEnd.seam (d : ExoticSphere.Decomposition.SlotEnd) :=
  if d.high then hi d.slot else lo d.slot

def ExoticSphere.Decomposition.slotEnds :
    ExoticSphere.SeamTori.TorusFactor → Set ExoticSphere.Decomposition.SlotEnd
  | .seam i => {d | d.seam = i}
  | .slot s => {d | d.slot = s}

abbrev Manifold.Collars.intervalOrZero : ℝ → ClosedBand :=
  fun x => if h : x ∈ ClosedBand then ⟨x, h⟩ else ⟨0, by constructor <;> norm_num⟩

def ExoticSphere.Decomposition.SlotEnd.outwardHeight (d : ExoticSphere.Decomposition.SlotEnd)
    (t : ℝ) :
    ClosedBand :=
  Manifold.Collars.intervalOrZero (if d.high then 1/2 - t else -(1/2) + t)

def ExoticSphere.Decomposition.SeamDecomposition.normalMap
    (p : ExoticSphere.Decomposition.SeamDecomposition r) (d : ExoticSphere.Decomposition.SlotEnd)
    (z : ExoticSphere.Decomposition.Angles)
    (a : Skein.Euclidean 2) : closedStage.X :=
  closedStage.collar (1/4 + a 0, p.inSlot d.slot z (d.outwardHeight (a 1)))

def ExoticSphere.Decomposition.SeamDecomposition.patch
    (p : ExoticSphere.Decomposition.SeamDecomposition r) :
    ExoticSphere.SeamTori.TorusFactor → Set closedStage.Y
  | .slot s => {y | ∃ z h, |(h : ClosedBand).val| ≤ 3/4 ∧ p.inSlot s z h = y}
  | .seam i =>
      range (r.seamInclusion ∘ (p.cut.incl i).point) ∪
      {y | ∃ d : ExoticSphere.Decomposition.SlotEnd, d.seam = i ∧ ∃ z t,
        t ∈ Icc (-(1/2)) (1/4) ∧ p.inSlot d.slot z (d.outwardHeight t) = y}

structure ExoticSphere.Decomposition.CalibratedTori
    (p : ExoticSphere.Decomposition.SeamDecomposition r) :
    Prop where
  noInputs (a : ExoticSphere.SeamTori.TorusFactor) : (traceCylinder a).rep.slots = []
  support_eq (a : ExoticSphere.SeamTori.TorusFactor) : (traceCylinder a).rep.sheet.support =
    {x | ∃ d ∈ ExoticSphere.Decomposition.slotEnds a, ∃ z, p.normalMap d z 0 = x}
  normalFrame (a : ExoticSphere.SeamTori.TorusFactor) (d : ExoticSphere.Decomposition.SlotEnd) (h : d ∈ ExoticSphere.Decomposition.slotEnds a) (z : ExoticSphere.Decomposition.Angles) (v : Skein.Euclidean 2) :
    (traceCylinder a).rep.sheet.frame (p.normalMap d z 0)
      (mfderiv 𝓘(ℝ, Skein.Euclidean 2) 𝓘(ℝ, Skein.AmbientSpace) (p.normalMap d z) 0 v) = v
  phase_off_patch (a : ExoticSphere.SeamTori.TorusFactor) (y : closedStage.Y) (h : y ∉ p.patch a) (v : ℝ) (good : v ∈ Icc 0 (1/2)) :
    (traceCylinder a).u (closedStage.collar (v, y)) = 1

end

end OAI.Geometry
