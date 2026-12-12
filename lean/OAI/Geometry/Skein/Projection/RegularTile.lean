import OAI.Geometry.Skein.Projection.BoundaryColorings

/-!
Specify the boundary links, degree and coloring of a regular rectangle and the corresponding
normalization of its chain map.
-/

namespace OAI.Geometry.Skein.Projection.RectangleMap

noncomputable section

open Lee.BasedTangle Lee.Diagram
open Lee.Complexes Lee.Complexes.ChainComplex
open scoped Matrix Classical
open Set Filter OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent

/-- Primitive operation axis. -/
structure Rectangle where
 W : FramedSurface
 a : ℝ
 b : ℝ
 l : ℝ
 r : ℝ

-- Geometry normalized, no movement map.
structure RegularTile (A B : OrientedBoundary) (u v : Word A B) where
 box : Rectangle
 boundary : BoundaryReadings box.W box.a box.b box.l box.r u v
 regular : RegularSlab (fun _ : ℝ => box.W) 0 box.a box.b
 thin : AdmitsProjection box.W box.a box.b box.l box.r

variable {A B C : OrientedBoundary} {u v w : Word A B}

namespace RegularTile
variable (e : RegularTile A B u v)

abbrev support := e.box.W.rectangle e.box.a e.box.b e.box.l e.box.r

abbrev border := e.box.W.border e.box.a e.box.b e.box.l e.box.r

abbrev quantumDegree := boundaryCard A B - Topology.AlexanderSpanier.χ e.support

def Map :=
  {f : u.basedComplex.complex.Matrices v.basedComplex.complex // f ∈
      u.basedComplex.complex.Hom v.basedComplex.complex 0 e.quantumDegree}

lemma measure : RectangleEulerCount e.support e.border :=
  rectangleEulerCount (σ := fun _ : ℝ => e.box.W) e.regular e.boundary.regularBoundary e.thin
    e.boundary.eulerCount_boundary

-- Local map predicate.
def ConstantOnComponents (f : u.basedComplex.complex.Matrices v.basedComplex.complex) : Prop :=
    ∀ (x : u.basedComplex.CompatiblePairs v.basedComplex), atBoth f x ≠ 0 → ∀ S T : e.border,
      Quasicomponent.mk e.support (_root_.Set.inclusion e.boundary.boundary_subset S) =
        Quasicomponent.mk e.support (_root_.Set.inclusion e.boundary.boundary_subset T) →
      e.boundary.boundaryColoring x S = e.boundary.boundaryColoring x T

structure Normalized (m : e.Map) where
 base_coeff : atBoth m.val (u.basedComplex.basePair v.basedComplex) = 1
 component_condition : e.ConstantOnComponents m.val

variable {e}

lemma Normalized.works {m : e.Map} (v : Normalized e m) :
    RealizesMap e.box.W e.box.a e.box.b e.box.l e.box.r (MovieMap.mk u _ _ m.val m.prop) :=
  (e.boundary.realizesMap_iff_component_condition e.measure e.thin rfl m.prop).mpr ⟨v.base_coeff,
      v.component_condition⟩

variable (e)

lemma normalized_of_realizes {m : e.Map} (v : RealizesMap e.box.W e.box.a e.box.b e.box.l e.box.r
    (MovieMap.mk u _ _ m.val m.prop)) : Normalized e m :=
 match (e.boundary.realizesMap_iff_component_condition e.measure e.thin rfl m.prop).mp v with
 | ⟨a,b⟩ => ⟨a,b⟩

lemma exists_normalizedMap : ∃ (m : e.Map), Normalized e m := by
 classical
 obtain ⟨⟨x, y, q, f, i⟩, p, d, h⟩ := e.boundary.exists_realizingMap e.measure e.thin
 change x = u at p; change y = v at d; subst x; subst y

 have eq : q = e.quantumDegree := h.q_eq
 subst q
 exact ⟨⟨f, i⟩, e.normalized_of_realizes h⟩

def chainMap : e.Map := (e.exists_normalizedMap).choose

lemma normalized_chainMap : Normalized e e.chainMap := e.exists_normalizedMap.choose_spec

theorem canonical {m : e.Map} (h : Normalized e m) :
    Homotopic u.basedComplex.complex v.basedComplex.complex 0 e.quantumDegree e.chainMap.val
      m.val := by
   have t := e.normalized_chainMap.works.equivalent h.works e.measure e.thin
   cases t
   assumption

theorem project {m : e.Map}
   (t : Homotopic u.basedComplex.complex v.basedComplex.complex 0 e.quantumDegree e.chainMap.val
       m.val) : Normalized e m := by
 apply e.normalized_of_realizes
 exact e.normalized_chainMap.works.transport (MovieMap.Homotopic.mk t)

theorem constantOnComponents {f} (h : b0 e.support = b0 e.border) : e.ConstantOnComponents f :=
 fun x _ => (e.boundary.colorRelation_iff_points e.measure x).mp
   (e.boundary.colorRelation_full e.measure h x)

end RegularTile

end

end OAI.Geometry.Skein.Projection.RectangleMap
