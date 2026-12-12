import OAI.Geometry.Skein.Collar.ReflectedEmbeddings
import OAI.Geometry.Skein.Collar.SmallColors
import OAI.Geometry.Skein.CylinderFamilies

/-!
Reflection of interval heights reverses the corresponding cylinder operation for both constant and
parameter-dependent heights.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.Collar
  OAI.Geometry.Skein.SeamAction

namespace Geometry.Skein.Collar.UnaryEmbedding
variable {h : PhaseMode} {a b : BoundaryColor h}

def familyArrow (p : UnaryEmbedding a b) (m : Topology.Prismᵒᵖ) :
    UnaryTerm (⟨a⟩ : FamilyColor h m) ⟨b⟩ := by
  let t := p.geometricArrow.map (atPoint h m)
  exact t

theorem Invertible.tooth {p : UnaryEmbedding a b} (g : p.Invertible) :
    p.geometricArrow.Invertible := by
  obtain ⟨q, l, r⟩ := g
  exact ⟨q.geometricArrow, by rw [← tooth_seq, l, tooth_refl], by rw [← tooth_seq, r, tooth_refl]⟩

end Geometry.Skein.Collar.UnaryEmbedding

namespace CategoryTheory.DG.UnaryTerm

variable {C : Type*} {D : Type*} [SubstitutionSystem C] [SubstitutionSystem D] {a b c : C}
    {k : C → D}

private theorem map_comp_aux (f : SubstitutionMap k) (p : UnaryTerm a b) (q : UnaryTerm b c) :
    map f (p.comp q) = (map f p).comp (map f q) :=
  ext (map_apply ..)

theorem Invertible.sends {p : UnaryTerm a b} (g : p.Invertible) (f : SubstitutionMap k) :
    (p.map f).Invertible := by
  obtain ⟨q, l, r⟩ := g
  exact ⟨q.map f,by rw [← map_comp_aux,l];exact ext (f.variable_eq ..),
    by rw [← map_comp_aux,r];exact ext (f.variable_eq ..)⟩

end CategoryTheory.DG.UnaryTerm

namespace Geometry.Skein.Cylinder.LabeledBoundary
open CylinderReparam (Interval)
open SeamGrammar.Inset

private abbrev intervalHeightReflection : HeightReflection Interval where
  roll := flipLittleDisk
  unit := flipLittleDisk_one
  mult := flipLittleDisk_mul
  switch h := by
    change (flipLittleDisk _).hi ≤ (flipLittleDisk _).lo
    rw [flipLittleDisk_hi, flipLittleDisk_lo]
    exact neg_le_neg h
  twice := flipLittleDisk_flip

attribute [local instance] intervalHeightReflection

universe u
variable {I : Type u} {S : I → Manifold.Collars.OrientedManifold 2}
variable {h : PhaseMode} {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2}
variable {p q : ∀ i, SurfacePoints h (X i)} {s t : SurfacePoints h Y}

private theorem Composition.operationAt_rev (a : LabeledBoundary.Composition Interval p q s t) :
    UnaryEmbedding.Match (fun i => cylinderFlip (q i) (p i)) (cylinderFlip t s)
      a.rev.operationAt (PhaseChange.minus.placement a.operationAt) := by
  refine ⟨a.used_rev, ?_⟩
  intro i hi hj
  change i ∈ a.used at hj
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
  rintro ⟨y, b⟩
  change _ = (a.operationAt.leg hj).ambient.f (y, Band.reflect b)
  have hv' : v.map roll ∈ a.rev.tiles :=
    List.mem_map_of_mem (List.mem_reverse.mpr hv)
  erw [a.operationAt_band hv, a.rev.operationAt_band hv']
  refine Prod.ext rfl (Subtype.ext ?_)
  change -(flipScale v.height.toHomothety).f b.val = v.height.f (-b.val)
  rw [flipScale_f, neg_neg]

variable (h S)

theorem cylinderFlip_natural_trivialHeight :
    UnaryTerm.Natural (mirror.comp (raiseTrivialHeight h S))
      ((raiseTrivialHeight h S).comp (minus h))
      (fun c => (cylinderFlip c.t c.s).classArrow) := by
  intro x c w
  change (cylinderFlip c.t c.s).sendPlacementClass (read w).rev.raise =
    substitute (a := x.post (fun d => d.operationMap.minus)) (c := c.operationMap.minus)
      (PhaseChange.minus.placementClass (read w).raise) (UnaryTerm.componentwise
        (fun i => (cylinderFlip (x.color i).t (x.color i).s).classArrow))
  obtain ⟨z, e⟩ := (read w).exists_interval_lift
  rw [← e, z.raise_erase, PhaseChange.placementClass_placement,
    ← show z.rev.erase = z.erase.rev from z.map_rev _ (fun _ => rfl), z.rev.raise_erase]
  exact z.operationAt_rev.erase

theorem cylinderFlip_natural_parameterHeight (m : Topology.Prismᵒᵖ) :
    UnaryTerm.Natural (mirror.comp ((raiseParameterHeight h S).map m))
      (((raiseParameterHeight h S).map m).comp ((minusFamilyColor h).map m))
      (fun c => (cylinderFlip c.t c.s).familyArrow m) := by
  intro x c w
  apply ExpressionFamily.ext
  intro b
  change (cylinderFlip c.t c.s).sendExpression ((read w).rev.sample b).operationAt.expression =
    substitute (a := x.post (fun d => GeometricColor.mk d.operationMap.minus)) (c := GeometricColor.mk c.operationMap.minus)
      (PhaseChange.minus.expression ((read w).sample b).operationAt.expression) (UnaryTerm.componentwise
        (fun i => (cylinderFlip (x.color i).t (x.color i).s).geometricArrow))
  rw [PhaseChange.expression_placement, show (read w).rev.sample b = ((read w).sample b).rev from
    (read w).map_rev _ (fun _ => rfl)]
  exact ((read w).sample b).operationAt_rev.expression

end Geometry.Skein.Cylinder.LabeledBoundary

end

end OAI
