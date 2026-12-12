import OAI.Geometry.ExoticSphere.CollarSlots.PlacementFamilies
import OAI.Geometry.Skein.Collar.PlacementClasses

/-!
Commuting squares of placements identify the operations on vacuum boundary data.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots
open Skein.Collar Skein.EnhancedSewing OAI.CategoryTheory.DG _root_.CategoryTheory Function

variable {h : PhaseMode}

abbrev space (x : TermContext (BoundaryColor h)) : ManifoldFamily :=
  ⟨x.Pos, fun i => (x.color i).region.chamber.inside⟩

structure PlacementFamily (x y : TermContext (BoundaryColor h)) where
  term (j : y.Pos) : Placement x.color (y.color j)
  disjoint_ranges : Placement.disjointUses term

namespace PlacementFamily

variable {x y z : TermContext (BoundaryColor h)}

lemma ext {f g : PlacementFamily x y} (e : ∀ j, f.term j = g.term j) : f = g := by
  cases f; cases g; cases funext e; rfl

def placement (f : PlacementFamily x y) :
    x.post GeometricColor.mk ⟶ y.post GeometricColor.mk :=
  ⟨fun j => (f.term j).expression, (Placement.disjointUses_expression_iff _).mpr f.disjoint_ranges⟩

def inducedMap (f : PlacementFamily x y) : x ⟶ y := (erase h).raw.map f.placement

def comp (f : PlacementFamily x y) (g : PlacementFamily y z) : PlacementFamily x z where
  term k := (g.term k).sub f.term f.disjoint_ranges

  disjoint_ranges := by
    intro _ _ _ h h'
    obtain ⟨⟨j, hg⟩, hf⟩ := h
    obtain ⟨⟨j', hg'⟩, hf'⟩ := h'
    cases f.disjoint_ranges hf hf'
    exact g.disjoint_ranges hg hg'

lemma placement_comp (f : PlacementFamily x y) (g : PlacementFamily y z) :
    (f.comp g).placement = f.placement ≫ g.placement :=
  TermContext.hom_ext fun k => (g.term k).expression_sub _ f.disjoint_ranges f.placement.apart

lemma inducedMap_comp (f : PlacementFamily x y) (g : PlacementFamily y z) :
    (f.comp g).inducedMap = f.inducedMap ≫ g.inducedMap := by
  unfold inducedMap; rw [placement_comp, Functor.map_comp]

def HasComponent (f : PlacementFamily x y) (i : x.Pos) (j : y.Pos)
    (e : Manifold.Collars.OrientedEmbedding ((space x).chamberSpace i) ((space y).chamberSpace j)) : Prop :=
  ∃ h : i ∈ (f.term j).used, ((f.term j).leg h).ambient = e

lemma HasComponent.comp {f : PlacementFamily x y} {g : PlacementFamily y z} {i j k} {e d}
    (hf : f.HasComponent i j e) (hg : g.HasComponent j k d) :
    (f.comp g).HasComponent i k (e.comp d) := by
  obtain ⟨h, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hg
  exact ⟨⟨⟨_, k⟩, h⟩, congrArg Embedding.ambient (Placement.leg_sub _ _ f.disjoint_ranges k h)⟩

lemma HasComponent.filmed {f : PlacementFamily x y} {i j e} (h : f.HasComponent i j e) :
    ∃ g, Expression.HasLeg (f.placement.term j) (.v i) g ∧ g.ambient = e :=
  let ⟨u, m⟩ := h
  ⟨_, (f.term j).has u, m⟩

def Maps (f : PlacementFamily x y) (F : space x ⟶ space y) : Prop :=
  ∀ i, f.HasComponent i _ (F.leg i)

variable {f g : PlacementFamily x y} {F : space x ⟶ space y}

lemma Maps.has (m : f.Maps F) {i j e} (v : F.Component i j e) : f.HasComponent i j e := by
  cases v; exact m i

lemma Maps.used (m : f.Maps F) {i j} :
    i ∈ (f.term j).used ↔ j = F.next i := by
  obtain ⟨u, _⟩ := m i
  exact ⟨fun h => f.disjoint_ranges h u, fun e => e.symm ▸ u⟩

lemma Maps.ext (m : f.Maps F) (n : g.Maps F) : f = g := by
  refine PlacementFamily.ext fun j =>
    Placement.ext (Set.ext fun _ => m.used.trans n.used.symm) fun i h k => ?_
  cases m.used.mp h
  apply Skein.Collar.Embedding.ext
  rw [(m i).choose_spec, (n i).choose_spec]

lemma Maps.comp {g : PlacementFamily y z} {G : space y ⟶ space z}
    (m : f.Maps F) (n : g.Maps G) :
    (f.comp g).Maps (F ≫ G) :=
  fun i => (m i).comp (n _)

lemma Maps.act (m : f.Maps F) : Active f.placement :=
  (TermContext.active_iff _).mpr fun i => let ⟨_, h, _⟩ := (m i).filmed; ⟨_, _, h⟩

lemma Maps.inducesMap (m : f.Maps F) : Active f.inducedMap :=
  (TermContext.active_iff _).mpr ((TermContext.active_iff _).mp m.act)

def unit (x : TermContext (BoundaryColor h)) : PlacementFamily x x where
  term := Placement.var x.color
  disjoint_ranges := by intro _ _ _ h k; exact Eq.trans (Eq.symm h) k

lemma unit_inducedMap : (unit x).inducedMap = 𝟙 x :=
  TermContext.hom_ext fun _ => Placement.erase_var ..

lemma maps_unit : (unit x).Maps (𝟙 _) := fun _ => ⟨rfl, rfl⟩

def cast (e : x = y) : PlacementFamily x y :=
  e ▸ unit x

lemma inducedMap_rekey (e : x = y) :
    (cast e).inducedMap = eqToHom e := by cases e; exact unit_inducedMap

lemma maps_rekey {n : ℕ} {a b : Fin n → BoundaryColor h} (k : ∀ i, a i = b i) :
    (cast (congrArg (TermContext.mk n) (funext k))).Maps
      (FamilyMap.reindex id (fun i => congrArg (fun c => c.region.chamber.inside) (k i))) := by
  cases funext k
  exact maps_unit

def normalize (f : PlacementFamily x y) : PlacementFamily x.normalize y.normalize :=
  (cast x.normalize_eq).comp (f.comp (cast y.normalize_eq.symm))

lemma format_inducedMap (f : PlacementFamily x y) :
    f.normalize.inducedMap = TermContext.normalization.map f.inducedMap := by
  change _ = x.fromNormalized ≫ f.inducedMap ≫ y.toNormalized
  rw [TermContext.fromNormalized_eq, TermContext.toNormalized_eq, normalize, inducedMap_comp,
      inducedMap_comp,
    inducedMap_rekey, inducedMap_rekey]

/-- Erase the effect on positions of normalizing a context. -/
def normalizeIso (x : TermContext (BoundaryColor h)) : space x ≅ space x.normalize :=
  FamilyMap.reindexIso _ _ (.refl _) fun i =>
    congrArg (fun c => c.region.chamber.inside) (x.normalize_color i)

lemma Maps.format (m : f.Maps F) :
    f.normalize.Maps ((normalizeIso x).inv ≫ F ≫ (normalizeIso y).hom) :=
  (maps_rekey x.normalize_color).comp
    (m.comp (maps_rekey fun i => (y.normalize_color i).symm))

end PlacementFamily
end CollarSlots

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots
open Skein.Collar OAI.CategoryTheory.DG Skein.EnhancedSewing _root_.CategoryTheory

structure VacuumContext (h : PhaseMode) where
  ctx : TermContext (BoundaryColor h)
  keys_zero : ∀ i, (ctx.color i).boundaryData = 0

variable {h : PhaseMode}

abbrev VacuumContext.space (x : VacuumContext h) := CollarSlots.space x.ctx

abbrev VacuumContext.placement (x : VacuumContext h) := x.ctx.post GeometricColor.mk

structure RealizedMap (x y : VacuumContext h) where
  familyMap : x.space ⟶ y.space
  placementFamily : PlacementFamily x.ctx y.ctx
  maps : placementFamily.Maps familyMap

structure GeometricSquare (h : PhaseMode) where
  arms : VacuumContext h
  vertices : VacuumContext h
  slots : VacuumContext h
  whole : VacuumContext h

  north : RealizedMap arms slots
  east : RealizedMap slots whole
  west : RealizedMap arms vertices
  south : RealizedMap vertices whole
  comm : north.familyMap ≫ east.familyMap = west.familyMap ≫ south.familyMap

structure ReversedComparison (p q : GeometricSquare h) where
  armMap : p.arms.space.minus ⟶ q.arms.space
  slotMap : p.slots.space.minus ⟶ q.slots.space
  vertexMap : p.vertices.space.minus ⟶ q.vertices.space
  unionMap : p.whole.space.minus ⟶ q.whole.space
  arm_bijective : armMap.Bijective
  slot_bijective : slotMap.Bijective
  vertex_bijective : vertexMap.Bijective
  union_bijective : unionMap.Bijective
  north : p.north.familyMap.minus ≫ slotMap = armMap ≫ q.north.familyMap
  west : p.west.familyMap.minus ≫ vertexMap = armMap ≫ q.west.familyMap
  east : p.east.familyMap.minus ≫ unionMap = slotMap ≫ q.east.familyMap
  south : p.south.familyMap.minus ≫ unionMap = vertexMap ≫ q.south.familyMap

abbrev emptyContext (h : PhaseMode) : TermContext (GeometricColor h) :=
  (ctx⟦⟧ : TermContext (BoundaryColor h)).post GeometricColor.mk

lemma PlacementFamily.nil_ext {y : TermContext (BoundaryColor h)} (f g : PlacementFamily ctx⟦⟧ y) :
    f = g :=
  PlacementFamily.ext fun _ => Placement.ext (Set.ext (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)

namespace VacuumContext

variable (x : VacuumContext h)

def emptyPlacements : PlacementFamily ctx⟦⟧ x.ctx where
  term i := {
    used := ∅
    active := {
      embeddings := fun i => Fin.elim0 i.val
      disjoint_ranges := by intro i; exact Fin.elim0 i.val
      flow := by
        rintro y (_|l) s (_|m)
        · intro t _
          change labelField ((x.ctx.color i).boundaryData.sideLabels s) y =
            labelField ((x.ctx.color i).boundaryData.sideLabels t) y
          rw [x.keys_zero]
          rfl
        · exact Fin.elim0 m.i.val
        · exact Fin.elim0 l.i.val
        · exact Fin.elim0 l.i.val
    }
  }
  disjoint_ranges := by intro _ _ i; exact Fin.elim0 i

def vacuumPlacement : emptyContext h ⟶ x.placement := x.emptyPlacements.placement

def vacuum : ctx⟦⟧ ⟶ x.ctx := x.emptyPlacements.inducedMap

end VacuumContext

namespace RealizedMap

variable {x y : VacuumContext h}

abbrev placement (f : RealizedMap x y) : x.placement ⟶ y.placement := f.placementFamily.placement

abbrev inducedMap (f : RealizedMap x y) := f.placementFamily.inducedMap

lemma act (f : RealizedMap x y) : Active f.placement := f.maps.act

lemma inducesMap (f : RealizedMap x y) : Active f.inducedMap := f.maps.inducesMap

lemma vacuumPlacement (f : RealizedMap x y) :
    x.vacuumPlacement ≫ f.placement = y.vacuumPlacement := by
  rw [placement, VacuumContext.vacuumPlacement, ← PlacementFamily.placement_comp,
      VacuumContext.vacuumPlacement, PlacementFamily.nil_ext
      (x.emptyPlacements.comp f.placementFamily) y.emptyPlacements]

end RealizedMap

namespace GeometricSquare
variable (p : GeometricSquare h)

lemma comm_placementFamily :
    p.north.placementFamily.comp p.east.placementFamily = p.west.placementFamily.comp
      p.south.placementFamily := by
  apply (p.north.maps.comp p.east.maps).ext
  rw [p.comm]
  exact p.west.maps.comp p.south.maps

lemma comm_placement :
    p.north.placement ≫ p.east.placement = p.west.placement ≫ p.south.placement := by
  unfold RealizedMap.placement; rw [← PlacementFamily.placement_comp, ← PlacementFamily.placement_comp, p.comm_placementFamily]

end GeometricSquare
end CollarSlots

end

end OAI.Geometry.ExoticSphere
