import OAI.Geometry.LittleDisks.Strips
import OAI.Geometry.Skein.Collar.BandPlacement
import OAI.Geometry.Skein.HeightReflection
import OAI.Geometry.Skein.MarkingDiagrams
import OAI.Geometry.Skein.PairedProjections

/-!
Normalizing the realization of a labeled cylinder gives a natural isomorphism compatible with
transport and reflection.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder OAI.Geometry.Skein.Collar
  OAI.Geometry.Skein.SeamAction

namespace CategoryTheory.DG.UnaryTerm

variable {C : Type*} {D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]
  {n : ℕ} {a b : Fin n → C}

def reverseMap (p : ∀ i, UnaryTerm (a i) (b i)) :
    (TermContext.mk n a).reverse ⟶ TermContext.mk n b :=
  (TermContext.mk n a).revIso.inv ≫ componentwise p

theorem iso_reverseMap (p : ∀ i, UnaryTerm (a i) (b i)) (g : ∀ i, (p i).Invertible) :
    IsIso (reverseMap p) := by
  have : IsIso (componentwise p) := mapOfEq_plain p ▸ iso_mapOfEq p g rfl rfl
  unfold reverseMap
  infer_instance

theorem map_reverseMap {k : C → D} (r : SubstitutionMap k) (p : ∀ i, UnaryTerm (a i) (b i)) :
    r.raw.map (reverseMap p) = reverseMap (fun i => map r (p i)) := by
  rw [reverseMap, CategoryTheory.Functor.map_comp, SubstitutionMap.map_revInv, map_componentwise]
  rfl

theorem Natural.reverseMap_square {u : C → C} {v w : C → D}
    (m : SubstitutionMap u) (r : SubstitutionMap v) (s : SubstitutionMap w)
    (p : ∀ c, UnaryTerm (v (u c)) (w c))
    (h : Natural (m.comp r) s p)
    {x y : TermContext C} (f : x ⟶ y) :
    r.raw.map (TermContext.mirror.map (m.raw.map f)) ≫ reverseMap (fun i => p (y.color i)) =
      reverseMap (fun i => p (x.color i)) ≫ s.raw.map f := by
  unfold reverseMap TermContext.mirror
  dsimp only
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, SubstitutionMap.map_revInv,
    SubstitutionMap.map_revHom, assoc, assoc, Iso.hom_inv_id_assoc, assoc]
  exact congrArg (_ ≫ ·) (h.trans.naturality f)

theorem reverseMap_one {c d : C} (p : UnaryTerm c d) :
    reverseMap (fun _ : Fin 1 => p) = componentwise (fun _ : Fin 1 => p) := by
  have e : (TermContext.only c).revIso.inv = 𝟙 (TermContext.only c) := by
    rw [← TermContext.select_id]
    exact TermContext.select_congr (mh := Fin.rev_injective) (fun _ => Subsingleton.elim
        (α := Fin 1) ..)
  erw [reverseMap, e, id_comp]

end CategoryTheory.DG.UnaryTerm

namespace Geometry.Skein.CupDescent.RealizationFunctors

universe u
variable {I : Type u} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

def spacedFunctor : SpacedLabels h Y ⥤ TotalContext (FamilyColor h) :=
  OrderedTotalContext.symmetric _ ⋙ (LabeledBoundary.raiseParameterHeight h Y).totalMap

def unspacedFunctor : UnspacedLabels h Y ⥤ TermContext (BoundaryColor h) :=
  OrderedTotalContext.symmetric _ ⋙ ConstantIndex.drop Topology.Prismᵒᵖ
    (TermContext (LabeledBoundary.UnspacedBoundary h Y)) ⋙
    (LabeledBoundary.raiseTrivialHeight h Y).raw

theorem spacedFunctor_tight : PreservesSlots (spacedFunctor h Y) :=
  (OrderedTotalContext.strictOnSlots _).preservesSlots.comp
    (LabeledBoundary.raiseParameterHeight h Y).strictOnSlots.preservesSlots

theorem unspacedFunctor_tight : PreservesSlots (unspacedFunctor h Y) :=
  (OrderedTotalContext.strictOnSlots _).preservesSlots.comp
    ((ConstantIndex.strictOnSlots _ _).preservesSlots.comp
      (LabeledBoundary.raiseTrivialHeight h Y).preservesSlots_raw)

def unspacedFunctorR :
    reflectUnspaced h Y ⋙ unspacedFunctor h Y ≅ unspacedFunctor h Y ⋙ (minus h).raw := by
  refine NatIso.ofComponents (fun x => ?_) ?_
  · exact @asIso _ _ _ _ _ (UnaryTerm.iso_reverseMap
      (fun i => (cylinderFlip (x.fiber.obj.color i).t (x.fiber.obj.color i).s).classArrow)
      (fun _ => (cylinderFlip_twoWay _ _).pin))
  · intro x y f
    have e :=
      UnaryTerm.Natural.reverseMap_square _ _ _ _ (LabeledBoundary.cylinderFlip_natural_trivialHeight Y h)
        f.fiber.hom
    exact e

def realizeLabel (m : Topology.Prismᵒᵖ) (c : LabeledBoundary.SpacedBoundary h Y m) :=
  (cylinderFlip c.t c.s).familyArrow m

private theorem hold {m n} (k : m ⟶ n) (x : TermContext (LabeledBoundary.SpacedBoundary h Y m)) :
    (IndexedSubstitution.rename (C := FamilyColor h) k).raw.map (UnaryTerm.reverseMap
        (fun i => realizeLabel h Y m (x.color i))) =
      UnaryTerm.reverseMap (fun i => realizeLabel h Y n
          ((x.post (IndexedSubstitution.carry (C := LabeledBoundary.SpacedBoundary h Y) k)).color
            i)) := by
  rw [UnaryTerm.map_reverseMap]
  rfl

def spacedFunctorR :
    reflectSpaced h Y ⋙ spacedFunctor h Y ≅ spacedFunctor h Y ⋙ (minusFamilyColor h).totalMap := by
  refine NatIso.ofComponents (fun x => ?_) ?_
  · exact (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat (FamilyColor h))
        x.base).mapIso (@asIso _ _ _ _ _
      (UnaryTerm.iso_reverseMap (fun i => realizeLabel h Y x.base (x.fiber.obj.color i))
        (fun i => (cylinderFlip_twoWay (x.fiber.obj.color i).t
          (x.fiber.obj.color i).s).tooth.sends (atPoint h x.base))))
  · intro x y f
    refine Grothendieck.ext rfl ?_
    erw [eqToHom_refl, id_comp]
    have e := UnaryTerm.Natural.reverseMap_square _ _ _ _
      (LabeledBoundary.cylinderFlip_natural_parameterHeight Y h y.base) f.fiber.hom
    refine e.trans ?_
    exact congrArg (· ≫ _) (hold h Y f.base x.fiber.obj).symm

theorem erase_reflection (x : SpacedLabels h Y) :
    (forgetGeometry h).map ((spacedFunctorR h Y).hom.app x) =
      (unspacedFunctorR h Y).hom.app ((forgetSpacing h Y).obj x) :=
  UnaryTerm.map_reverseMap ((eraseFamilyColor h).map x.base)
    (fun i => realizeLabel h Y x.base (x.fiber.obj.color i))

end Geometry.Skein.CupDescent.RealizationFunctors

end

end OAI

/-! ## `SpacedLabels` is in stage normal form -/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  Collar SeamAction

open SpatialAlgebra

namespace SpatialAlgebra
variable {ι : Type} {h : PhaseMode} {P : Topology.Prism}

namespace Operation

variable {a c : ι → Color (allSignatures h) P} {b d : Color (allSignatures h) P}

theorem agrees {f : SpatialAlgebra.Operation a b} {g : SpatialAlgebra.Operation c d}
    (u : ∀ i, a i = c i) (v : b = d)
    (w : f.used = g.used)
    (k : ∀ p, HEq (f.op p) (g.op p)) :
    HEq f g := by
  cases funext u; cases v
  obtain ⟨s, m⟩ := f
  obtain ⟨t, n⟩ := g
  cases w
  have e : m = n := OperationFamily.ext (fun p => eq_of_heq (k p))
    (funext fun _ => funext fun _ => Unit.ext ..)
  cases e; rfl

end Operation
end SpatialAlgebra

namespace Cylinder

variable {h : PhaseMode} {ι : Type} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

theorem cylinder_color (p q : SurfacePoints h Y) (P : Topology.Prism) :
    (intervalColor p q).realizeSpatial P = (BoundaryPrism.labels P p q).color := by
  unfold BoundaryColor.realizeSpatial BoundaryPrism.color
  congr 1
  exact funext fun _ => (Boundary.labels_signature p q).symm

namespace LabeledBoundary.Composition

variable [Finite ι] {p q : ∀ i, SurfacePoints h (X i)} {s t : SurfacePoints h Y}

private theorem operationAt_op
    (b : Placement (fun i => intervalColor (p i) (q i)) (intervalColor s t))
    {u : Set ι} {r : ∀ i : u, Rect (X i) Y}
    (e : b.used = u)
    (w : ∀ i hi hj, b.leg (i := i) hi = (r ⟨i, hj⟩).stroke)
    {o : Insertion (fun i : u => (Boundary.labels (p i) (q i)).signature)
        (Boundary.labels s t).signature}
    (k : Realizes r 0 o)
    {v} {f : Expression.SpatialOperationOp (fun i => intervalColor (p i) (q i))
        (intervalColor s t) v}
    (h : b.expression.Realizes f) :
    HEq f o := by
  cases e
  cases h.used.symm.trans b.used_expression
  rw [h.ext (Expression.realizes_placement b)]
  exact b.active.heq_plays (fun i => w i i.prop i.prop) k

theorem operation_eq_realizeHeights (a : LabeledBoundary.Composition (CouponArray.Height P) p q s
      t) :
    HEq a.operationFamily.operation (a.realizeHeights (up _)).operation := by
  refine Operation.agrees (fun _ => cylinder_color ..) (cylinder_color ..)
    ((used_operationFamily a).trans (used_realizeHeights ..).symm) (fun b => ?_)
  have h := (a.realizeHeights (up _)).realizes b
  rw [show (a.realizeHeights (up _)).phaseLog b = 0 from rfl, map_zero] at h
  refine operationAt_op (a.sample b).operationAt ((a.used_sample b).trans
      (used_realizeHeights ..).symm)
    (fun i hi hj => ?_) h (a.operationFamily.realizesFamily b)
  rw [operationAt_used, used_sample] at hi
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
  have sh : (v.map (CouponArray.PlacementFamily.eval b).act) ∈ (a.sample b).tiles :=
    List.mem_map_of_mem hv
  have gh : v.realizeHeights (up _) ∈ (a.realizeHeights (up _)).tiles :=
    List.mem_map_of_mem hv
  erw [operationAt_band _ sh, (a.realizeHeights (up _)).box_eq _ (v.realizeHeights (up _)).box gh]
  rfl

end LabeledBoundary.Composition
end Cylinder

namespace CupDescent.RealizationFunctors

universe u
variable {I : Type u} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

theorem project_realization :
    spacedFunctor h Y ⋙ project h = realizeSpaced h Y ⋙ IndexedBoundary.directOperationFunctor h
      Y := by
  unfold spacedFunctor project realizeSpaced IndexedBoundary.directOperationFunctor
    IndexedBoundary.operationFunctor
  rw [← CategoryTheory.Functor.assoc _ (OrderedTotalContext.symmetric _)
      ((IndexedBoundary.operationMap h Y).totalMap),
    IndexedSubstitution.Map.orderedTotalMap_symmetric]
  rw [CategoryTheory.Functor.assoc, CategoryTheory.Functor.assoc,
    ← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  exact congrArg _ (IndexedSubstitution.Map.totalMap_eq_of_term
    (fun _ _ => cylinder_color ..)
    (fun _ _ _ v => (LabeledBoundary.read v).operation_eq_realizeHeights))

end CupDescent.RealizationFunctors

namespace PhasedTangle
open Manifold.Gluing Manifold.Cutting TangleCategory FramedFamily

variable {h : PhaseMode} {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
  {a : ∀ i, Background h (M i)} {b : Background h N}

/-- An operation with an onto slot is determined by its legs and gauges. -/
theorem Insertion.ext_onto {f g : Insertion a b} (i : ι)
    (u : Function.Surjective (f.placements i).f)
    (e : f.placements = g.placements) (s : f.gauges = g.gauges) :
    f = g := by
  have o : ∀ y, y ∈ f.interiorPlacements.image := fun y =>
    Set.mem_iUnion.mpr ⟨i, u y⟩
  refine Insertion.ext (by rw [e]; intros; rfl) s ?_ ?_
  · funext x
    apply tangle_ext
    refine GaugedPlacements.frame_unique (A := f.interiorPlacements) (fun j => ?_)
      (fun _ w => (w (o _)).elim)
    change pullFrame _ (f.placements j).f _ = pullFrame _ (f.placements j).f _
    rw [f.pull_insertRaw, e, g.pull_insertRaw]
  · funext x
    have eq : f.interiorPlacements = g.interiorPlacements := by cases f; cases g; cases e; cases s; rfl
    have r : f.interiorPlacements.PullsBack (fun j => (x j).field) (f.insert x).field :=
      f.pull_insert x
    refine DecoratedTangle.ext (r.unique ?_ (fun _ w => (w (o _)).elim))
    rw [eq]; exact g.pull_insert x

end PhasedTangle

namespace SpatialAlgebra.Operation
variable {ι : Type} {h : PhaseMode} {P : Topology.Prism}
variable {a c : ι → Color (allSignatures h) P} {b d : Color (allSignatures h) P}

theorem agrees_onto {f : SpatialAlgebra.Operation a b} {g : SpatialAlgebra.Operation c d}
    (u : ∀ i, a i = c i) (v : b = d)
    (w : f.used = g.used)
    (i : ι) (h : i ∈ f.used) (o : ∀ p, Function.Surjective (f.leg p h).embedding.f)
    (r : ∀ p j hf hg, HEq (f.leg p (show j ∈ f.used from hf))
                           (g.leg p (show j ∈ g.used from hg))) :
    HEq f g := by
  cases funext u; cases v
  obtain ⟨_, _⟩ := f
  obtain ⟨_, _⟩ := g
  cases w
  exact agrees (fun _ => rfl) rfl rfl (fun p => heq_of_eq <|
    Insertion.ext_onto ⟨i, h⟩ (o p)
      (funext fun j => congrArg Leg.embedding (eq_of_heq (r p j j.prop j.prop)))
      (funext fun j => congrArg Leg.gauge (eq_of_heq (r p j j.prop j.prop))))

end SpatialAlgebra.Operation

namespace CupDescent.RealizationFunctors

private theorem unary_focus {h : PhaseMode} {ι : Type} [Finite ι]
    {X : ι → Manifold.Collars.OrientedManifold 2}
    (p q : ∀ i, SurfacePoints h (X i)) (P : Topology.Prism) (i) :
    HEq (Unary.atInput (fun j => (BoundaryPrism.labels P (p j) (q j)).color)
        i (BoundaryPrism.labels P (p i) (q i)).unflip)
      ((UnaryEmbedding.representative (fun j => intervalColor (p j) (q j)) i
        (cylinderFlip (p i) (q i))).expression.operation P) := by
  rw [Placement.expression_operation]
  refine Operation.agrees_onto (fun _ => (cylinder_color ..).symm)
    (congrArg Color.minus (cylinder_color (q i) (p i) P).symm)
    ((Unary.used_atInput ..).trans (UnaryEmbedding.used_representative ..).symm)
    i (Unary.mem_atInput ..) ?_ ?_
  · intro p
    rw [Unary.leg_atInput]
    exact flipBand_involutive.surjective
  · intro b j h k
    rw [Unary.used_atInput] at h
    obtain rfl : j = i := h
    rw [Unary.leg_atInput]
    apply heq_of_eq
    refine Leg.ext ?_ rfl rfl
    exact (congrArg Embedding.ambient (UnaryEmbedding.representative_leg
      (u := fun l => intervalColor (p l) (q l)) j (cylinderFlip (p j) (q j)))).symm

private theorem revRow {C : Type*} [SubstitutionSystem C] {D : Type*} [SubstitutionSystem D]
    {K : Type*} [Category* K] (F : TermContext D ⥤ K)
    {k : C → D} (r : SubstitutionMap k)
    {n : ℕ} {a b : Fin n → C} {c d : Fin n → D}
    (p : ∀ i, UnaryTerm (a i) (b i))
    (f : TermContext.mk n c ⟶ TermContext.mk n d)
    (e : ∀ i, k (a i) = c i) (g : ∀ i, k (b i) = d i)
    (w : ∀ i, HEq (r.term ((UnaryTerm.componentwise p).term i)) (f.term i)) :
    HEq (F.map (r.raw.map (UnaryTerm.reverseMap p)))
      (F.map (TermContext.mk n c).revIso.inv ≫ F.map f) := by
  cases funext e
  cases funext g
  have : r.raw.map (UnaryTerm.componentwise p) = f := TermContext.hom_ext (fun i => eq_of_heq (w i))
  erw [UnaryTerm.reverseMap, r.raw.map_comp, SubstitutionMap.map_revInv, this, F.map_comp]

private def reindexFamily {h : PhaseMode} {m : Topology.Prismᵒᵖ} {n : ℕ}
    {a b : Fin n → ColorsOverPrism (allSignatures h) m}
    (s : ∀ i, SpatialAlgebra.Unary (a i) (b i)) :
    TermContext.mk n a ⟶ TermContext.mk n b :=
  (Index.unaryTuple (x :=
    ⟨m, TermContext.mk n a⟩) s).fiber

universe u
variable {I : Type u} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

private theorem movie {P : Topology.Prism} {ι : Type} [Finite ι] {a : ι → BoundaryColor h}
    {b : BoundaryColor h} (i) (p : UnaryEmbedding (a i) b)
    (z : ExpressionFamily P a b) (e : ∀ t, z.expressionAt t = p.sendExpression
        (Expression.var a i)) :
    z.operation = (UnaryEmbedding.representative a i p).expression.operation P :=
  congrArg ExpressionFamily.operation (ExpressionFamily.ext fun t => (e t).trans
      (UnaryEmbedding.expression_representative i p).symm)

theorem normalR (x : SpacedLabels h Y) :
    HEq ((project h).map ((spacedFunctorR h Y).hom.app x))
      ((IndexedBoundary.directReversal h Y).inv.app ((realizeSpaced h Y).obj x)) := by
  let z := x.fiber.obj
  let P := x.base.unop
  let p (i) := (z.color i).t
  let q (i) := (z.color i).s
  let a (i) : ColorsOverPrism (allSignatures h) x.base := (BoundaryPrism.labels P (p i) (q i)).color
  let b (i) : ColorsOverPrism (allSignatures h) x.base :=
    (BoundaryPrism.labels P (q i) (p i)).color.minus
  have key :=
    revRow (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat
          (ColorsOverPrism (allSignatures h))) x.base)
    ((realizeSpatial h).map x.base)
    (fun i => realizeLabel h Y x.base (z.color i))
    (reindexFamily (a := a) (b := b) (fun i => (BoundaryPrism.labels P (p i) (q i)).unflip))
    (fun i => cylinder_color (p i) (q i) P)
    (fun i => congrArg Color.minus (cylinder_color (q i) (p i) P))
  apply key
  intro i
  refine HEq.trans ?_ (unary_focus p q P i).symm
  exact heq_of_eq (movie h (a := fun j => intervalColor (p j) (q j)) i (cylinderFlip (p i) (q i))
    ((UnaryTerm.componentwise (fun j => realizeLabel h Y x.base (z.color j))).term i) (fun _ => rfl))

end CupDescent.RealizationFunctors

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  Collar SeamAction

namespace Cylinder.LabeledBoundary
open SeamGrammar
open CylinderReparam (Interval)

variable {h : PhaseMode}

private def intervalMap {V : Type} (c d : PathColor V) (r : Interval) :
    EdgeLayout (PathColor.anchorSystem _) c d where
  dest _ := ()
  profiles _ := r.strip
  keeps _ _ h := by contradiction
  fixesEnd _ _ h := by contradiction
  separated h := (h (Subsingleton.elim (α := Unit) ..)).elim

universe u
variable {I : Type u} {S : I → Manifold.Collars.OrientedManifold 2}
  {i : I} {x : TermContext (PathColor (SurfacePoints h (S i)))}
    {c : PathColor (SurfacePoints h (S i))}

local notation "A" => markingOnly (id (α := SurfacePoints h (S i)))

theorem raise_path (t : SubstitutionSystem.Term x c) :
    (raiseTrivialHeight h S).term ((path h S i).term t) = (A).intervalColorRename.term t := by
  change (read (stackFamilyPath t)).raise = _
  obtain ⟨z, e⟩ := (read (stackFamilyPath t)).exists_interval_lift
  have hz : z.used = t.support := by
    rw [← z.used_erase, e]
    exact (path h S i).support t
  have ho : z.order = InputOrder.order t := by
    rw [← z.order_map (down Interval)]
    change z.erase.order = _
    rw [e]; exact order_stackFamilyPath t
  have hr (k) (hk) : (z.part k hk).map = .refl (S i) := by
    have h : (z.inputRect k hk).map (down Interval).act ∈ z.erase.tiles :=
      List.mem_map_of_mem (z.inputRect_mem ..)
    rw [e, tiles_stackFamilyPath] at h
    obtain ⟨j, _, hv⟩ := List.mem_map.mp h
    exact congrArg (fun w => (w.f : Manifold.Collars.OrientedEmbedding (S i) (S i))) hv.symm
  have hSchedule :
      ∃ b : Schedule (PathColor.anchorSystem _) t, z.operationAt = (A).realization.placement b := by
    refine ⟨{
        keyFree := PathColor.isKeyFree _
        edgeLayout := fun k hk => intervalMap _ _ (z.part k (hz.symm ▸ hk)).interval
        routed := by intros; exact Subsingleton.elim (α := Unit) ..
        order := ?_
      }, ?_⟩
    · rintro ⟨⟩
      rw [PathColor.word_order, ← ho, List.pairwise_map]
      refine z.part_order.imp fun {j k} a => ?_
      rintro _ hj ⟨⟩ _ hk ⟨⟩ e e'
      cases e; cases e'
      exact a (hz.symm ▸ hj) (hz.symm ▸ hk)
    · refine Placement.ext hz fun k hk hk' => Embedding.ext ?_
      erw [(A).leg _ k hk']
      exact congrArg (fun f : Manifold.Collars.OrientedEmbedding (S i) (S i) => Prod.map f.f
          (z.part k hk).interval.bandMap) (hr k hk)
  obtain ⟨b, v⟩ := hSchedule
  rw [← e, z.raise_erase, v, (A).erase]

namespace Composition

variable {ι : Type} [Finite ι] {X : ι → Manifold.Collars.OrientedManifold 2}
  {Y : Manifold.Collars.OrientedManifold 2}

omit [Finite ι] in
private theorem operationAt_horiz (p q : ∀ i, SurfacePoints h (X i)) (k)
    (f : Manifold.Collars.OrientedEmbedding (X k) Y) :
    (horizontal Interval p q k f).operationAt =
      UnaryEmbedding.representative (fun j => intervalColor (p j) (q j)) k
        (cylinderRoute (.carryEye f _) (.carryEye f _)) := by
  refine Placement.ext
    (by rw [operationAt_used, used_horizontal, UnaryEmbedding.used_representative]) ?_
  intro j hj hj'
  rw [operationAt_used, used_horizontal] at hj
  obtain rfl : j = k := hj
  rw [UnaryEmbedding.representative_leg]
  have hw : ⟨j, f, 1⟩ ∈ (horizontal Interval p q j f).tiles := List.mem_cons_self
  erw [operationAt_band _ hw]
  refine Embedding.ext (funext fun v => Prod.ext rfl (Subtype.ext ?_))
  exact LittleDisks.LittleDisk.one_f _

theorem raise_horiz (p q : ∀ i, SurfacePoints h (X i)) (k)
    (f : Manifold.Collars.OrientedEmbedding (X k) Y) :
    (horizontal TrivialHeight p q k f).raise =
      (cylinderRoute (.carryEye f (p k)) (.carryEye f (q k))).sendPlacementClass
        (PlacementClass.var (fun j => intervalColor (p j) (q j)) k) := by
  change (horizontal Interval p q k f).erase.raise = _
  rw [raise_erase, operationAt_horiz, UnaryEmbedding.erase_representative]

end Composition
end Cylinder.LabeledBoundary

namespace CupDescent.RealizationFunctors
universe u
variable {I : Type u} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

def normalizedRealization : UnspacedLabels h Y ⥤ TermContext (BoundaryColor h) :=
  unspacedFunctor h Y ⋙ TermContext.normalization

theorem normalizedRealization_tight : PreservesSlots (normalizedRealization h Y) :=
  (unspacedFunctor_tight h Y).comp TermContext.normalization_preservesSlots

theorem normalizedRealization_eq (i : I) :
    pathEmbedding h Y i ⋙ normalizedRealization h Y = markingDiagram id := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]
  exact congrArg TermContext.normalization.map
    (TermContext.hom_ext fun k => LabeledBoundary.raise_path (f.hom.term k))

theorem placement_preservesLabels {i j : I} (f : Manifold.Collars.OrientedEmbedding (Y i) (Y j)) :
    PushesMarkings (h := h) f id id (pushLabel f) := fun _ => .carryEye f _

theorem normalizedRealization_transport {i j : I} (f : Manifold.Collars.OrientedEmbedding (Y i)
      (Y j)) (x) :
    (normalizedRealization h Y).map ((includeConstant h Y).map
        ((LabeledBoundary.push h Y f).app x)) =
      (markingTransformation (placement_preservesLabels h Y f)).app x := by
  rw [markingTransformation_app, UnaryTerm.packedMap_eq]
  exact congrArg TermContext.normalization.map
    (TermContext.hom_ext fun k => LabeledBoundary.Composition.raise_horiz
    (fun j => (x.obj.color j).src) (fun j => (x.obj.color j).dst) k f)

def formatIso {C : Type*} [SubstitutionSystem C] :
    𝟭 (TermContext C) ≅ TermContext.normalization :=
  NatIso.ofComponents (fun x => {
    hom := x.toNormalized
    inv := x.fromNormalized
    hom_inv_id := by simp [TermContext.toNormalized_eq,TermContext.fromNormalized_eq]
    inv_hom_id := by simp [TermContext.toNormalized_eq,TermContext.fromNormalized_eq]
  }) (by
    intros; simp only [CategoryTheory.Functor.id_map, TermContext.normalization_map]
    simp [TermContext.toNormalized_eq, TermContext.fromNormalized_eq])

open _root_.CategoryTheory.Functor in
def normalizationIso : unspacedFunctor h Y ≅ normalizedRealization h Y :=
  isoWhiskerLeft (unspacedFunctor h Y) formatIso

open _root_.CategoryTheory.Functor in
def normalizedRealizationR :
    reflectUnspaced h Y ⋙ normalizedRealization h Y ≅ normalizedRealization h Y ⋙
      (minus h).functor :=
  isoWhiskerLeft _ (normalizationIso h Y).symm ≪≫
    unspacedFunctorR h Y ≪≫
      isoWhiskerRight (normalizationIso h Y) (minus h).raw ≪≫
        isoWhiskerLeft (normalizedRealization h Y ⋙ (minus h).raw) formatIso

theorem normalizationIsoR (x) :
    (normalizationIso h Y).hom.app ((reflectUnspaced h Y).obj x) ≫
      (normalizedRealizationR h Y).hom.app x =
      (unspacedFunctorR h Y).hom.app x ≫ (minus h).raw.map ((normalizationIso h Y).hom.app x) ≫
        ((minus h).raw.obj ((normalizedRealization h Y).obj x)).toNormalized :=
  ((normalizationIso h Y).app _).hom_inv_id_assoc _

private theorem reflect_single (i : I) (c : PathColor (SurfacePoints h (Y i))) :
    let x : OrderedContext (PathColor (SurfacePoints h (Y i))) := ⟨TermContext.only c, trivial⟩
    (normalizedRealizationR h Y).hom.app ((pathEmbedding h Y i).obj x) = (reverseMap id).app x := by
  dsimp only
  let x := TermContext.only (intervalColor c.src c.dst)
  let y := TermContext.only (intervalColor c.dst c.src)
  let p := (cylinderFlip c.dst c.src).classArrow
  erw [reverseMap_one id (fun _ => c)]
  change y.fromNormalized ≫ UnaryTerm.reverseMap (fun _ : Fin 1 => p) ≫
    (minus h).raw.map x.toNormalized ≫
    ((minus h).raw.obj x.normalize).toNormalized = p.singletonMap
  have e : (minus h).raw.map x.toNormalized ≫ ((minus h).raw.obj x.normalize).toNormalized =
      ((minus h).raw.obj x).toNormalized := by
    rw [TermContext.toNormalized_eq, TermContext.toNormalized_eq, TermContext.toNormalized_eq,
        eqToHom_map, eqToHom_trans]
  erw [UnaryTerm.reverseMap_one, e, UnaryTerm.singletonMap, UnaryTerm.packedMap_eq,
      TermContext.normalization_map]
  rfl

theorem normalizedRealization_reflection (i : I) (x) :
    (normalizedRealizationR h Y).hom.app ((pathEmbedding h Y i).obj x) = (reverseMap id).app x := by
  let F := PathColor.reverse _ ⋙ markingDiagram (id (α := SurfacePoints h (Y i)))
  let G := markingDiagram (id (α := SurfacePoints h (Y i))) ⋙ (minus h).functor
  let a : F ⟶ G :=
    eqToHom (by
      unfold F
      rw [← normalizedRealization_eq h Y i, ← CategoryTheory.Functor.assoc, pathEmbeddingR]
      rfl) ≫
    CategoryTheory.Functor.whiskerLeft (pathEmbedding h Y i) (normalizedRealizationR h Y).hom ≫
      eqToHom (by unfold G; rw [← normalizedRealization_eq h Y i]; rfl)
  have w (z) : a.app z = (normalizedRealizationR h Y).hom.app ((pathEmbedding h Y i).obj z) := by
    simp only [a, NatTrans.comp_app, eqToHom_app]
    erw [eqToHom_refl, id_comp, eqToHom_refl, comp_id]
    rfl
  have t : PreservesSlots G := (markingDiagram_tight _).comp (minus h).preservesSlots
  have e : a = reverseMap id := by
    refine t.hom_ext_unary ?_
    rintro ⟨⟨n, v⟩, _⟩ u
    change Unique (Fin n) at u
    have e : n = 1 := by simpa only [Fintype.card_fin] using Fintype.card_unique (α := Fin n)
    subst n
    obtain ⟨c, rfl⟩ : ∃ c, v = (fun _ => c) :=
      ⟨v 0, funext fun j => congrArg v (Subsingleton.elim ..)⟩
    exact (w _).trans (reflect_single h Y i c)
  exact (w x).symm.trans (NatTrans.congr_app e x)

end CupDescent.RealizationFunctors

end

end OAI.Geometry.Skein
