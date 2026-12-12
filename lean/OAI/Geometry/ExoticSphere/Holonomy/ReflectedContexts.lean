import OAI.Geometry.ExoticSphere.Holonomy.AtlasContexts
import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope

/-!
Surface reflections act on families of embeddings. The semidirect product with the group of order
two encodes signed placements.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Skein.Cylinder OAI.CategoryTheory.DG
open Set Function Opposite
open _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.Surface

structure Reflection (F : ProductChart) where
  reflection : FiberEmbedding F.surface F.surface
  flip : reflection.flip = true
  involutive : reflection.comp reflection = .refl _

def Reflection.backward (F : ProductChart) (f : F.surface.X → F.surface.X) (h : Involutive f)
    (o : Manifold.Orientation.PreservesOrientation F.surface.orientation F.surface.orientation.neg
        f) : Reflection F where
  reflection := {
    flip := true
    base := f
    place := ⟨Prod.map Inv.inv f, by
      have p := Manifold.Orientation.negative_reflect_circ.prod o
      rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right,
          Manifold.TangentOrientation.AtlasOrientation.neg_neg] at p
      exact p, inv_injective.prodMap h.injective⟩
    base_eq _ _ := rfl
    equivariant x z _ := mul_inv x z
  }
  flip := rfl
  involutive := FiberEmbedding.ext rfl (funext fun _ => Prod.ext (inv_inv _) (h _))

def reflectBand (w : Band) : Band := ⟨-w.val, by
  obtain ⟨a, b⟩ := w.property
  constructor <;> linarith⟩

lemma reflectBand_inv : Involutive reflectBand := fun _ => Subtype.ext (neg_neg _)

lemma reflectBand_reversesOrientation :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation.neg reflectBand :=
  Manifold.Orientation.positive_band_val.neg.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.negative_real
          (f := fun x => -x) contDiff_id.neg
      (by intro; simp)))

/-- Mirrors the y-coordinate, preserving stack direction. -/
def diskReflection : Reflection disk :=
  .backward _ (Prod.map reflectBand id)
    (fun _ => Prod.ext (reflectBand_inv _) rfl) (by
      have p := reflectBand_reversesOrientation.prod (.identity Manifold.Orientation.bandOrientation)
      rw [Manifold.Orientation.rightFirst_neg_left] at p
      exact p)

/-- Mirrors the w-coordinate, preserving annular direction. -/
def annulusReflection : Reflection torus :=
  .backward _ (Prod.map id reflectBand)
    (fun _ => Prod.ext rfl (reflectBand_inv _)) (by
      have p :=
        (Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.circleOrientation).prod reflectBand_reversesOrientation
      rw [Manifold.Orientation.rightFirst_neg_right] at p
      exact p)

def Reflections (A : Atlas) := ∀ l, Reflection (A.productChart l)

def diskReflections : Reflections diskAtlas := fun _ => diskReflection

def annularReflections : Reflections annulusAtlas := fun _ => annulusReflection

variable {A : Atlas} (n : Reflections A)

def Reflections.withDisk : Reflections A.withDisk
  | ⟨false,_⟩ => diskReflection
  | ⟨true,f⟩ => n (f rfl)

variable {P Q : Topology.Prism} {g : Bool}

namespace Reflection

abbrev embeddingFamily {F : ProductChart} (m : Reflection F) (P : Topology.Prism) :
    EmbeddingFamily P F F :=
  .constFamily P m.reflection

variable {F G H : ProductChart}

lemma squared (m : Reflection F) (P : Topology.Prism) :
    (m.embeddingFamily P).comp (m.embeddingFamily P) = EmbeddingFamily.refl P F :=
  EmbeddingFamily.ext fun _ => m.involutive

variable (a : Reflection F) (b : Reflection G) (c : Reflection H)

def twist (f : EmbeddingFamily P F G) : EmbeddingFamily P F G :=
  (a.embeddingFamily P).comp (f.comp (b.embeddingFamily P))

lemma twist_flip (f : EmbeddingFamily P F G) : (a.twist b f).flip = f.flip := by
  change (a.reflection.flip ^^ (f.flip ^^ b.reflection.flip)) = _
  rw [a.flip, b.flip]
  cases f.flip <;> rfl

lemma twist_refl : a.twist a (EmbeddingFamily.refl P F) = EmbeddingFamily.refl P F := by
  rw [twist, EmbeddingFamily.refl_compose, a.squared]

lemma slide (f : EmbeddingFamily P F G) :
    (a.embeddingFamily P).comp (a.twist b f) = f.comp (b.embeddingFamily P) := by
  rw [twist, ← EmbeddingFamily.compose_assoc, a.squared, EmbeddingFamily.refl_compose]

lemma twist_reflectionGroupoid (f : EmbeddingFamily P F G) : a.twist b (a.twist b f) = f := by
  rw [twist, ← EmbeddingFamily.compose_assoc, slide, EmbeddingFamily.compose_assoc, b.squared,
      EmbeddingFamily.compose_refl]

lemma twist_compose (f : EmbeddingFamily P F G) (k : EmbeddingFamily P G H) :
    a.twist c (f.comp k) = (a.twist b f).comp (b.twist c k) := by
  rw [twist, twist, EmbeddingFamily.compose_assoc, EmbeddingFamily.compose_assoc
      (a.embeddingFamily P),
    EmbeddingFamily.compose_assoc f, slide]

end Reflection

namespace DisjointFamily
variable {ι κ : Type} {F : ι → ProductChart} {G : κ → ProductChart} {H : ProductChart}
  (a : ∀ i, Reflection (F i)) (b : ∀ j, Reflection (G j)) (c : Reflection H)

def twist (s : DisjointFamily P g F H) : DisjointFamily P g F H where
  support := s.support
  atVar i hi := (a i).twist c (s.atVar i hi)
  disjointImages ne hi hj := ((s.disjointImages ne hi hj).postcomp _).before _ _
  ok i hi h := ((a i).twist_flip c _).trans (s.ok i hi h)

lemma twist_reflectionGroupoid (s : DisjointFamily P g F H) :
    (s.twist a c).twist a c = s :=
  ext (fun _ => Iff.rfl) fun i _ _ => (a i).twist_reflectionGroupoid c _

lemma twist_var (i : ι) : (var (g := g) (P := P) F i).twist a (a i) = var F i := by
  refine ext (fun _ => Iff.rfl) fun j _ hj => ?_
  cases (show j = i from hj)
  exact Reflection.twist_refl _

lemma twist_sub (s : DisjointFamily P g G H) (v : ∀ j, DisjointFamily P g F (G j)) (h) :
    (s.sub v h).twist a c =
      (s.twist b c).sub (fun j => (v j).twist a (b j)) h := by
  refine ext (fun _ => Iff.rfl) fun i m k => ?_
  obtain ⟨j, hj, hi⟩ := (show i ∈ (s.sub v h).support from m)
  change (a i).twist c ((s.sub v h).atVar _ _) = _
  rw [at_sub hj hi,
    at_sub (s := s.twist b c) (j := j)
      (v := fun j => (v j).twist a (b j)) hj hi]

  exact (a i).twist_compose (b j) c _ _

end DisjointFamily

open AtlasContexts
variable {x y : AtlasContexts A}

def reflect : IndexedSubstitution.Map (AtlasLabels A false) (AtlasLabels A false) (𝟭 _) where
  send _ l := l
  map _ := {
    term {x} {l} s := DisjointFamily.twist (fun i => n (x.color i)) (n l) s
    support _ := rfl
    variable_eq _ _ := DisjointFamily.twist_var ..
    substitution _ _ _ _ := DisjointFamily.twist_sub ..
  }
  nat _ := rfl

abbrev reflectionFunctor : AtlasContexts A ⥤ AtlasContexts A := (reflect n).totalMap

lemma reflection_involutive (f : x ⟶ y) :
    (reflectionFunctor n).map ((reflectionFunctor n).map f) = f :=
  AtlasContexts.ext rfl fun _ => DisjointFamily.twist_reflectionGroupoid
    (fun i => n (x.label i)) _ _

lemma reflectionFunctor_sq : reflectionFunctor n ⋙ reflectionFunctor n = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => ?_)
  simpa using reflection_involutive n f

lemma reflectionFunctorTrim : StrictOnSlots (reflectionFunctor n) := (reflect n).strictOnSlots

structure ReflectionGroupoid

instance : SmallCategory ReflectionGroupoid where
  Hom _ _ := Bool
  id _ := false
  comp := Bool.xor
  id_comp := Bool.false_xor
  comp_id := Bool.xor_false
  assoc := Bool.xor_assoc

def applyReflection : Bool → (x ⟶ y) → (x ⟶ y)
  | false => id
  | true => (reflectionFunctor n).map

def applyReflectionF (τ : Bool) : AtlasContexts A ⥤ AtlasContexts A where
  obj x := x
  map := applyReflection n τ
  map_id x := by cases τ; exact rfl; exact (reflectionFunctor n).map_id x
  map_comp f g := by cases τ; exact rfl; exact (reflectionFunctor n).map_comp f g

def reflectionSystem : IndexedCat (fun _ : ReflectionGroupoid => AtlasContexts A) where
  act τ := applyReflectionF n τ
  id_act _ := rfl
  comp_act τ σ := by
    change Bool at τ σ
    cases τ <;> cases σ
    · rfl
    · rfl
    · rfl
    · exact (reflectionFunctor_sq n).symm

instance : (reflectionSystem n).StrictTransport where
  strictOnSlots_act τ := by
    change Bool at τ
    cases τ
    · exact {
        slots _ := rfl
        slotMaps f i := (congrFun Option.map_id _).symm
        proj h := h
      }
    · exact reflectionFunctorTrim n

abbrev ReflectionContexts := Grothendieck (reflectionSystem n)

abbrev includeDirect : AtlasContexts A ⥤ ReflectionContexts n :=
  Grothendieck.fiberInclusion (reflectionSystem n) ⟨⟩

lemma includeDirectTrim : StrictOnSlots (includeDirect n) :=
  Grothendieck.strictOnSlots_fiberInclusion ..

variable {n}
namespace ReflectionContexts
variable {u v w : ReflectionContexts n}

abbrev flip (f : u ⟶ v) : Bool := f.base

lemma flip_proj {f : u ⟶ v} (h : Projects f) : flip f = false := by
  rcases h with ⟨_, _⟩; rfl

abbrev arrow (f : u ⟶ v) : u.fiber ⟶ v.fiber := f.fiber

lemma ext {f g : u ⟶ v} (h : flip f = flip g) (e : arrow f = arrow g) : f = g := by
  change Grothendieck.Hom u v at f g
  cases f; cases g; cases h; cases e; rfl

end ReflectionContexts

variable (n)

def turn : includeDirect n ⟶ reflectionFunctor n ⋙ includeDirect n where
  app x := Grothendieck.lift (reflectionSystem n) (show (⟨⟩ : ReflectionGroupoid) ⟶ ⟨⟩ from true) x
  naturality _ _ _ := Grothendieck.lift_nat ..

lemma active_turn (x) : Active ((turn n).app x) :=
  show Active (𝟙 x) from fun i => ⟨i, slotMap_id i⟩

section Gust
variable {ι κ : Type} {F : ι → ProductChart} {G : κ → ProductChart} {K : ProductChart}

abbrev DisjointFamily.relaxCondition (s : DisjointFamily P false F K) :
    DisjointFamily P true F K where
  support := s.support
  atVar := s.atVar
  disjointImages := s.disjointImages
  ok _ _ e := by cases e

def allowReflection (A : Atlas) :
    IndexedSubstitution.Map (AtlasLabels A false) (AtlasLabels A true) (𝟭 _) where
  send _ l := l
  map _ := {
    term s := DisjointFamily.relaxCondition s
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

abbrev allowReflectionFunctor (A : Atlas) : AtlasContexts A ⥤ AtlasContexts A true :=
  (allowReflection A).totalMap

lemma allowReflectionFunctorTrim : StrictOnSlots (allowReflectionFunctor A) :=
  (allowReflection _).strictOnSlots

abbrev withReflections (x : AtlasContexts A) := (allowReflectionFunctor A).obj x

def reflectionFamily (x : AtlasContexts A) :
    PlacementMorphism (withReflections x) (withReflections x) where
  path := 𝟙 _
  send i := i
  embeddingFamily i := (n (x.label i)).embeddingFamily _
  disjointImages ne e e' := (ne (e.trans e'.symm)).elim
  ok _ e := by cases e

abbrev reflectionArrow (x : AtlasContexts A) : withReflections x ⟶ withReflections x :=
  (reflectionFamily n x).move

lemma reflectionArrow_sq (x : AtlasContexts A) :
    reflectionArrow n x ≫ reflectionArrow n x = 𝟙 _ := by
  rw [reflectionArrow, PlacementMorphism.move_seq]
  symm
  refine PlacementMorphism.ext_move rfl (fun _ => rfl) (fun i => ?_)
  exact ((n (x.label i)).squared _).symm

lemma slide_reflectionArrow (f : x ⟶ y) :
    (allowReflectionFunctor A).map f ≫ reflectionArrow n y =
      reflectionArrow n x ≫ (allowReflectionFunctor A).map ((reflectionFunctor n).map f) := by
  let l := (allowReflectionFunctor A).map f
  let r : withReflections x ⟶ withReflections y :=
    (allowReflectionFunctor A).map ((reflectionFunctor n).map f)
  change l ≫ _ = _ ≫ r
  refine ext rfl fun j => DisjointFamily.ext (fun i => ⟨?_, ?_⟩) ?_
  · change hits (l ≫ reflectionArrow n y) i j → _
    rw [hits_comp]
    rintro ⟨_, (e : _ = j), h⟩
    cases e
    exact ⟨i, h, rfl⟩
  · change hits (reflectionArrow n x ≫ r) i j → _
    rw [hits_comp]
    rintro ⟨_, h, (e : i = _)⟩
    cases e
    exact ⟨j, rfl, h⟩
  · intro i ml mr
    obtain ⟨p, e, h⟩ := (hits_comp l (reflectionArrow n y) i j).mp ml
    have : p = j := e
    subst p
    change embeddingFamily _ (i := i) (j := j) ml = embeddingFamily _ (i := i) (j := j) mr
    rw [embeddingFamily_comp h e,
      embeddingFamily_comp (show hits (reflectionArrow n x) i i from rfl) (show hits r i j from h)]
    exact ((n (x.label i)).slide (n (y.label j)) (embeddingFamily f (i := i) (j := j) h)).symm

end Gust

def reflectedArrow {x y : AtlasContexts A} (f : x ⟶ y) :
    Bool → (withReflections x ⟶ withReflections y)
  | false => (allowReflectionFunctor A).map f
  | true => reflectionArrow n x ≫ (allowReflectionFunctor A).map f

lemma reflectedArrow_comp {z : AtlasContexts A} (f : x ⟶ y) (g : y ⟶ z) (τ σ : Bool) :
    reflectedArrow n (applyReflection n σ f ≫ g) (τ ^^ σ) = reflectedArrow n f τ ≫
      reflectedArrow n g σ := by
  cases τ <;> cases σ <;> simp only [Bool.false_xor, Bool.xor_false, Bool.xor_self,
    applyReflection, reflectedArrow, Functor.map_comp, id_eq]
  · rw [← assoc ((allowReflectionFunctor A).map f), slide_reflectionArrow, assoc]
  · rw [assoc]
  · rw [assoc _ ((allowReflectionFunctor A).map f), ← assoc ((allowReflectionFunctor A).map f),
        slide_reflectionArrow,
      assoc, ← assoc, reflectionArrow_sq, Category.id_comp]

def allowFlip : ReflectionContexts n ⥤ AtlasContexts A true where
  obj u := withReflections u.fiber
  map f := reflectedArrow n (ReflectionContexts.arrow f) (ReflectionContexts.flip f)
  map_id _ := rfl
  map_comp _ _ := reflectedArrow_comp ..

lemma reflectedArrow_wire (f : x ⟶ y) (τ : Bool) (i : x.Pos) :
    slotMap (reflectedArrow n f τ) i = slotMap f i := by
  have e : slotMap ((allowReflectionFunctor A).map f) i = slotMap f i :=
    (allowReflectionFunctorTrim.slotMaps f i).trans (congrFun Option.map_id _)
  cases τ
  · exact e
  · rw [reflectedArrow, slotMap_comp, (wire_eq_some_iff_hits (reflectionArrow n x) i i).mpr rfl]
    exact e

lemma allowFlipTrim : StrictOnSlots (allowFlip n) where
  slots _ := rfl
  slotMaps f i := (reflectedArrow_wire n (ReflectionContexts.arrow f) (ReflectionContexts.flip f) i).trans (congrFun Option.map_id _).symm
  proj h := by
    rcases h with ⟨_, h⟩
    exact allowReflectionFunctorTrim.proj h

lemma allowFlip_turn (x : AtlasContexts A) :
    (allowFlip n).map ((turn n).app x) = reflectionArrow n x :=
  comp_id _

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Skein.Cylinder OAI.CategoryTheory.DG
open Set Function Opposite
open _root_.CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing Skein.SpatialAlgebra Skein.PhasedTangle

variable {h : PhaseMode} {P Q : Topology.Prism} {ι κ : Type}

def plainColor (h : PhaseMode) (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :
    Color (allSignatures h) P :=
  ⟨M, fun _ => site (nil h M), fun _ => trivial, .const _⟩

abbrev vacuumLabel (h : PhaseMode) (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :
    ObjectFamily (plainColor h P M) :=
  ⟨fun _ => decoratedTangle emptyTangle, .const _⟩

lemma vacuumOperation_ext [Finite ι] {M : ι → Manifold.Collars.CollaredPiece 2}
    {N : Manifold.Collars.CollaredPiece 2}
    {a b : Operation (plainColor h P ∘ M) (plainColor h P N)}
    (u : a.used = b.used)
    (m : a.evaluate (fun i => vacuumLabel h P (M i)) = b.evaluate (fun i => vacuumLabel h P (M i)))
    (e : ∀ p i (ha : i ∈ a.used) (hb : i ∈ b.used), a.placement p ha = b.placement p hb) : a =
      b := by
  cases a; cases b; cases u
  congr 1
  refine OperationFamily.ext (fun p => Insertion.insertionSample_ext
      (funext fun i => e _ _ i.prop i.prop)
    (fun _ => decoratedTangle emptyTangle) (congrArg (fun n => n.get p) m)) (funext fun _ => funext fun _ => (Subsingleton.elim (α := Unit) ..))

lemma apply_substitute [Finite ι] [Finite κ] {M : ι → Color (allSignatures h) P}
    {N : κ → Color (allSignatures h) P} {L : Color (allSignatures h) P}
    (a : Operation N L) (b : ∀ j, Operation M (N j)) (c : DisjointUses b) (n) :
    (a.sub b c).evaluate n = a.evaluate (fun j => (b j).evaluate n) := rfl

section
variable [Finite ι] {M : ι → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}

def vacuumOperation (h : PhaseMode) (v : DisjointPlacements (fun i => (M i).inside) N.inside) :
    InsertionSample (fun i => site (nil h (M i))) (site (nil h N)) :=
  ⟨v.e, v.disjointImages, fun _ => decoratedTangle emptyTangle, decoratedTangle emptyTangle,
      fun _ => rfl⟩

open Filter

def vacuumFamily (h : PhaseMode) {v : P → DisjointPlacements (fun i => (M i).inside) N.inside}
    (c : DisjointPlacementsPiecewiseSmooth v) :
    OperationFamily (plainColor h P ∘ M) (plainColor h P N) :=
  plainOperationFamily (fun p => (vacuumOperation h (v p)).insertion) <|
    op_plotFilter.mpr <| (disjointPlacements_plotFilter.mp c).mono fun q cq =>
      InsertionSmooth.familyOn cq (fun _ _ => decoratedTangle emptyTangle) (fun _ => .const _) (by
        change DecoratedTangleFamilyOn q.P q.s (fun x =>
          (vacuumOperation h (v (q.r x))).insertion.insert (vacuumOperation h (v (q.r x))).inputs)
        simp_rw [InsertionSample.insert_inputs]
        exact .const _)

end

def ProductChart.color (F : ProductChart) (h : PhaseMode) (P : Topology.Prism) :=
  plainColor h P F.cylinder

lemma EmbeddingFamily.pp_into {F G : ProductChart} (f : EmbeddingFamily P F G) :
    PlacementPiecewiseSmooth (fun p => into F G (f.embedding p)) :=
  (PlacementPiecewiseSmooth.const F.rev).thenP (f.smooth.thenP (.const G.chart))

namespace DisjointFamily
variable {F : ι → ProductChart} {G : κ → ProductChart} {H : ProductChart} {g : Bool}

def mux (s : DisjointFamily P g F H) (p : P) :
    DisjointPlacements (fun i : s.support => (F i).cylinder.inside) H.cylinder.inside where
  e i := into _ _ ((s.atVar i i.prop).embedding p)
  disjointImages := fun _ _ ne => apart_into _ _ _ (s.disjointImages (Subtype.val_injective.ne ne) _ _ p)

variable [Finite ι]

def inducedOperation (s : DisjointFamily P g F H) (h : PhaseMode) :
    Operation (fun i => (F i).color h P) (H.color h P) where
  used := s.support
  operationFamily := vacuumFamily h (v := s.mux) (fun i => (s.atVar i i.prop).pp_into)

lemma inducedOperation_vacuumLabel (s : DisjointFamily P g F H) :
    (s.inducedOperation h).evaluate (fun _ => vacuumLabel ..) = vacuumLabel h P H.cylinder :=
  ObjectFamily.ext fun p => (vacuumOperation h (s.mux p)).insert_inputs

lemma inducedOperation_var (F : ι → ProductChart) (i : ι) :
    (var (P := P) (g := g) F i).inducedOperation h = Operation.var _ i := by
  refine vacuumOperation_ext rfl (inducedOperation_vacuumLabel _) fun p j _ e => ?_
  cases (show j = i from e)
  exact into_refl _

lemma inducedOperation_sub [Finite κ] (s : DisjointFamily P g G H) (v : ∀ j, DisjointFamily P g F (G j)) (a) :
    (s.sub v a).inducedOperation h = (s.inducedOperation h).sub (fun j => (v j).inducedOperation h) a := by
  refine vacuumOperation_ext (Operation.used_sub (s.inducedOperation h) (fun j => (v j).inducedOperation h) a).symm ?_ ?_
  · rw [apply_substitute, inducedOperation_vacuumLabel]
    simp_rw [inducedOperation_vacuumLabel]
  · intro p i hi _
    obtain ⟨j, hj, hm⟩ := (show i ∈ (s.sub v a).support from hi)
    refine Eq.trans ?_ (congrArg Leg.embedding ((s.inducedOperation h).leg_sub
      (fun j => (v j).inducedOperation h) a p (i := j) hj (j := i) hm)).symm
    change into _ _ (((s.sub v a).atVar i hi).embedding p) = _
    rw [at_sub hj hm]
    exact into_compose ..

lemma forget_inducedOperation (s : DisjointFamily P g F H) :
    (ForgetfulDomain.all (ambient h)).operation (s.inducedOperation h) = s.inducedOperation .bare := by
  refine vacuumOperation_ext rfl (ObjectFamily.ext ?_) (fun _ _ _ _ => rfl)
  intro p
  rw [inducedOperation_vacuumLabel]
  exact (((s.inducedOperation h).op p).forget_decoratedTangle (fun _ => decoratedTangle emptyTangle)).trans
    (congrArg (fun n : ObjectFamily (H.color h P) => (n.get p).forget) (inducedOperation_vacuumLabel s))

end DisjointFamily

variable {A : Atlas} {g : Bool}

def frame (A : Atlas) (h : PhaseMode) (gust : Bool := false) :
    IndexedSubstitution.Map (AtlasLabels A gust) (ColorsOverPrism (allSignatures h)) (𝟭 _) where
  send p l := (A.productChart l).color h p.unop
  map _ := {
    term s := DisjointFamily.inducedOperation s h
    support _ := rfl
    variable_eq _ _ := DisjointFamily.inducedOperation_var ..
    substitution _ _ _ _ := DisjointFamily.inducedOperation_sub ..
  }
  nat _ := rfl

namespace AtlasContexts

abbrev surfaceDiagram (A : Atlas) (h : PhaseMode) (gust : Bool := false) :
    AtlasContexts A gust ⥤ Index (allSignatures h) := (frame A h gust).totalMap

lemma cylinder_strictOnSlots : StrictOnSlots (surfaceDiagram A h g) := (frame A h g).strictOnSlots

variable {x y : AtlasContexts A g}

abbrev SectionLabels (x : AtlasContexts A g) (h : PhaseMode) :=
  ObjectTuple ((surfaceDiagram A h g).obj x)

abbrev pushLabels (f : x ⟶ y) (n : SectionLabels x h) : SectionLabels y h :=
  actOnObjects ((surfaceDiagram A h g).map f) n

def emptySection (x : AtlasContexts A g) (h : PhaseMode) : SectionLabels x h :=
  fun _ => vacuumLabel ..

lemma pushLabels_emptySection (f : x ⟶ y) : pushLabels f (emptySection x h) = emptySection y h :=
  funext fun j => DisjointFamily.inducedOperation_vacuumLabel (disjointFamily f j)

/-- Characterization without requiring equality of `Operation` representations. -/
lemma eq_map_of_restrictions (f : x ⟶ y)
    (e : (surfaceDiagram A h g).obj x ⟶ (surfaceDiagram A h g).obj y)
    (p : e.base.unop = path f)
    (u : ∀ j i, i ∈ (Index.operations e j).used ↔ hits f i j)
    (b : ∀ j z i (hi : i ∈ (Index.operations e j).used),
      (Index.operations e j).placement z hi =
      into _ _ ((embeddingFamily f ((u j i).mp hi)).embedding z))
    (m : actOnObjects e (emptySection x h) = emptySection y h) :
    e = (surfaceDiagram A h g).map f := by
  rcases e with ⟨r, v⟩
  have hr : r = f.base := Quiver.Hom.unop_inj p
  subst r
  refine Index.ext rfl ?_
  intro j
  refine vacuumOperation_ext (Set.ext (u j)) ?_ (fun z i hi _ => b j z i hi)
  exact (congrFun m j).trans (DisjointFamily.inducedOperation_vacuumLabel (disjointFamily f j)).symm

end AtlasContexts

end Holonomy

end

end OAI.Geometry.ExoticSphere
