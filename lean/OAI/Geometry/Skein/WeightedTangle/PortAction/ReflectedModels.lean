import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction
import OAI.Geometry.Skein.WeightedTangle.PortAction.SmallScales

/-!
Reflection of scaled operations carries admissible small-scale realizations to realizations of the
opposite operations.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.DG.SubstitutionSystem

section
variable {a b : BareContexts (.op P)}

lemma heq_id (e : a = b) (g : SpatialAlgebra.Unary a b)
    (w : ∀ p x, HEq ((Unary.embedding g p).f x) x) : HEq g (Unary.id a) := by
  subst b
  apply heq_of_eq
  have h (p) : ((g.op p).placements ()).f = id := funext fun x => eq_of_heq (w p x)
  have t {M : Manifold.Collars.CollaredPiece 2} {c : WeightedTangle.Boundary M}
      (x y : Undecorated c) (h : x.w = y.w) :
      x = y := by
    cases x; cases y; cases h; rfl
  have r (p x) : (g.op p).insertRaw x = x () :=
    t _ _ (by have z := (g.op p).pull_insertRaw x (); rw [h, pullFrame_id] at z; exact z)
  refine Unary.ext (fun p => Leg.ext (Manifold.Collars.OrientedEmbedding.ext_fun (h p)) ?_ rfl)
    r (fun p x => DecoratedTangle.unphased_ext ?_)
  · exact funext fun _ => ((g.op p).gaugeOn ()).unphased rfl (mem_univ _)
  · exact ((g.op p).underlying_insert x).trans (r _ _)

end

abbrev Neg (i : Topology.Prismᵒᵖ) := ((negative .bare).map i).raw

section Volley

variable {i : Topology.Prismᵒᵖ} {n : ℕ} {x y z : Fin n → BareContexts i}
  (f : ∀ a, SpatialAlgebra.Unary (x a) (y a))

def weightedAxis : (⟨_, x⟩ : TermContext (BareContexts i)) ⟶ ⟨_, y⟩ where
  term a := (f a).atInput x a
  apart := Index.unary_disjointUses (x := ⟨i, _, x⟩) f

lemma weightedAxis_neg :
    (Neg i).map (PortAction.weightedAxis f) =
      PortAction.weightedAxis (x := Color.minus ∘ x) (y := Color.minus ∘ y)
        (fun a => (f a).minus) :=
  TermContext.hom_ext fun a => minus_atInput a (f a)

lemma weightedAxis_seq (g : ∀ a, SpatialAlgebra.Unary (y a) (z a)) :
    PortAction.weightedAxis f ≫ PortAction.weightedAxis g = PortAction.weightedAxis
      (fun a => (f a).seq (g a)) :=
  TermContext.hom_ext fun a =>
    ((g a).sub_atInput a _ (PortAction.weightedAxis f).apart).trans (Unary.post_atInput a (f a)
        (g a))

lemma weightedAxis_id :
    PortAction.weightedAxis (fun a => Unary.id (x a)) = 𝟙 _ :=
  TermContext.hom_ext (fun a => Unary.atInput_id x a)

lemma weightedAxis_eq (e : x = y)
    (h : ∀ a, HEq (f a) (Unary.id (x a))) :
    PortAction.weightedAxis f = eqToHom (congrArg _ e) := by
  subst y
  rw [funext (fun a => eq_of_heq (h a))]
  exact weightedAxis_id

end Volley

variable {K : ChamberFamily.{0}} {i j : ScaledPrism}

abbrev part (K : ChamberFamily.{0}) (i : ScaledPrism) :=
  ExtendedSitePresheaf (ChamberFamily.inputPoints K) i.1

abbrev reflectedBareSite (i : ScaledPrism) (c : part K i) :=
  associatedBareSite i (ExtendedSite.minus c)

def comparisonToReflection (i : ScaledPrism) (c : part K i) :
    SpatialAlgebra.Unary (Color.minus (associatedBareSite i c)) (reflectedBareSite i c) :=
  ExtendedSite.cases (r := fun d => SpatialAlgebra.Unary (Color.minus (associatedBareSite i d))
      (reflectedBareSite i d))
    c ((vertexUnary ThroughStrand.discFlip).pull (Topology.Prism.const _ Topology.Prism.unit.point))
    (fun _ _ => Unary.id _)

def inverseReflection (i : ScaledPrism) (c : part K i) :
    SpatialAlgebra.Unary (reflectedBareSite i c) (Color.minus (associatedBareSite i c)) :=
  ExtendedSite.cases (r := fun d => SpatialAlgebra.Unary (reflectedBareSite i d)
      (Color.minus (associatedBareSite i d)))
    c ((vertexUnary ThroughStrand.unitBoundary.unflip).pull
        (Topology.Prism.const _ Topology.Prism.unit.point))
    (fun _ _ => Unary.id _)

lemma comparisonToReflection_pull (r : i ⟶ j) (c : part K i) :
    Unary.pull (comparisonToReflection i c) (parameterFunctor.map r).unop =
      comparisonToReflection j (ExtendedSite.pull c r.1.unop) := by
  induction c using ExtendedSite.cases with
  | actor => rfl
  | site => exact Unary.pull_id ..

lemma inverseReflection_seq (c : part K i) :
    (inverseReflection i c).seq (comparisonToReflection i c) = Unary.id _ := by
  refine eq_of_heq (heq_id rfl _ fun p x => ?_)
  rw [Unary.embedding_seq]
  induction c using ExtendedSite.cases with
  | actor => exact heq_of_eq (Cylinder.flipBand_involutive x)
  | site => rfl

lemma twice_comparisonToReflection (c : part K i) :
    HEq ((comparisonToReflection i c).minus.seq (comparisonToReflection i (ExtendedSite.minus c)))
      (Unary.id (Color.minus (Color.minus (associatedBareSite i c)))) := by
  refine heq_id ((Color.minus_minus _).trans
    (congrArg _ (ExtendedSite.minus_minus c).symm)) _ (fun p x => ?_)
  rw [Unary.embedding_seq]
  induction c using ExtendedSite.cases with
  | actor => exact heq_of_eq (Cylinder.flipBand_involutive x)
  | site => rfl

def reflectOp (i : ScaledPrism) (x : TermContext (part K i)) :
    (Neg _).obj (x.post (associatedBareSite i)) ⟶ x.post (reflectedBareSite i) :=
  PortAction.weightedAxis (x := fun a => Color.minus (associatedBareSite i (x.color a)))
    (fun a => comparisonToReflection i (x.color a))

instance reflectOp_epi (x : TermContext (part K i)) : Epi (reflectOp i x) := by
  let f : x.post (reflectedBareSite i) ⟶ (Neg _).obj (x.post (associatedBareSite i)) :=
    PortAction.weightedAxis (x := fun a => reflectedBareSite i (x.color a)) (fun a => inverseReflection i (x.color a))
  have h : f ≫ reflectOp i x = 𝟙 _ :=
    (weightedAxis_seq _ _).trans
      ((congrArg PortAction.weightedAxis (funext fun a => inverseReflection_seq (x.color a))).trans weightedAxis_id)
  exact ⟨fun g k e => by simpa only [← assoc, h, Category.id_comp] using f ≫= e⟩

lemma reflectOp_pull (r : i ⟶ j) (x : TermContext (part K i)) :
    (IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map r)).raw.map
      (reflectOp i x) =
      reflectOp j (x.post (fun c => ExtendedSite.pull c r.1.unop)) :=
  TermContext.hom_ext fun a => (Unary.pull_atInput
    (u := fun a => Color.minus (associatedBareSite i (x.color a))) a (comparisonToReflection i (x.color a)) (parameterFunctor.map r).unop).trans
    (congrArg (Unary.atInput _ a) (comparisonToReflection_pull r (x.color a)))

lemma twice_reflectOp (x : TermContext (part K i)) :
    ∃ e, (Neg _).map (reflectOp i x) ≫ reflectOp i (x.post ExtendedSite.minus) = eqToHom e := by
  let e : (fun a => Color.minus (Color.minus (associatedBareSite i (x.color a)))) =
      (fun a => reflectedBareSite i (ExtendedSite.minus (x.color a))) :=
    funext fun a => (Color.minus_minus _).trans (congrArg _ (ExtendedSite.minus_minus (x.color a)).symm)
  refine ⟨congrArg (TermContext.mk _) e, ?_⟩
  unfold reflectOp
  rw [weightedAxis_neg, weightedAxis_seq]
  exact PortAction.weightedAxis_eq _ e (fun a => twice_comparisonToReflection (x.color a))

lemma reflectOp_sites (i : ScaledPrism) (x : TermContext (IndexedSitePresheaf
        (ChamberFamily.inputPoints K) i.1)) :
    reflectOp i (x.post IndexedSite.extendedSite) = 𝟙 _ := weightedAxis_id

lemma reflectOp_active (x : TermContext (part K i)) :
    Active (reflectOp i x) :=
  (TermContext.active_iff _).mpr fun a =>
    ⟨a, Unary.mem_atInput (u := fun a => Color.minus (associatedBareSite i (x.color a))) a
        (comparisonToReflection i (x.color a))⟩

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.DG.SubstitutionSystem

variable {K : ChamberFamily.{0}} {i j : ScaledPrism}

/-- Negative mate squares on staged slots. -/
def IntertwinesReflection {x : TermContext (part K i)} {c}
    (g : BareOperation i x c) (g' : BareOperation i (x.post ExtendedSite.minus)
        (ExtendedSite.minus c)) : Prop :=
  Unary.post (comparisonToReflection i c) (Operation.minus g) = sub g' _ (reflectOp i x).apart

private lemma onto_weightedAxis {k : Topology.Prismᵒᵖ} {n : ℕ} {x : TermContext (BareContexts k)}
    {y z : Fin n → BareContexts k} (f : x ⟶ ⟨_, y⟩) (g : ∀ a, SpatialAlgebra.Unary (y a) (z a))
      (a) :
    (f ≫ PortAction.weightedAxis g).term a = Unary.post (g a) (f.term a) := by
  rw [TermContext.term_comp]
  exact Unary.sub_atInput a (g a) f.term f.apart

lemma intertwinesReflection_square {x y : TermContext (part K i)}
    (g : x.post (associatedBareSite i) ⟶ y.post (associatedBareSite i))
    (h : x.post (reflectedBareSite i) ⟶ y.post (reflectedBareSite i))
    (r : ∀ a, IntertwinesReflection (x := x) (c := y.color a) (g.term a) (h.term a)) :
    (Neg _).map g ≫ reflectOp i y = reflectOp i x ≫ h := by
  refine TermContext.hom_ext fun a => ?_
  rw [reflectOp, onto_weightedAxis, TermContext.term_comp]
  exact r a

namespace SmallScaleModel

variable (D : SmallScaleModel (ChamberFamily.inputPoints K))

structure ReflectionStable : Prop where
  admissible_reflect {i : ScaledPrism} (c : D.AdmissibleColor i) : D.admissible i (ExtendedSite.minus c.color)
  lift_reflection {i : ScaledPrism} {x : TermContext (D.AdmissibleColor i)} {c} (p : LiftedOperation x c) :
    ∃ g', D.ok i (((extendedSitePresheafMinus K).map i.1).term p.decoratedOp) g' ∧ IntertwinesReflection p.bareOperation g'

variable {D}

namespace ReflectionStable
variable (E : D.ReflectionStable)

def flip (E : D.ReflectionStable) (c : D.AdmissibleColor i) : D.AdmissibleColor i :=
  ⟨_, E.admissible_reflect c⟩

abbrev changes (x : TermContext (D.AdmissibleColor i)) :=
  reflectOp i (x.post AdmissibleColor.color)

variable {x y z : TermContext (D.AdmissibleColor i)} {c : D.AdmissibleColor i}

def term (p : LiftedOperation x c) : LiftedOperation (x.post E.flip) (E.flip c) :=
  ⟨_, _, (E.lift_reflection p).choose_spec.1⟩

lemma support (p : Term x c) :
    used (show Term (x.post E.flip) _ from E.term p) = used p :=
  ((extendedSitePresheafMinus K).map i.1).support (LiftedOperation.decoratedOp p)

abbrev realizeAt (D : SmallScaleModel (ChamberFamily.inputPoints K)) (i : ScaledPrism) :=
  (D.realize.map i).raw

def arr (f : x ⟶ y) : x.post E.flip ⟶ y.post E.flip where
  term a := E.term (f.term a)
  apart := (congrArg DisjointSupports (funext fun a => E.support (f.term a))).mpr f.apart

lemma square (f : x ⟶ y) :
    (Neg _).map ((realizeAt D i).map f) ≫ changes y =
      changes x ≫ (realizeAt D i).map (E.arr f) := by
  exact intertwinesReflection_square (x := x.post AdmissibleColor.color)
    (y := y.post AdmissibleColor.color)
    ((realizeAt D i).map f) ((realizeAt D i).map (E.arr f))
    (fun a => (E.lift_reflection (f.term a)).choose_spec.2)

abbrev reflectedRealization (D : SmallScaleModel (ChamberFamily.inputPoints K)) (i : ScaledPrism) :=
  realizeAt D i ⋙ Neg _

lemma square' (f : x ⟶ y) :
    (reflectedRealization D i).map f ≫ changes y =
      changes x ≫ (realizeAt D i).map (E.arr f) :=
  E.square f

section
variable {C B : Type*} [Category* C] [Category* B]
  (f g : C ⥤ B) (p : C → C)
  (q : ∀ {x y : C}, (x ⟶ y) → (p x ⟶ p y))
  (k : ∀ x, g.obj x ⟶ f.obj (p x))
  (epi : ∀ x, Epi (k x))
  (w : ∀ {x y : C} (a : x ⟶ y), g.map a ≫ k y = k x ≫ f.map (q a))
include epi w

private lemma recovers_id (x : C) :
    f.map (q (𝟙 x)) = f.map (𝟙 (p x)) := by
  have := epi x
  rw [← cancel_epi (k x), ← w, g.map_id, f.map_id, Category.id_comp, Category.comp_id]

private lemma recovers_comp {x y z : C} (a : x ⟶ y) (b : y ⟶ z) :
    f.map (q (a ≫ b)) = f.map (q a ≫ q b) := by
  have := epi x
  rw [← cancel_epi (k x), ← w, g.map_comp, f.map_comp, assoc, w, ← assoc, w, assoc]

end

abbrev forgetful (D : SmallScaleModel (ChamberFamily.inputPoints K)) (i : ScaledPrism) :=
  (D.forgetCondition.map i).raw

abbrev reversed (D : SmallScaleModel (ChamberFamily.inputPoints K)) (i : ScaledPrism) :=
  forgetful D i ⋙ ((extendedSitePresheafMinus K).map i.1).raw

lemma forgetful_turn (f : x ⟶ y) :
    (reversed D i).map f = (forgetful D i).map (E.arr f) := rfl

lemma detect {f g : x ⟶ y} (h : (forgetful D i).map f = (forgetful D i).map g)
    (k : (realizeAt D i).map f = (realizeAt D i).map g) : f = g :=
  TermContext.hom_ext fun a => LiftedOperation.ext
    (congrArg (fun m => m.term a) h)
    (congrArg (fun m => m.term a) k)

lemma arr_id (x : TermContext (D.AdmissibleColor i)) :
    E.arr (𝟙 x) = 𝟙 _ := by
  refine detect ?_ (recovers_id (realizeAt D i) (reflectedRealization D i)
    (fun z => z.post E.flip) E.arr changes (fun _ => reflectOp_epi _) E.square' x)
  rw [← E.forgetful_turn, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

lemma arr_comp (f : x ⟶ y) (g : y ⟶ z) :
    E.arr (f ≫ g) = E.arr f ≫ E.arr g := by
  refine detect ?_ (recovers_comp (realizeAt D i) (reflectedRealization D i)
    (fun z => z.post E.flip) E.arr changes (fun _ => reflectOp_epi _) E.square' f g)
  exact ((reversed D i).map_comp f g).trans
    ((forgetful D i).map_comp (E.arr f) (E.arr g)).symm

def reverse (i : ScaledPrism) : SubstitutionMap (E.flip (i := i)) where
  term := E.term
  support := E.support
  variable_eq x a :=
    congrArg (fun m => m.term a) (E.arr_id x)
  substitution {x y} _ t f h _ := by
    have e := E.arr_comp (x := y) (y := x) ⟨f, h⟩ (StrandInsertion.asArrow t)
    exact congrArg (fun m => m.term (0 : Fin 1)) e

abbrev shift (D : SmallScaleModel (ChamberFamily.inputPoints K)) (r : i ⟶ j) :=
  (IndexedSubstitution.rename (C := D.AdmissibleColor) r).raw

private lemma across_sq {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {a b c d : A}
    {x : a ⟶ b} {y : b ⟶ d} {p : a ⟶ c} {q : c ⟶ d}
    {y' : F.obj b ⟶ F.obj d} {p' : F.obj a ⟶ F.obj c}
    {q' : F.obj c ⟶ F.obj d}
    (w : x ≫ y = p ≫ q) (v : F.map x ≫ y' = p' ≫ q')
    (hy : F.map y = y') (hp : F.map p = p') (h : Epi p') :
    F.map q = q' := by
  rw [← cancel_epi p', ← v, ← hy, ← hp, ← F.map_comp, ← F.map_comp, w]

lemma arr_pull (r : i ⟶ j) (f : x ⟶ y) :
    (shift D r).map (E.arr f) = E.arr ((shift D r).map f) := by
  apply detect
  · exact TermContext.hom_ext fun a => DecoratedOp.pull_minus (LiftedOperation.decoratedOp
        (f.term a)) r.1.unop
  · exact across_sq (IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map r)).raw
      (E.square f)
      (E.square ((shift D r).map f))
      (reflectOp_pull r _) (reflectOp_pull r _) (reflectOp_epi _)

def reversal : IndexedSubstitution.Map D.AdmissibleColor D.AdmissibleColor (𝟭 _) where
  send _ := E.flip
  map := E.reverse
  nat r := CategoryTheory.Functor.hext (fun _ => rfl)
    (fun _ _ f => heq_of_eq (E.arr_pull r f))

lemma neg_square (p : Topology.Prismᵒᵖ) : Neg p ⋙ Neg p = 𝟭 _ := by
  refine SubstitutionMap.square_raw _ Color.minus_minus ?_
  intro x c t
  suffices ∀ r : InverseReflection.OrientationChoice, ∀ h : r = InverseReflection.givenOrientation,
      HEq (InverseReflection.operation r (u := x.color) (a := c) h t) t from this _ InverseReflection.twiceReversed_eq
  rintro _ rfl
  rfl

section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

lemma productParameter_square (F : A ⥤ B) (G : A ⥤ C)
    (detects : ∀ {x y : A} {a b : x ⟶ y}, F.map a = F.map b → G.map a = G.map b → a = b)
    (R : A ⥤ A) (e : ∀ x, R.obj (R.obj x) = x)
    (h : R ⋙ R ⋙ F = F) (k : R ⋙ R ⋙ G = G) :
    R ⋙ R = 𝟭 _ := by
  refine CategoryTheory.Functor.ext e (fun a b f => detects ?_ ?_)
  · rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    exact cast_map h f
  · rw [G.map_comp, G.map_comp, eqToHom_map, eqToHom_map]
    exact cast_map k f

lemma reflectedRealization_square (R : A ⥤ A) (F : A ⥤ C) (N : C ⥤ C)
    (u : F ⋙ N ⟶ R ⋙ F) (q : N ⋙ N = 𝟭 _)
    (v : ∀ x, ∃ e, N.map (u.app x) ≫ u.app (R.obj x) = eqToHom e) :
    R ⋙ R ⋙ F = F := by
  have h : F ⋙ N ⋙ N = R ⋙ R ⋙ F := by
    let w : F ⋙ N ⋙ N ⟶ R ⋙ R ⋙ F :=
      CategoryTheory.Functor.whiskerRight u N ≫ CategoryTheory.Functor.whiskerLeft R u
    have h (x : A) : w.app x = eqToHom (v x).choose := (v x).choose_spec
    refine CategoryTheory.Functor.ext (fun x => (v x).choose) (fun a b f => ?_)
    rw [← assoc, ← h, ← w.naturality, h,
      assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← h, q]
  rfl

end

lemma flip_sq (c : D.AdmissibleColor i) : E.flip (E.flip c) = c := by
  have h : ∀ b d : D.AdmissibleColor i, b.color = d.color → b = d := by rintro ⟨b,_⟩ ⟨_,_⟩ rfl; rfl
  exact h _ _ (ExtendedSite.minus_minus _)

lemma reversal_sq (i : ScaledPrism) :
    (E.reverse i).raw ⋙ (E.reverse i).raw = 𝟭 _ := by
  apply productParameter_square (forgetful D i) (realizeAt D i) detect
  · intro x
    exact congrArg (TermContext.mk x.len) (funext fun a => E.flip_sq (x.color a))
  · exact congrArg (forgetful D i ⋙ ·) (extendedSitePresheaf_raw_sq K i.1)
  · exact reflectedRealization_square _ _ (Neg _) ⟨changes, fun _ _ => E.square⟩ (neg_square _)
      (fun x => twice_reflectOp (x.post AdmissibleColor.color))

def «over» : CutInvolution (TotalContext D.AdmissibleColor) where
  swap := E.reversal.totalMap
  preservesCuts := E.reversal.strictOnSlots.preservesSlots.toPreservesCuts
  sq := E.reversal.change.square_totalMap E.reversal_sq

lemma over_forgetCondition :
    D.forgetCondition.totalMap ⋙ (extendedSitePresheafFlop K).swap =
      E.over.swap ⋙ D.forgetCondition.totalMap := by
  change _ ⋙ (extendedSitePresheafMinus K).totalMap = E.reversal.totalMap ⋙ _
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  rfl

lemma reflectOp_sites_square {x y : TermContext (IndexedSitePresheaf (ChamberFamily.inputPoints K)
        i.1)}
    (g : (x.post IndexedSite.extendedSite).post (associatedBareSite i) ⟶
        (y.post IndexedSite.extendedSite).post (associatedBareSite i))
    (h : (x.post IndexedSite.extendedSite).post (reflectedBareSite i) ⟶
        (y.post IndexedSite.extendedSite).post (reflectedBareSite i))
    (r : ∀ a, IntertwinesReflection (x := x.post IndexedSite.extendedSite)
        (c := (y.color a).extendedSite) (g.term a) (h.term a)) :
    (Neg _).map g = h := by
  have e :=
    intertwinesReflection_square (x := x.post IndexedSite.extendedSite)
      (y := y.post IndexedSite.extendedSite) g h r
  rw [reflectOp_sites, reflectOp_sites] at e
  exact ((Category.comp_id _).symm.trans e).trans (Category.id_comp _)

lemma reflectOp_sites_term (x : TermContext (IndexedSitePresheaf (ChamberFamily.inputPoints K) i.1))
    (c : IndexedSitePresheaf (ChamberFamily.inputPoints K) i.1)
    (g : BareOperation i (x.post IndexedSite.extendedSite) c.extendedSite)
    (h : BareOperation i ((x.post IndexedSite.extendedSite).post ExtendedSite.minus)
        (ExtendedSite.minus c.extendedSite))
    (r : IntertwinesReflection g h) :
    Operation.minus g = h :=
  congrArg (fun f => f.term (0 : Fin 1))
    (reflectOp_sites_square (i := i) (x := x) (y := StrandInsertion.single c)
      (StrandInsertion.asArrow g) (StrandInsertion.asArrow h) (fun _ => r))

abbrev reflectionAt (K : ChamberFamily.{0}) (i : ScaledPrism) :=
  (indexedSitePresheafMinus K).map i.1

def reflectSite (E : D.ReflectionStable) (c : D.AdmissibleSite i) : D.AdmissibleSite i :=
  ⟨IndexedSite.minus c.page, E.admissible_reflect c.underlying⟩

section
variable {x : TermContext (D.AdmissibleSite i)} {c : D.AdmissibleSite i}
  (t : SmallScaleModel.AdmissibleOp x c)

lemma reversed_decoratedOp :
    (inclusionAt _ i).term ((reflectionAt K i).term t.1) =
      (E.term (AdmissibleOp.liftedOperation t)).decoratedOp :=
  (includeSites_minus_term K i.1 (x.post AdmissibleSite.page) c.page t.1).symm

lemma reversed_bareOperation :
    (functorialAction _ i).term ((reflectionAt K i).term t.1) =
      (E.term (AdmissibleOp.liftedOperation t)).bareOperation :=
  (congrArg (fun z => Operation.pull z (parameterProjection i)) (PartialOp.operationFamily_minus t.1)).trans
    (reflectOp_sites_term (x.post AdmissibleSite.page) c.page _ _
      (E.lift_reflection (AdmissibleOp.liftedOperation t)).choose_spec.2)

def liftedOperationBack : SmallScaleModel.AdmissibleOp (x.post E.reflectSite) (E.reflectSite c) :=
  ⟨(reflectionAt K i).term t.1, show D.plain _ _ from
    (congrArg₂ (D.ok i) (E.reversed_decoratedOp t) (E.reversed_bareOperation t)).mpr (LiftedOperation.ok _)⟩

end

def siteReflection : IndexedSubstitution.Map D.AdmissibleSite D.AdmissibleSite (𝟭 _) where
  send _ := E.reflectSite
  map i := {
    term := E.liftedOperationBack
    support t := (reflectionAt K i).support t.1
    variable_eq x a := Subtype.ext ((reflectionAt K i).variable_eq (x.post AdmissibleSite.page) a)
    substitution t q h e :=
      Subtype.ext ((reflectionAt K i).substitution t.1 (fun a => (q a).1) h e)
  }
  nat _ := rfl

lemma reflectSite_sq (c : D.AdmissibleSite i) : E.reflectSite (E.reflectSite c) = c := by
  have h : ∀ b d : D.AdmissibleSite i, b.page = d.page → b = d := by rintro ⟨b,_⟩ ⟨_,_⟩ rfl; rfl
  exact h _ _ (IndexedSite.minus_minus _)

lemma page_square (i : ScaledPrism) :
    ((E.siteReflection).map i).raw ⋙ ((E.siteReflection).map i).raw = 𝟭 _ := by
  let F := (D.forgetSiteCondition.map i).raw
  suffices ((E.siteReflection).map i).raw ⋙ ((E.siteReflection).map i).raw ⋙ F = F by
    refine productParameter_square F F (fun h _ => ?_) _ (fun x => ?_) this this
    · exact TermContext.hom_ext fun a =>
        Subtype.ext (congrArg (fun f => f.term a) h)
    · exact congrArg (TermContext.mk x.len) (funext fun a => E.reflectSite_sq (x.color a))
  exact congrArg (F ⋙ ·) (indexedSitePresheaf_raw_sq K i.1)

def under : CutInvolution (TotalContext D.AdmissibleSite) where
  swap := E.siteReflection.totalMap
  preservesCuts := E.siteReflection.strictOnSlots.preservesSlots.toPreservesCuts
  sq := E.siteReflection.change.square_totalMap E.page_square

lemma under_forgetSiteCondition :
    D.forgetSiteCondition.totalMap ⋙ (indexedSitePresheafFlop K).swap =
      E.under.swap ⋙ D.forgetSiteCondition.totalMap := by
  change _ ⋙ (indexedSitePresheafMinus K).totalMap = E.siteReflection.totalMap ⋙ _
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  rfl

lemma welcomes :
    D.includeSites.totalMap ⋙ E.over.swap = E.under.swap ⋙ D.includeSites.totalMap := by
  change _ ⋙ E.reversal.totalMap = E.siteReflection.totalMap ⋙ _
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedSubstitution.Map.totalMap_eq_of_term (fun _ _ => rfl) (fun _ _ _ t =>
    heq_of_eq (LiftedOperation.ext (E.reversed_decoratedOp t).symm (E.reversed_bareOperation t).symm))

end ReflectionStable
end SmallScaleModel

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
