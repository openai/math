import OAI.CategoryTheory.DG.PrismReflection
import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.CouponArray.VertexLabels

/-!
Finite powers of the decoration data form the Čech diagram for forgetting decorations.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SpatialAlgebra
open _root_.CategoryTheory PhasedTangle EnhancedSewing Set Function OAI.CategoryTheory.DG Index

variable {h : PhaseMode} {U : Signatures h}
variable (T S : Decorations U)

/-- Changing decorations, on active arrows and objects. -/
abbrev DecorationMap.active {T S : Decorations U} (d : DecorationMap T S) :=
  d.tight.toPreservesCuts.activeCat

namespace Decorations

/-- Copy of a color with the same underlying signature. -/
abbrev sortOf {P : Topology.Prism} (c : Color (plain U) P) : Color T P :=
  DecorationMap.colorEquiv _ _ P c

abbrev liftIndex (x : Index (plain U)) : Index T :=
  DecorationMap.objectEquiv _ _ x

abbrev liftEnvelope (x : ActiveCat (Index (plain U))) : ActiveCat (Index T) :=
  ⟨T.liftIndex x.underlying⟩

/-- Lifts of an arrow. -/
abbrev Lifts {x y : Index (plain U)} (f : x ⟶ y) :=
  {g : T.liftIndex x ⟶ T.liftIndex y // (forgetDecoration T).change.map g = f}

variable {P : Topology.Prism} {ι : Type}
variable {b : ι → Color (plain U) P} {c : Color (plain U) P}

abbrev TagsOn (z : Operation b c) :=
  (i : ↥(z.used)) → {a : P → T.Tag //
    T.Ok (i := (b i.val).i) (j := c.i) (fun p => (z.op p).placements i) a}

def addTagsOn (z : Operation b c) (a : T.TagsOn z) :
    Operation (fun i => T.sortOf (b i)) (T.sortOf c) :=
  ⟨z.used, z.op, z.operationFamily.pp, fun i => (a i).1, fun i => (a i).2⟩

variable {x y : Index (plain U)}

/-- Decoration data for an arrow. -/
abbrev TagFamily (f : x ⟶ y) :=
  (j : y.Pos) → T.TagsOn (operations f j)

def readTagFamily (g : T.liftIndex x ⟶ T.liftIndex y) :
    T.TagFamily ((forgetDecoration T).change.map g) :=
  fun j i => ⟨(operations g j).operationFamily.tag i, (operations g j).operationFamily.admissible i⟩

def liftEquiv (f : x ⟶ y) : T.TagFamily f ≃ T.Lifts f where
  toFun a :=
    ⟨⟨f.base, ⟨fun j => T.addTagsOn (operations f j) (a j), disjointUses f⟩⟩, rfl⟩
  invFun g := g.prop ▸ T.readTagFamily g.val
  left_inv _ := rfl
  right_inv := by rintro ⟨g,rfl⟩; rfl

abbrev envLifts {x y : ActiveCat (Index (plain U))} (f : x ⟶ y) :=
  {g : T.liftEnvelope x ⟶ T.liftEnvelope y // (forgetDecoration T).active.map g = f}

def ofEnv {x y : ActiveCat (Index (plain U))} (f : x ⟶ y) :
    T.envLifts f ≃ T.Lifts f.underlying where
  toFun g := ⟨g.val.underlying, congrArg ActiveCat.Hom.underlying g.prop⟩
  invFun g :=
    have ha : Active ((forgetDecoration T).change.map g.val) := g.prop.symm ▸ f.active
    ⟨⟨g.val, (active_iff _).mpr ((active_iff _).mp ha)⟩, ActiveCat.Hom.ext g.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Ample : Prop :=
  ∀ {P : Topology.Prism} {ι : Type} {b : ι → Color (plain U) P} {c : Color (plain U) P}
    (z : OperationFamily b c) (i : ι),
    ∃ a, T.Ok (i := (b i).i) (j := c.i) (fun p => (z.op p).placements i) a

lemma Ample.lifts {T : Decorations U} (s : T.Ample) (f : x ⟶ y) :
    Nonempty (T.Lifts f) :=
  ⟨T.liftEquiv f (fun _ _ => ⟨_, (s _ _).choose_spec⟩)⟩

lemma Ample.envLifts {T : Decorations U} (s : T.Ample) {x y : ActiveCat (Index (plain U))}
    (f : x ⟶ y) :
    Nonempty (T.envLifts f) :=
  (s.lifts f.underlying).map (T.ofEnv f).symm

/-- Čech powers. -/
def power (ι : Type) : Decorations U where
  Tag := ι → T.Tag
  one _ := T.one
  composeTags e x y i := T.composeTags e (x i) (y i)
  composeTags_one _ _ := funext (fun _ => T.composeTags_one ..)
  one_composeTags _ _ := funext (fun _ => T.one_composeTags ..)
  composeTags_assoc _ _ _ _ _ := funext (fun _ => T.composeTags_assoc ..)
  Ok e x := ∀ i, T.Ok e (fun p => x p i)
  ok_one _ _ _ := T.ok_one ..
  ok_composeTags s r i := T.ok_composeTags (s i) (r i)
  ok_pull s l i := T.ok_pull (s i) l

def nth (i : ι) : DecorationMap (T.power ι) T where
  mapTag _ x := x i
  map_admissible s := s i
  one _ := rfl
  mapComposition _ _ _ := rfl

def replicate (ι : Type) : DecorationMap T (T.power ι) where
  mapTag _ x _ := x
  map_admissible s _ := s
  one _ := rfl
  mapComposition _ _ _ := rfl

def reindex {κ : Type} (l : κ → ι) : DecorationMap (T.power ι) (T.power κ) where
  mapTag _ x i := x (l i)
  map_admissible s i := s (l i)
  one _ := rfl
  mapComposition _ _ _ := rfl

def powerData (ι : Type) (f : x ⟶ y) :
    (T.power ι).TagFamily f ≃ (ι → T.TagFamily f) where
  toFun s i j k := ⟨fun p => (s j k).val p i, (s j k).prop i⟩
  invFun t j k := ⟨fun p i => (t i j k).val p, fun i => (t i j k).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

def drop (f : x ⟶ y) (g : (T.power ι).Lifts f) (i : ι) : T.Lifts f :=
  ⟨(T.nth i).change.map g.val, g.prop⟩

lemma drop_bijective (ι : Type) (f : x ⟶ y) :
    Bijective (T.drop (ι := ι) f) := by
  let e := ((T.power ι).liftEquiv f).symm.trans
    ((T.powerData ι f).trans (Equiv.piCongrRight (fun _ => T.liftEquiv f)))
  have he : T.drop (ι := ι) f = e := by
    funext g
    rcases ((T.power ι).liftEquiv f).surjective g with ⟨a, rfl⟩
    rfl
  rw [he]
  exact e.bijective

def powerLifts (ι : Type) (f : x ⟶ y) :
    (T.power ι).Lifts f ≃ (ι → T.Lifts f) :=
  Equiv.ofBijective _ (T.drop_bijective ι f)

def envPowerLifts {x y : ActiveCat (Index (plain U))} (ι : Type) (f : x ⟶ y) :
    (T.power ι).envLifts f ≃ (ι → T.envLifts f) :=
  (((T.power ι).ofEnv f).trans (T.powerLifts ι f.underlying)).trans
    (Equiv.piCongrRight (fun _ => (T.ofEnv f).symm))

end Decorations
end SpatialAlgebra

namespace FramedDisk
open _root_.CategoryTheory SpatialAlgebra PhasedTangle EnhancedSewing Set Function

open OAI.CategoryTheory.DG CouponArray

/-- The weight condition for a `DecorationMap`. -/
abbrev WeightFullyFaithful {h : PhaseMode} {U : Signatures.{0} h} {T S : Decorations U}
    (d : DecorationMap T S) :=
  (Grothendieck.splitPrismAction (IndexedSubstitution.indexedCat
        (ColorsOverPrism T))).activeCat.WeightFF d.active

variable {T : Decorations (diskCylinderSignatures .bare)}

/-- A framed comparison at level ι. -/
def Comparison (quiet : DecorationMap (Rectangles .plain) T) (ι : Type) : Prop :=
  ∃ (H : Decoration) (d : DecorationMap (Rectangles H) (T.power ι)),
    H.trivialDecoration.seq d = quiet.seq (T.replicate ι) ∧ WeightFullyFaithful d

structure FramingComparison where
  T : Decorations (diskCylinderSignatures .bare)
  extensionProperty : T.Ample
  canonicalFraming : DecorationMap (Rectangles .plain) T
  compares (ι : Type) (h : Nonempty ι) : Comparison canonicalFraming ι

end FramedDisk

end

end OAI.Geometry.Skein
