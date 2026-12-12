import OAI.Geometry.LittleDisks.Strips
import OAI.Geometry.Skein.Collar.BandPlacement
import OAI.Geometry.Skein.Collar.PairedMarks
import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.SeamGrammar.Stacking

/-!
Concrete closed and binary expressions realize the cylinder unit and stacking.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

namespace Placement
variable {a b c : BoundaryColor h}

def toBinaryExpression (t : Placement ctx⟦a, b⟧.color c) (u : t.used = univ) :
    BinaryExpression a b c :=
  ⟨t.expression, t.used_expression.trans u⟩

private def preimage : Bool → Fin 2
  | false => 0
  | true => 1

private theorem bijPreimage : Bijective preimage := by
  constructor
  · rintro (_|_) (_|_) e <;> first | rfl | simp [preimage] at e
  · intro i; fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

variable (d : Bool → BoundaryColor h) (t : Placement ctx⟦d false, d true⟧.color c)
variable (u : t.used = univ)

include u
private def includePairPair (i : Bool) : t.used := ⟨preimage i, u ▸ mem_univ _⟩

private theorem includePairPair_bij : Bijective (includePairPair d t u) :=
  ⟨fun _ _ h => bijPreimage.1 (congrArg Subtype.val h),
   fun i => (bijPreimage.2 i.val).imp (fun _ h => Subtype.ext h)⟩

def pair : ActivePlacement d c :=
  ActivePlacement.cast (t.active.pre _ (includePairPair_bij d t u)) (by rintro (_|_) <;> rfl)

theorem pair_l :
    (pair d t u).embeddings false = t.leg (i := (0 : Fin 2)) (u ▸ mem_univ _) := by
  rw [pair, ActivePlacement.cast_g]
  rfl

theorem pair_r :
    (pair d t u).embeddings true = t.leg (i := (1 : Fin 2)) (u ▸ mem_univ _) := by
  rw [pair, ActivePlacement.cast_g]
  rfl

theorem pair_actOnField (z : ∀ i, (d i).Fields) :
    (pair d t u).actOnField z =
    t.expression.actOnField (BinaryExpression.includePair (z false) (z true)) := by
  rw [Expression.expression_actOnField, pair]
  refine Eq.trans ?_ (t.active.pre_actOnField _ (includePairPair_bij d t u) _)
  apply ActivePlacement.cast_actOnField
  rintro (_|_) <;> rfl

theorem twoAt_pair :
    Cylinder.twoAt (fun i => (d i).site) (t.toBinaryExpression u).two =
      (pair d t u).op := by
  apply Insertion.ext
  · rintro (_|_)
    · rw [CompatibleEmbeddings.op_e, pair_l]
      exact congrArg Manifold.Collars.OrientedEmbedding.f ((t.toBinaryExpression u).two_l _
          (t.has _))
    · rw [CompatibleEmbeddings.op_e, pair_r]
      exact congrArg Manifold.Collars.OrientedEmbedding.f ((t.toBinaryExpression u).two_r _
          (t.has _))
  · rfl
  · funext x
    apply FramedFamily.tangle_ext
    rw [CompatibleEmbeddings.op_raw_w, pair_actOnField]
    exact (t.toBinaryExpression u).two_raw (x false) (x true) _ rfl rfl
  · funext x
    apply DecoratedTangle.ext
    rw [CompatibleEmbeddings.op_act_field, pair_actOnField]
    exact (t.toBinaryExpression u).two_act (basedTangle _ (x false)) (basedTangle _ (x true)) _ rfl
      rfl

end Placement

open TangleCategory Cylinder

private theorem op_eq_retag_of_realizes {p q : Bool → SurfacePoints h Y} {x y : SurfacePoints h Y}
    (r : CompatibleEmbeddings (fun i => intervalLabels (p i) (q i)) (intervalLabels x y))
    {t : Bool → Rect Y Y} (ht : ∀ i, r.embeddings i = (t i).stroke)
    {e : Bool → Cylinder.Boundary h Y} (he : e = fun i => label (p i) (q i))
    {o : Insertion (fun i => (e i).signature) (label x y).signature} (ho : Realizes t 0 o)
    (ei : ∀ i, (e i).signature = (intervalColor (p i) (q i)).background) :
    r.op = (o.retag ei (label_signature x y)) := by
  have h : HEq r.op o := by
    subst e
    exact r.heq_plays ht ho
  suffices ∀ (a : Bool → Background _ Y.cylinder) (b : Background _ Y.cylinder)
      (s : ∀ i, (e i).signature = a i) (t : (label x y).signature = b), HEq o (o.retag s t) from
    eq_of_heq (h.trans (this _ _ _ _))
  intro _ _ s t; cases funext s; cases t; rfl

variable (p q r : SurfacePoints h Y)

/-- Through-unit `ClosedExpression`. -/
abbrev unitClosedExpression : ClosedExpression (intervalColor p p) := (unitPlacement p).expression

open CylinderReparam

theorem unitClosedExpression_wire : (unitClosedExpression p).wire = labelOperations.straight p := by
  apply (basedTangleEquiv _).injective
  apply DecoratedTangle.ext
  change (Expression.configuration (ι := Fin 0) (unitClosedExpression p)).field =
    (constantDecoration (boundaryOfBeads p)).field
  rw [unitClosedExpression, unitPlacement, Placement.vac_expression_field]
  funext z
  refine (intervalColor_step (fun b => cond b p p) z).trans ?_
  rw [show cond (side z.2) p p = p by cases side z.2 <;> rfl]
  rw [through_field, ← gaugePull_one]
  rfl

abbrev stackUnaryExpression (P : SeamGrammar.VerticalStack.Pair) :
    BinaryExpression (intervalColor p q) (intervalColor q r) (intervalColor p r) :=
  (stackPlacement p q r P).toBinaryExpression (stackPlacement_used p q r P)

abbrev forkStrips (g : OrderedPair) : SeamGrammar.VerticalStack.Pair :=
  ⟨g.l.strip, g.r.strip, g.le⟩

variable (g : OrderedPair)

theorem stackUnaryExpression_twoAt :
    twoAt (composableLabels p q r) (stackUnaryExpression p q r (forkStrips g)).two =
      composeLabels p q r g := by
  let d i := intervalColor (Cylinder.both p q i) (Cylinder.both q r i)
  refine (Placement.twoAt_pair d (stackPlacement p q r (forkStrips g))
    (stackPlacement_used ..)).trans ?_
  apply op_eq_retag_of_realizes _ _ (by funext i; cases i <;> rfl)
    (OrderedStack.join _ g).realizes
  rintro (_|_)
  · rw [Placement.pair_l]
    exact Embedding.ext (stackPlacement_l ..)
  · rw [Placement.pair_r]
    exact Embedding.ext (stackPlacement_r ..)

theorem stackUnaryExpression_two :
    (stackUnaryExpression p q r (forkStrips g)).two =
    asTwoAt (composableLabels p q r) _ (composeLabels p q r g) rfl := by
  have aux (f : Insertion (fun i => site (composableLabels p q r i)) (site (ends.atQ p r)))
      (h : f.gauges = 1) (e : twoAt (composableLabels p q r)
        (stackUnaryExpression p q r (forkStrips g)).two = f) :
      (stackUnaryExpression p q r (forkStrips g)).two =
        asTwoAt (composableLabels p q r) _ f h := by cases e; rfl
  exact aux _ rfl (stackUnaryExpression_twoAt ..)

theorem stackUnaryExpression_half :
    (stackUnaryExpression p q r (forkStrips .half)).two = labelOperations.stack p q r :=
  stackUnaryExpression_two ..

end

end OAI.Geometry.Skein.Collar
