module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Triple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.SpanBridge

/-!
# Exteriority through spans

Four splits: single lists into pair grids (`GridX`, twice), pair spans
into the triple span (`UpX` on the coevaluation side, `DownX` on
the evaluation side). Propagate exteriority of primitive cells to that
of spans. Comparing the two composites on the middle word will be done
separately.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake
open scoped Cut ZeroObject

noncomputable section

namespace BSD.P4.Maneuver

variable {ι T A B C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  {S : Scene ι T} {I J : Finset ι} {R : List (Edge ι)}
  [LinearOrder ι]

namespace Split

/-- A grid is exterior product of single systems. -/
structure GridX (p : Split T A B C D) (X : PosSys S A I) (Y : NegSys S B J)
    (G : PGrid S C I J) where
  pos : p.ActiveOn S I
  neg : p.flip.ActiveOn S J
  calmPos : p.U.CalmPos X
  calmNeg : p.V.CalmNeg Y
  v {i a} (hi : i ∈ I) (ha : a ∈ J) : p.Exb (X.v hi) (Y.v ha) ((G.row ha).v hi)
  edgePos {i j a} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) (ha : a ∈ J) :
    (v hi ha).Keeps (v hj ha) (X.t hi hj lt) ((G.row ha).t hi hj lt)
  edgeNeg {a b i} (ha : a ∈ J) (hb : b ∈ J) (lt : a < b) (hi : i ∈ I) :
    (v hi hb).flip.Keeps (v hi ha).flip (Y.t ha hb lt) ((G.t ha hb lt).v hi)

variable {p : Split T A B C D} {L : Finset ι} {a b i j c : ι}

namespace GridX

variable {X : PosSys S A I} {Y : NegSys S B J} {G : PGrid S C I J} (w : p.GridX X Y G)

abbrev row (ha : a ∈ J) : p.Plus X (Y.v ha) (G.row ha) where
  active := w.pos
  calm := w.calmNeg ha
  v hi := w.v hi ha
  edge hi hj lt := w.edgePos hi hj lt ha

abbrev col (hi : i ∈ I) : p.flip.Minus Y (X.v hi) (G.swap.row hi) where
  active := w.neg
  calm := w.calmPos hi
  v ha := (w.v hi ha).flip
  edge ha hb lt := w.edgeNeg ha hb lt hi

/-- Positive outer. -/
abbrev plus : p.Plus X Y.tuple G.swap.base where
  active := w.pos
  calm := w.calmNeg.tuple
  v hi := (w.col hi).tuple.flip
  edge hi hj lt := (w.col hi).peel (w.col hj) (.one G.disj.symm hi _) w.calmNeg
    (X.t hi hj lt) (G.swap.t hi hj lt) (fun _ ha => w.edgePos hi hj lt ha)

/-- Negative outer. -/
abbrev minus : p.flip.Minus Y X.tuple G.base where
  active := w.neg
  calm := w.calmPos.tuple
  v ha := (w.row ha).tuple.flip
  edge ha hb lt := (w.row hb).peel (w.row ha) (.one G.disj ha _) w.calmPos
    (Y.t ha hb lt) (G.t ha hb lt) (fun _ hi => w.edgeNeg ha hb lt hi)


lemma column (hi : i ∈ I) :
    w.minus.tuple.flip.Leg (w.plus.v hi) (X.leg hi).hom ((G.column hi).map .nil).hom :=
  w.minus.peel_leg (w.col hi) _ (G.column hi) (fun _ ha => (w.row ha).leg hi)

lemma exchange :
    w.minus.tuple.flip.Leg w.plus.tuple (𝟙 _) G.exchange.hom := by
  apply Expo.square_iff.mpr
  apply G.swap.base.pull_ext (p.rigidQ w.pos)
  intro i hi
  erw [← Functor.map_comp, G.exchange_leg_hom, ← (w.plus.leg hi).arc, Expo.arc_arc,
    Category.id_comp, Category.id_comp, (w.column hi).arc]

abbrev subPos (s : L ⊆ I) : p.GridX (X.sub s) Y (G.sub s) where
  pos := w.pos.sub s
  neg := w.neg
  calmPos := w.calmPos.sub s
  calmNeg := w.calmNeg
  v hi ha := w.v (s hi) ha
  edgePos hi hj := w.edgePos (s hi) (s hj)
  edgeNeg ha hb lt hi := w.edgeNeg ha hb lt (s hi)

abbrev subNeg (s : L ⊆ J) : p.GridX X (Y.sub s) (G.swap.sub s).swap where
  pos := w.pos
  neg := w.neg.sub s
  calmPos := w.calmPos
  calmNeg := w.calmNeg.sub s
  v hi ha := w.v hi (s ha)
  edgePos hi hj lt ha := w.edgePos hi hj lt (s ha)
  edgeNeg ha hb := w.edgeNeg (s ha) (s hb)

end GridX

/-- Exterior product of a coevaluation with a third list. -/
structure UpX (p : Split T A B C D) {G : NGrid S A J I} {V : Bundle S A}
    (o : Coeval G (PosSys.const V G.guardOut)) (Y : PosSys S B L) (z : Triple S C L J I) where
  pos : p.ActiveOn S I
  neg : p.ActiveOn S J
  arms : p.ActiveTo S J I
  calm : p.V.CalmPos Y
  -- calm for small pair primitive cells via Plus
  cell {i a : ι} (hi : i ∈ I) (ha : a ∈ J) :
    p.flip.Plus Y ((G.row hi).v ha) ((z.row hi).row ha)
  vac : p.flip.Plus Y V z.left
  edgePos {i j a c : ι} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) (ha : a ∈ J) (hc : c ∈ L) :
    ((cell hi ha).v hc).flip.Keeps ((cell hj ha).v hc).flip
      ((G.t hi hj lt).v ha) ((z.t hi hj lt ha).v hc)
  edgeNeg {a b i c : ι} (ha : a ∈ J) (hb : b ∈ J) (lt : a < b) (hi : i ∈ I) (hc : c ∈ L) :
    ((cell hi hb).v hc).flip.Keeps ((cell hi ha).v hc).flip
      ((G.row hi).t ha hb lt) (((z.row hi).t ha hb lt).v hc)
  edgeCo {i a c : ι} (hi : i ∈ I) (ha : a ∈ J) (hc : c ∈ L) :
    (vac.v hc).flip.Keeps ((cell hi ha).v hc).flip ((o.cap hi).t ha) ((z.co hi ha).v hc)


namespace UpX

variable {G : NGrid S A J I} {V : Bundle S A} {o : Coeval G (PosSys.const V G.guardOut)}
  {Y : PosSys S B L} {z : Triple S C L J I} (w : p.UpX o Y z)

abbrev row (hi : i ∈ I) : p.Minus (G.row hi) Y.tuple (z.middle.row hi) where
  active := w.neg
  calm := w.calm.tuple
  v ha := (w.cell hi ha).tuple.flip
  edge ha hb lt := (w.cell hi hb).peel (w.cell hi ha) (.one z.la ha _) w.calm
    _ ((z.row hi).t ha hb lt) (fun _ hc => w.edgeNeg ha hb lt hi hc)

abbrev bridge : Coeval.Bridge (p.P w.calm.tuple) p.Q o z.coeval where
  grid :=
    { left := p.rigidP _ w.pos
      right := p.rigidQ w.pos
      leftIn := p.rigidP _ w.neg
      rightIn := p.rigidQ w.neg
      row := fun hi => (w.row hi).bridge
      edge := fun hi hj lt ha => (w.cell hi ha).peel (w.cell hj ha) (.one z.dl hi _) w.calm
        _ (z.t hi hj lt ha) (fun _ hc => w.edgePos hi hj lt ha hc)
        w.calm.tuple (w.pos.slot hi hj lt) }
  roof := .const (p.rigidP _ w.pos) (p.rigidQ w.pos) _ (w.vac.tuple.flip.coinc _)
  left hi := p.pinsP _ w.arms hi
  right hi := p.pinsQ w.arms hi
  cap hi ha := w.vac.peel (w.cell hi ha) (.one z.la ha _) w.calm
    _ (z.co hi ha) (fun _ hc => w.edgeCo hi ha hc) w.calm.tuple (.one (w.arms ha hi))


abbrev base : p.Plus G.base Y.tuple z.middle.base :=
  Plus.ofBridge w.pos w.bridge.grid.base

abbrev pair : p.Plus o.pair Y.tuple z.coeval.pair :=
  Plus.ofBridge w.pos w.bridge.pair

lemma back : w.base.tuple.Leg w.pair.tuple o.back.hom z.beta.hom :=
  (Expo.leg_iff _ _ w.calm.tuple).mpr w.bridge.back

lemma fwd : w.vac.tuple.flip.Leg w.pair.tuple o.fwd.hom z.d.hom :=
  (Expo.leg_iff _ _ w.calm.tuple).mpr
    (w.bridge.fwd (w.vac.tuple.flip.coinc w.calm.tuple) (fun _ _ => rfl))

end UpX


/-- Exterior product of a third list with an evaluation. -/
structure DownX (p : Split T A B C D) {G : PGrid S B L J} {V : Bundle S B}
    (X : PosSys S A I) (o : Eval G (NegSys.const V G.guardOut)) (z : Triple S C L J I) where
  pos : p.flip.ActiveOn S L
  neg : p.flip.ActiveOn S J
  arms : p.flip.ActiveTo S L J
  calm : p.U.CalmPos X
  calmRow {a : ι} (ha : a ∈ J) : p.V.CalmPos (G.row ha)
  v {i a c : ι} (hi : i ∈ I) (ha : a ∈ J) (hc : c ∈ L) :
    p.Exb (X.v hi) ((G.row ha).v hc) (((z.row hi).row ha).v hc)
  vac : p.Plus X V z.right
  edgeOut {i j a c : ι} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) (ha : a ∈ J) (hc : c ∈ L) :
    (v hi ha hc).Keeps (v hj ha hc) (X.t hi hj lt) ((z.t hi hj lt ha).v hc)
  edgePos {c d i a : ι} (hc : c ∈ L) (hd : d ∈ L) (lt : c < d) (hi : i ∈ I) (ha : a ∈ J) :
    (v hi ha hc).flip.Keeps (v hi ha hd).flip
      ((G.row ha).t hc hd lt) (((z.row hi).row ha).t hc hd lt)
  edgeNeg {a b i c : ι} (ha : a ∈ J) (hb : b ∈ J) (lt : a < b) (hi : i ∈ I) (hc : c ∈ L) :
    (v hi hb hc).flip.Keeps (v hi ha hc).flip
      ((G.t ha hb lt).v hc) (((z.row hi).t ha hb lt).v hc)
  edgeEv {i a c : ι} (hi : i ∈ I) (ha : a ∈ J) (hc : c ∈ L) :
    (v hi ha hc).flip.Keeps (vac.v hi).flip
      ((o.cap ha).t hc) (((z.ev hi).cap ha).t hc)

namespace DownX

variable {G : PGrid S B L J} {V : Bundle S B} {X : PosSys S A I}
  {o : Eval G (NegSys.const V G.guardOut)} {z : Triple S C L J I}
  (w : p.DownX X o z)

include w in
lemma calmBase : p.V.CalmNeg G.base :=
  fun _ ha => (w.calmRow ha).tuple

include w in
lemma calmPair : p.V.CalmNeg o.pair :=
  fun _ ha t => p.V.middle ((o.atRow ha).shape.ses.app t)
    (w.vac.calm _) (w.calmBase ha t)

abbrev cell (hi : i ∈ I) (ha : a ∈ J) :
    p.flip.Plus (G.row ha) (X.v hi) ((z.row hi).row ha) where
  active := w.pos
  calm := w.calm hi
  v hc := (w.v hi ha hc).flip
  edge hc hd lt := w.edgePos hc hd lt hi ha


abbrev bridge (hi : i ∈ I) : Eval.Bridge (p.flip.P (w.calm hi)) p.flip.Q o (z.ev hi) where
  grid :=
    { left := p.flip.rigidP _ w.neg
      right := p.flip.rigidQ w.neg
      leftIn := p.flip.rigidP _ w.pos
      rightIn := p.flip.rigidQ w.pos
      row := fun ha => (w.cell hi ha).bridge
      edge := fun ha hb lt hc => w.edgeNeg ha hb lt hi hc _ (w.neg.slot ha hb lt) }
  roof := .const (p.flip.rigidP _ w.neg) (p.flip.rigidQ w.neg) _ ((w.vac.v hi).flip.coinc _)
  left ha := p.flip.pinsP _ w.arms ha
  right ha := p.flip.pinsQ w.arms ha
  cap ha hc := w.edgeEv hi ha hc _ (.one (w.arms hc ha))

abbrev row (hi : i ∈ I) : p.flip.Minus G.base (X.v hi) (z.middle.row hi) :=
  Minus.ofBridge w.neg (w.bridge hi).grid.base

abbrev pr (hi : i ∈ I) : p.flip.Minus o.pair (X.v hi) (z.tip.row hi) :=
  Minus.ofBridge w.neg (w.bridge hi).pair

lemma short (hi : i ∈ I) (ha : a ∈ J) :
    ((w.pr hi).v ha).Leg ((w.row hi).v ha)
      (o.atRow ha).short.hom ((z.ev hi).atRow ha).short.hom :=
  (Expo.leg_iff _ _ (w.calm hi)).mpr ((w.bridge hi).short ha)

lemma top (hi : i ∈ I) (ha : a ∈ J) :
    ((w.pr hi).v ha).Leg (w.vac.v hi).flip
      (o.atRow ha).top.hom ((z.ev hi).atRow ha).top.hom :=
  (Expo.leg_iff _ _ (w.calm hi)).mpr ((w.bridge hi).top ha)

section

variable (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) (ha : a ∈ J)

lemma edgeRow :
    ((w.row hi).v ha).flip.Keeps ((w.row hj).v ha).flip
      (X.t hi hj lt) ((z.middle.t hi hj lt).v ha) :=
  (w.cell hi ha).peel (w.cell hj ha) (.one z.dl hi _) (w.calmRow ha)
    _ (z.t hi hj lt ha) (fun _ hc => w.edgeOut hi hj lt ha hc)

lemma edgePr :
    ((w.pr hi).v ha).flip.Keeps ((w.pr hj).v ha).flip
      (X.t hi hj lt) ((z.tip.t hi hj lt).v ha) := by
  apply Expo.keeps
  intro _ _
  apply ((z.ev hj).atRow ha).pull_slot_ext ((w.bridge hj).right ha) (.one z.dl hi _)
  · exact Expo.after (w.short hi ha).flip (w.short hj ha).flip
      ((z.transition hi hj lt).v_short ha .refl).symm (w.calmBase ha) (w.edgeRow hi hj lt ha)
  · exact Expo.after (w.top hi ha).flip (w.top hj ha).flip
      ((z.transition hi hj lt).v_top ha .refl).symm w.vac.calm (w.vac.edge hi hj lt)

end

abbrev base : p.Plus X G.base.tuple z.middle.base where
  active := w.vac.active
  calm := w.calmBase.tuple
  v hi := (w.row hi).tuple.flip
  edge hi hj lt := (w.row hi).peel (w.row hj) (.one z.ab hi _) w.calmBase
    _ (z.middle.t hi hj lt) (fun _ ha => w.edgeRow hi hj lt ha)

abbrev pair : p.Plus X o.pair.tuple z.tip.base where
  active := w.vac.active
  calm := w.calmPair.tuple
  v hi := (w.pr hi).tuple.flip
  edge hi hj lt := (w.pr hi).peel (w.pr hj) (.one z.ab hi _) w.calmPair
    _ (z.tip.t hi hj lt) (fun _ ha => w.edgePr hi hj lt ha)

lemma back : w.pair.tuple.flip.Leg w.base.tuple.flip o.back.hom z.alpha.hom :=
  w.pair.peel_leg w.base _ z.project <| fun _ hi =>
    (Expo.leg_iff _ _ (w.calm hi)).mpr (w.bridge hi).back

lemma fwd : w.pair.tuple.flip.Leg w.vac.tuple.flip o.fwd.hom z.e.hom :=
  w.pair.peel_leg w.vac _ z.contract <| fun _ hi =>
    (Expo.leg_iff _ _ (w.calm hi)).mpr
      ((w.bridge hi).fwd ((w.vac.v hi).flip.coinc _) (fun _ _ => rfl))

end DownX
end Split
end BSD.P4.Maneuver

end
end OAI.NumberTheory.BirchSwinnertonDyer
