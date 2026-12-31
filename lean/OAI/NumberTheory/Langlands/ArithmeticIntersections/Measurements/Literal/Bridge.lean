module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Blend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Tag

/-!
# From book pricing scenes to literal price readers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal



open OC

variable {s : Scale} {F N : Type} [CommRing F]
variable {C : Ac.{0}} [Tensor C] {g : C → Prop}

/-- Compatibility for convex interpolation of probes. -/
structure Reader.Blends (q : Scene C (RayStar N) g) (p : Budget s F)
    (r : Reader s F N q.data) : Prop where
  blend : ∀ {A B T L J} [Finite L] [Finite J] {f : Entries F L A B T}
    (w : Weight J) (x : J → Pose A) (y : J → Pose B) (z : J → TagPose T),
    Pose.Centered w x → Pose.Centered w y → TagPose.Centered w z →
    Valid p A B T f →
    (∀ j, Valid p (x j).bundle (y j).bundle (z j).toTag f) →
    q.Blend w (r.read A B T f) (fun j => r.read (x j).bundle (y j).bundle (z j).toTag f)

abbrev Bundle.vert (A : Bundle s) (t : ℝ) : Bundle s :=
  A.place (fun i => A.time i + t) A.scores

open Classical in
structure Bridge (q : Scene C (RayStar N) g) (p : Budget s F)
    (I : Incarnation s C F) (r : Reader s F N q.data) : Prop where
  readerLaw : r.Law p
  blends : r.Blends q p
  read_tag {L : Type} [Finite L] (T : Tag N) (u : L → T.Val) :
    r.read .one .one T (fun l i _ _ _ => if u l = i then 1 else 0) =
    q.tag T.fmt T.score u
  read_vertical {L} [Finite L] {A B T} (t : ℝ) {f : Entries F L A B T} :
    Valid p A B T f → Valid p (A.vert t) (B.vert t) (T.map (higher t)) f →
    r.read (A.vert t) (B.vert t) (T.map (higher t)) f = q.vert t (r.read A B T f)
  read_slots (A B : Slots s) {T L} [Finite L] {f : Entries F L (.ofSlots A) (.ofSlots B) T} :
    Valid p (.ofSlots A) (.ofSlots B) T f →
    r.read (.ofSlots A) (.ofSlots B) T f =
    q.token (A.ports I.atom) (B.ports I.atom) T.fmt T.score
      (fun l t => I.map A.wire B.wire (f l t))
  legal (A B : Slots s) {T : Tag N} {L} {f : Entries F L (.ofSlots A) (.ofSlots B) T} :
    Valid p (.ofSlots A) (.ofSlots B) T f →
    Legal g (A.ports I.atom) (B.ports I.atom) T.fmt T.score
      (fun l t => I.map A.wire B.wire (f l t))

/-- Build break for literal price upgrades. -/
class BridgeTheorem : Prop where
  exists_reader {s : Scale} {F N : Type} [CommRing F] [Nontrivial N]
    {C : Ac.{0}} [Tensor C] {g : C → Prop}
    (q : Scene C (RayStar N) g) {p : Budget s F} {I : Incarnation s C F} :
    q.toPrice.BookLaw g → Compatible q.toPrice g p I → ∃ r, Bridge q p I r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
