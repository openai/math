module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Screen.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RoomLink.Link
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Intervals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.UL


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.P2.Screen
open SharedCat H Gauss Clone

attribute [local instance 2000] Preorder.smallCategory

variable {ι : Type} {u : Factorial} {P : ι → Pencil} {a : ι → ℚ}
    (s t : Screen u P a)

/-- Two kinds of labels on a wire: corresponding section inclusions
and jet levels. (See `reach` for the jet filtrations and laws.) -/
public inductive WireTag (p : Pole) :
    Subobject (s.wire.obj p) → Subobject (t.wire.obj p) → Prop
  | cut {q} (h : q ≤ p) : WireTag p (s.wire.cut h) (t.wire.cut h)
  | jet (i x r) : WireTag p (s.level p i x r) (t.level p i x r)

public noncomputable abbrev card (p : Pole) :
    Card (TensorCat.of s.last.UL) (TensorCat.of t.last.UL) :=
  ⟨_,_,WireTag s t p⟩

/-- *All* poles at once, in one World. -/
@[expose] public def Sync : Prop :=
  ∃ W : World (TensorCat.of s.last.UL) (TensorCat.of t.last.UL), ∀ p, W.keeps (card s t p)

/-- World comparison at one cap, with Gaussianity at target. -/
private structure Aligned (D : Pole) where
  gaussian : Gaussian (t.C D)
  W : World (s.C D) (t.C D)
  tag : Subobject (s.tp D) → Subobject (t.tp D) → Prop
  keeps : W.keeps ⟨_,_,tag⟩
  room p : tag (s.room D p) (t.room D p)
  jet i x r : tag ((s.tab D).jet i x r) ((t.tab D).jet i x r)

private lemma align (d : ∀ D, Desk (s.C D))
    (h : ∀ D, (d D).Covers (s.tp D) (s.tab D).Marked) :
    ∃ t, Nonempty (∀ D, Aligned s t D) := by
  choose y R k l _ tag using fun D => (h D).realize
  choose! f hf using tag
  let t : Screen u P a := {
    C D := (d D).D
    tp D := y D
    tab D := (s.tab D).map (f D)
    valid D := by
      intro κ _ g
      exact (l D).models (fun h => hf D _ (.cut h))
        (fun i x r => hf D _ (.jet (g i) x r)) (s.valid D g)
  }
  exact ⟨t,⟨fun D => ⟨(d D).gaussian,(d D).world,R D,k D,
    fun p => hf D _ (.cut (posPart_nonneg (D-p))),
    fun i x r => hf D _ (.jet i x r)⟩⟩⟩

variable {s t}

private lemma pull_room (s : Screen u P a) (D : Pole) {p q} (h : q ≤ p) :
    ((s.spool D).cut h) = (s.room D q).pull (s.port D p) := by
  rw [← s.port_cut D h, Subobject.pull_push_of_mono]

/-- Matching the bounded rooms, even as caps grow. -/
private lemma Aligned.rooms {D} (e : Aligned s t D) (p : Pole) :
    ∃ R, e.W.keeps ⟨_,_,R⟩ ∧
      (∀ q (h : q ≤ p), R ((s.spool D).cut h) ((t.spool D).cut h)) ∧
      ∀ i x r, R (s.label D p i x r) (t.label D p i x r) := by
  refine ⟨_,e.W.mono e.keeps (s.port D p) (t.port D p) ?_,?_,?_⟩
  · unfold port
    rw [Subobject.push_arrow_top, Subobject.push_arrow_top]
    exact e.room p
  · exact fun q h => ⟨_,_,e.room q,s.pull_room D h,t.pull_room D h⟩
  · exact fun i x r => ⟨_,_,e.jet i x r,rfl,rfl⟩

/-- One last ultralimit across the caps. -/
private lemma aligned_sync (e : ∀ D, Aligned s t D) :
    Gaussian t.last.UL ∧ Sync s t := by
  let d (i : Index) : Desk (s.C i.2) := ⟨_,(e _).gaussian,(e _).W⟩
  refine ⟨(Desk.ul d net).gaussian,(Desk.ul d net).world,fun p => ?_⟩
  choose R k cut jet using fun D => (e D).rooms p
  apply (Desk.ul d net).world.sub
    (Desk.ul_keeps d net _ _ (.of_forall (fun i => k i.2)))
  intro _ _ tag
  cases tag with
  | cut h =>
    exact ⟨_,_,.of_forall (fun i => cut i.2 _ h), Sheet.ultra_cut .., Sheet.ultra_cut ..⟩
  | jet i x r =>
    exact ⟨_,_,.of_forall (fun z => jet z.2 i x r), rfl, rfl⟩

/-- Cloning through to the last wire. Thus `Reads.on_hulls` for the
cylinder labels on all nonempty products. -/
public theorem clone_wire {A : Arith.{0}} {T : Tape A} {J : T.Jets P}
    (h : J.Valid u a) (c : J.Clones) :
    ∃ t, Gaussian (t : Screen u P a).last.UL ∧ Sync (tape h) t := by
  obtain ⟨d,covers⟩ := c
  obtain ⟨t,⟨e⟩⟩ := align (tape h) (fun _ => d) (fun D => covers D.width)
  exact ⟨t,aligned_sync e⟩

end BSD.P2.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
