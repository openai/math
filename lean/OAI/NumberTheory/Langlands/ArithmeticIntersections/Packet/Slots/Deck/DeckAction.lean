module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Passive transport of triangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots.Deck

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {D L : A.Deck} {Q : Chart G ι} {a : Cut S}

abbrev trail (D : A.Deck) (Q) (x) := (A.box D.P Q).cyl D.I x

namespace Flank

variable (d : D.Flank Q)
include d

lemma trail_lo : D.trail Q (A.box D.P Q).lo = (D.obj ⊗ᵥ A.obj Q).lo := by
  rw [trail,Ivl.cyl_lo,d.shuffle]

lemma has_trail {x} (hx : (A.box D.P Q).Has x) :
    (D.obj ⊗ᵥ A.obj Q).Has (D.trail Q x) := by rw [← d.shuffle]; exact hx.cyl _

lemma apart_tile (i s t) : Apart D.I (A.tile D.P Q i s t) :=
  D.d.rectK d.di'.symm (D.dslot _) (D.gen.mobile.apart_slot d.di.symm _)

lemma trail_tri_le {E : Set ι} (he : E.Infinite) (f) {z}
    (lo : (D.obj ⊗ᵥ A.obj Q).lo ≤ z)
    (ht : ∀ i ∈ E, ∀ s t, Test f s t → D.trail Q (A.tile D.P Q i s t) ≤ z) :
    D.trail Q (A.tri D.P Q f) ≤ z := by
  rw [← d.shuffle] at lo
  exact Ivl.cyl_span_le (D.gen.generate (Chart.apart_iff.mp d.dp.symm) f he).symm
    (fun _ => A.has_tile ..) D.bare d.apart_box (fun _ => d.apart_tile ..)
    (D.apart.tri D.gen.mobile d.di.symm _) lo (fun i => ht _ i.1.property _ _ i.2.property)

end Flank

abbrev trace (D : A.Deck) (Q) (f) (X) :=
  A.tri D.P Q f ⊓ (A.obj Q).cyl (A.obj D.P) (A.slot Q X)

lemma Flank.trail_trace (d : D.Flank Q) (f X) :
    D.trail Q (D.trace Q f X) =
    D.trail Q (A.tri D.P Q f) ⊓ (A.obj Q).cyl D.obj (A.slot Q X) := by
  rw [← d.shuffle_right,trace]
  apply Ivl.cyl_inf (A.has_tri ..) _ D.bare d.apart_box
    (D.apart.tri D.gen.mobile d.di.symm _)
    (d.di'.symm.cylK D.d (D.gen.mobile.apart_slot d.di.symm _))
  rw [A.box_comm]
  exact (D.gen.mds.has_slot ..).cyl _

/-- An arrow tested on single slots in infinitely many epochs. -/
structure Scout (D L : A.Deck) (a : Cut S) : Prop where
  hom : a.Hom D.obj L.obj
  infinite : Set.Infinite {i | ∀ f, D.Pass L a (.single i f)}

structure Scan (D L : A.Deck) (a : Cut S) (Q : Chart G ι) : Prop extends Scout D L a where
  d : D.Flank Q
  l : L.Flank Q
  apart : Apart Q a

abbrev send (D L : A.Deck) (Q) (a : Cut S) := D.obj.wk L.obj a (A.obj Q)

namespace Scan

variable (s : Scan D L a Q)
include s

lemma hom_send : (D.send L Q a).Hom (D.obj ⊗ᵥ A.obj Q) (L.obj ⊗ᵥ A.obj Q) :=
  s.hom.wk (A.bare_obj _) (D.gen.mobile.apart_obj s.d.apart.symm).symm
    (D.gen.mobile.apart_obj s.l.apart.symm).symm
    (D.gen.mobile.apart_obj s.apart.symm).symm

lemma image_rect_le {x y} (hx : D.obj.Has x) (dx : Apart Q x)
    (hy : a.image x ≤ y) (X) :
    (D.send L Q a).image (D.obj.rect (A.obj Q) x (A.slot Q X)) ≤
      L.obj.rect (A.obj Q) y (A.slot Q X) := by
  have h {β : Type} [MulAction Sym β] {b : β} (d : Apart Q b) :
      Apart (A.obj Q,A.slot Q X) b :=
    ((D.gen.mobile.apart_obj d.symm).prod (D.gen.mobile.apart_slot d.symm X)).symm
  rw [send,s.hom.image_rect hx (D.gen.mds.has_slot ..) (A.bare_obj _)
    (h s.d.apart) (h s.l.apart) (h s.apart) (h dx)]
  exact Ivl.rect_mono _ _ hy le_rfl

lemma image_tile (i) (hi : ∀ f, D.Pass L a (.single i f)) (u v) :
    (D.send L Q a).image (D.trail Q (A.tile D.P Q i u v)) ≤
      L.trail Q (A.tile L.P Q i u v) := by
  unfold trail Slots.tile
  rw [s.d.shuffle_rect,s.l.shuffle_rect]
  exact s.image_rect_le (D.has _) (s.d.apart_flag _) (hi _) _

lemma image_tri (f) :
    (D.send L Q a).image (D.trail Q (A.tri D.P Q f)) ≤ L.trail Q (A.tri L.P Q f) := by
  have hl := s.l.has_trail (A.has_tri _ _ f)
  rw [s.hom_send.image_le_iff (s.d.has_trail (A.has_tri ..)) hl]
  apply s.d.trail_tri_le s.infinite _ (s.hom_send.rel.rev.has_image _).1
  intro i hi u v ht
  rw [← s.hom_send.image_le_iff (s.d.has_trail (A.has_tile ..)) hl]
  exact (s.image_tile i hi u v).trans (Ivl.cyl_mono _ _ (A.tile_le_tri _ _ i ht))

lemma image_trace (f X) :
    (D.send L Q a).image (D.trail Q (D.trace Q f X)) ≤ L.trail Q (L.trace Q f X) := by
  rw [s.d.trail_trace,s.l.trail_trace]
  refine le_inf ((Cut.image_mono le_rfl inf_le_left).trans (s.image_tri f))
    ((Cut.image_mono le_rfl inf_le_right).trans ?_)
  unfold Ivl.cyl
  rw [Ivl.rect_comm (A.obj Q) D.obj,Ivl.rect_comm (A.obj Q) L.obj]
  exact s.image_rect_le D.obj.has_hi s.d.apart.hiK (s.hom.rel.has_image _).2 _

end Scan
end Slots.Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
