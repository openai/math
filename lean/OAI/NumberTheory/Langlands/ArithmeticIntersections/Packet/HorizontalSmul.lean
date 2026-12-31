module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal

/-!
# Symmetry on horizontal arrows
-/

@[expose] public section
noncomputable section

open scoped Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {R : Type} [CommRing R] [LinearOrder R] {S : MobilePP R}
variable {A : Slots G ι S} (h : A.Mobile)
variable {P Q : Chart G ι} {a : Cut S} {i : ι}
variable (g : Sym)

include h

lemma Horizontal.smul (ha : A.Horizontal P Q a) :
    A.Horizontal (g • P) (g • Q) (g • a) where
  hom := by rw [← h.smul_obj, ← h.smul_obj]; exact ha.hom.smul g
  slot_le X := by
    rw [← h.smul_slot, ← h.smul_slot, ← Cut.smul_image]
    exact Cut.smul_mono g (ha.slot_le X)

lemma HIso.smul (ha : A.HIso P Q a) : A.HIso (g • P) (g • Q) (g • a) where
  horizontal := ha.horizontal.smul h g
  rev_horizontal := by rw [← Cut.smul_rev]; exact ha.rev_horizontal.smul h g

lemma OntoAt.smul (ha : A.OntoAt P Q a i) : A.OntoAt (g • P) (g • Q) (g • a) i := by
  intro f
  rw [← h.smul_slot, ← h.smul_slot, ← Cut.smul_image,ha f]

lemma Good.smul (ha : A.Good P Q a) : A.Good (g • P) (g • Q) (g • a) :=
  ⟨ha.horizontal.smul h g, ha.infinite.mono fun _ hi => OntoAt.smul h g hi⟩

lemma ArrowIso.smul {P' Q' b} (e : A.ArrowIso P Q a P' Q' b) :
    A.ArrowIso (g • P) (g • Q) (g • a) (g • P') (g • Q') (g • b) := by
  obtain ⟨u,v,hu,hv,he⟩ := e
  exact ⟨_,_,hu.smul h g,hv.smul h g, by rw [← Cut.smul_seq,← Cut.smul_seq,he]⟩

lemma Mobile.smul_proj (P X) : g • A.proj P X = A.proj (g • P) X := by
  rw [Slots.proj,Cut.smul_ident,h.smul_obj]
  rfl

lemma Mobile.smul_res (P X a) : g • A.res P X a = A.res (g • P) X (g • a) := by
  rw [Slots.res,Cut.smul_seq,h.smul_proj,Slots.res]

lemma Mobile.supports_proj (P X) : Supports {P.wire} (A.proj P X) := by
  intro g hg
  rw [h.smul_proj,P.supports g hg]

variable {V : Type*} [MulAction Sym V] {v : V}

lemma Mobile.apart_proj (hv : Apart v P) (X) : Apart v (A.proj P X) :=
  hv.map (fun p => A.proj p X) fun _ => (h.smul_proj ..).symm

end Slots

/-- External packet of a prescribed width. -/
lemma Supported.external {V : Type*} [MulAction Sym V] {v : V} (hv : Supported v)
    (G ι : Type) [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [Nonempty ι] (r : ℝ) :
    ∃ P : Chart G ι, P.width = r ∧ Apart P v := by
  obtain ⟨s,hs,hsv⟩ := hv
  obtain ⟨P,e,hd⟩ := hs.exists_width G ι r
  exact ⟨P,e,Chart.apart_left.mpr ((hs.apart_wire_iff.mpr hd).symm.of_support hs hsv)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
