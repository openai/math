module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Fork
public import OAI.NumberTheory.Langlands.BlochKato.Square.Prism
public import OAI.NumberTheory.Langlands.BlochKato.Square.Triangle

/-!
# Fork pieces for triangles and axis cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}

theorem Post.tile_eq (P : Post G ι) (A : Slots G ι S) (j s t) :
    P.tile A j s t = P.panel A true (.single j t.profile) (.single j s.profile) := rfl

variable (h : A.Seams)
include h

theorem Arrow.tile (ha : Arrow A P Q a) (j s t) :
    a.image (P.tile A j s t) ≤ Q.tile A j s t :=
  ha.panel h ..

theorem Arrow.triAge (ha : Arrow A P Q a) (f) :
    a.image (P.triAge A f) ≤ Q.triAge A f := by
  rw [ha.hom.image_le_iff (P.has_triAge ..) (Q.has_triAge ..),
    P.triAge_le]
  refine ⟨(ha.rel.rev.has_image _).1,fun j s t st =>
    (ha.hom.image_le_iff (P.has_tile ..) (Q.has_triAge ..)).mp
      ((ha.tile h ..).trans (Q.tile_le_triAge _ j st))⟩

theorem Twin.triAge_eq (ha : Twin A P Q a) (f) :
    a.image (P.triAge A f) = Q.triAge A f := by
  refine le_antisymm (ha.triAge h _) ?_
  rw [← ha.iso.image_rev_image (Q.has_triAge _ f)]
  exact Cut.image_mono_right (ha.rev_arrow.triAge h _)

namespace Growing

open Analysis.Langlands

variable {x : Cut S}

private def triPiece (h : A.Seams) (P : Post G ι) (j : ι)
    {f : Age G} {s t : Strip G} (st : Active f s t) :
    Piece A P true (fun Q => Q.triAge A f) j where
  v := .single j t.profile
  z Q := Q.tile A j s t
  has Q := Q.has_tile ..
  le Q := Q.tile_le_triAge _ j st
  slot Q := by rw [Q.tile_eq,Q.panel_eq h]; exact inf_le_left
  lifts Q u hu _ a ha := by
    rw [Cut.image_seq,P.tile_eq,Q.tile_eq,
      Q.panel_proj h _ (epoch_add_sup _ hu _),ha.panel_eq h]

theorem triAge [Uncountable ι] [T2Space G] (hx : (P.box A).lo ≤ x)
    {f : Age G} (ne : ¬ P.triAge A f ≤ x) :
    Growing A P x true (fun Q => Q.triAge A f) := by
  refine of_piece h fun E hE => ?_
  by_contra! k
  refine ne (P.triAge_le_of h.toGenerated hE hx ?_)
  exact fun j jE s t st => k j jE (triPiece h P j st)

omit h in
structure AxisTest (A : Slots G ι S) (i : Bool) (d : Chart G ι → Cut S) : Prop where
  has p : (A.obj p).Has (d p)
  apart {p q : Chart G ι} (hpq : p.wire ≠ q.wire) : Apart (d p) q
  twin {P Q : Post G ι} {a : Cut S} (ha : Twin A P Q a) (hw : P.w = Q.w) :
    a.image (P.cyl A (!i) (d (P.get (!i)))) = Q.cyl A (!i) (d (Q.get (!i)))

variable {i : Bool} {d : Chart G ι → Cut S}

private def axisPiece (h : A.Seams) (D : AxisTest A i d) (P : Post G ι) (j : ι)
    (f : Profile G) :
    Piece A P i (fun Q => Q.cyl A (!i) (d (Q.get (!i)))) j where
  v := .single j f
  z Q := Q.prism A i (.single j f) (d (Q.get (!i)))
  has Q := Q.has_prism h (D.has _) _
  le Q := by rw [Q.prism_eq h (D.has _)]; exact inf_le_right
  slot Q := by rw [Q.prism_eq h (D.has _)]; exact inf_le_left
  lifts Q u hu hw a ha := by
    rw [Cut.image_seq,
      Q.prism_proj h (D.has _) (D.apart (Q.wire_ne i).symm) (epoch_add_sup _ hu _),
      ← Q.get_cut_other i u,
      Post.prism_eq _ h (D.has _),Post.prism_eq _ h (D.has _),
      ha.iso.image_inf (Post.has_slot _ h ..),ha.slot_eq h,D.twin ha hw]

theorem axis [Uncountable ι] [T2Space G] (D : AxisTest A i d)
    (ne : ¬ P.cyl A (!i) (d (P.get (!i))) ≤ x) :
    Growing A P x i (fun Q => Q.cyl A (!i) (d (Q.get (!i)))) := by
  refine of_piece h fun E hE => ?_
  obtain ⟨j,jE⟩ := hE.nonempty
  obtain ⟨F,e,-,g⟩ := Post.exists_mp G j (le_max_right (P.w i) 0)
  have s : Finsupp.single j (F j) = F := by ext k : 1; by_cases hj : k = j <;> simp [hj,g]
  refine ⟨j,jE,axisPiece h D P j (F j),?_⟩
  change ¬ P.prism A _ (.single j (F j)) _ ≤ x
  rw [s,P.prism_eq h (D.has _),P.slot_full h ((le_max_left ..).trans e.ge),
    inf_eq_right.mpr (P.has_cyl A (D.has _)).2]
  exact ne

end Growing

end OAI.NumberTheory.Langlands.BlochKato.Square
