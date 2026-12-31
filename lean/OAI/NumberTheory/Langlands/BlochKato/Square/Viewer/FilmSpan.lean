module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.FilmStrip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
public import OAI.NumberTheory.Langlands.CutLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.PassiveShuffle

/-!
# Spanning films
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Square.Viewer

open Section Fam ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} {S : Space} {A : Slots G ι S} {B : Surface G}
  {F : Fam B.D} [Scene F] (V : Viewer A F) (P : Post G ι) (i : Bool)

local notation "U" => A.obj (P.get i)
local notation "D" => A.obj (P.get (!i))

variable {V P i}
variable {α : Type} {x : α → F} {X : α → Cut S}

private theorem film_span_aux (h : A.Seams)
    (dx : Apart P x) (integral : (⨅ j, x j) ≤ F.scalar 0)
    (fresh : Apart (D) ((U).lo ⊔ Cut.span X))
    (film : ∀ j, V.FilmStrip P i (x j) (X j)) :
    V.FilmStrip P i (⨅ j, x j) ((U).lo ⊔ Cut.span X) where
  integral := integral
  apart := dx.map (fun x => ⨅ j, x j) fun s => ((F.ren s).iso.map_iInf x).symm
  has := ⟨le_sup_left, sup_le (U).le (Cut.span_le fun j => (film j).has.2)⟩
  fresh := fresh
  eval := by
    have bound : BddAbove (Set.range X) :=
      ⟨(U).hi, by rintro _ ⟨j,rfl⟩; exact (film j).has.2⟩
    rw [V.eval_iInf dx]
    apply le_antisymm
    · refine sup_le ?_ (Cut.span_le fun j => ?_)
      · rw [← P.cyl_lo A i]
        exact P.cyl_mono _ _ le_sup_left
      · rw [(film j).eval]
        exact P.cyl_mono _ _ ((Cut.le_span bound j).trans le_sup_right)
    · apply Ivl.cyl_span_le rfl (fun j => (film j).has) (A.bare_obj _) (P.apart_objs h i)
        (fun j => (film j).fresh) fresh
      · rw [← P.box_eq]
        exact le_sup_left
      intro j
      have b : BddAbove (Set.range (fun k => V.eval P (x k))) :=
        ⟨(P.box A).hi, by rintro _ ⟨k,rfl⟩; exact (V.has P (x k)).2⟩
      exact (film j).eval.ge.trans ((Cut.le_span b j).trans le_sup_right)

theorem film_span (h : A.Seams)
    (dx : Apart P x) (fresh : Apart (D) ((U).lo ⊔ Cut.span X))
    (film : ∀ j, V.FilmStrip P i (x j) (X j)) :
    V.FilmStrip P i (F.scalar 0 ⊓ (⨅ j, x j)) ((U).lo ⊔ Cut.span X) := by
  cases isEmpty_or_nonempty α
  · rw [sup_of_le_left (Cut.span_le fun j => isEmptyElim j), iInf_of_empty, inf_top_eq]
    exact FilmStrip.free (h:=h) ..
  · obtain ⟨j⟩ := ‹Nonempty α›
    have le := (iInf_le x j).trans (film j).integral
    rw [inf_of_le_right le]
    exact film_span_aux h dx le fresh film

end Square.Viewer
end OAI.NumberTheory.Langlands.BlochKato
