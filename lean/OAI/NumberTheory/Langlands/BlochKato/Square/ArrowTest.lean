module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.BiHorizontal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Testing arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}

theorem arrow_iff :
    Arrow A P Q a ↔ A.BiHorizontal P.h P.v Q.h Q.v a :=
  ⟨fun h => ⟨h.hom,h.slot false,h.slot true⟩,
    fun h => ⟨h.hom, by rintro (_|_); exact h.left; exact h.right⟩⟩

theorem arrow_iff_flip :
    Arrow A P Q a ↔ A.BiHorizontal P.v P.h Q.v Q.h a := by
  have e (P : Post G ι) : A.box P.v P.h = P.box A := Ivl.tensor_comm ..
  constructor
  · intro h
    exact ⟨by rw [e,e]; exact h.hom,h.slot true,h.slot false⟩
  · intro h
    exact ⟨by rw [← e,← e]; exact h.hom, by rintro (_|_); exact h.right; exact h.left⟩

theorem twin_iff :
    Twin A P Q a ↔ A.BiHIso P.h P.v Q.h Q.v a :=
  ⟨fun h => ⟨arrow_iff.mp h.toArrow,arrow_iff.mp h.rev_arrow⟩,
    fun h => ⟨arrow_iff.mpr h.horizontal,arrow_iff.mpr h.rev_horizontal⟩⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {T : Set (MP G ι)} (h : A.Seams)
include h

theorem Post.apart_obj (P : Post G ι) (i) :
    Apart (P.get i) (A.obj (P.get (!i))) :=
  h.mobile.apart_obj (Chart.apart_iff.mpr (P.wire_ne i))

theorem arrow_test (dt : A.Detects T) (hom : a.Hom (P.box A) (Q.box A))
    (slot : ∀ i X, X ∈ T → a.image (P.slot A i X) ≤ Q.slot A i X) :
    Arrow A P Q a where
  hom := hom
  slot i X := by
    rw [P.box_eq _ i,Q.box_eq _ i] at hom
    exact dt.passive (A.bare_obj _) (A.bare_obj _)
      (P.apart_obj h i) (Q.apart_obj h i) hom (slot i) _

theorem twin_test (dt : A.Detects T) (hi : a.Iso (P.box A) (Q.box A))
    (slot : ∀ i X, X ∈ T → a.image (P.slot A i X) = Q.slot A i X) :
    Twin A P Q a :=
  ⟨arrow_test h dt hi.hom (fun i X hx => (slot i X hx).le),
    arrow_test h dt hi.rev.hom (fun i X hx => by
      rw [← slot i X hx, hi.rev_image_image (P.has_slot h ..)])⟩

omit h [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
/-- Fills singletons in epoch j. -/
def Fills (A : Slots G ι S) (P Q : Post G ι) (a : Cut S) (j : ι) : Prop :=
  ∀ (i : Bool) (f : Profile G),
    a.image (P.slot A i (.single j f)) = Q.slot A i (.single j f)

theorem Twin.fills (ha : Twin A P Q a) (j) : Fills A P Q a j :=
  fun i _ => ha.slot_eq h i _

omit h [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem Fills.seq {j} (ha : Fills A P Q a j) (hb : Fills A Q R b j) :
    Fills A P R (a ≫ₖ b) j := by
  intro i f
  rw [Cut.image_seq,ha,hb]

namespace Epic

variable [A.DetectionLaws] (ha : Epic A P Q a)
include ha

theorem arrow_factor (hb : Arrow A P R b) (ker : a.ker ≤ b.ker)
    (g : {j | Fills A P Q a j}.Infinite) :
    Arrow A Q R (a.rev ≫ₖ b) := by
  refine arrow_test h (h.detects g) (ha.epic.factor_hom hb.hom ker) ?_
  rintro i _ ⟨j,hj,f,rfl⟩
  change Fills .. at hj
  rw [← hj, ← Cut.image_seq, ha.epic.seq_factor hb.rel ker]
  exact hb.slot ..

theorem epic_factor (hb : Epic A P R b) (ker : a.ker ≤ b.ker)
    (g : {j | Fills A P Q a j}.Infinite) :
    Epic A Q R (a.rev ≫ₖ b) :=
  ⟨ha.arrow_factor h hb.toArrow ker g,(ha.epic.factor_epic hb.epic ker).ran⟩

theorem twin_factor (hb : Epic A P R b) (ker : a.ker ≤ b.ker)
    (g : {j | Fills A P Q a j}.Infinite) (e : Q.w = R.w) :
    Twin A Q R (a.rev ≫ₖ b) :=
  (ha.epic_factor h hb ker g).twin h e

theorem fills_of (hb : Epic A P R b) (ker : a.ker ≤ b.ker)
    (g : {j | Fills A P Q a j}.Infinite) (e : Q.w = R.w)
    {j} (hj : Fills A P Q a j) : Fills A P R b j := by
  rw [← ha.epic.seq_factor hb.rel ker]
  exact hj.seq ((ha.twin_factor h hb ker g e).fills h j)

end Epic

end OAI.NumberTheory.Langlands.BlochKato.Square
