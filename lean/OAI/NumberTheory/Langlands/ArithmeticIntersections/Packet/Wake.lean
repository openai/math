module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Flank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Pier
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Coast.Sounding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn

/-!
# Edge inequality at a single width index
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

private lemma increment {S : Space} {a b t p y : Cut S} (D : Cut S)
    (ab : a ≤ b) (tb : t ≤ b) (ay : a ≤ y) (py : p ≤ y) :
    t.gap y ≤ t.gap (D ⊔ a) + ((D ⊓ b).gap p - (D ⊓ a).gap p) := by
  refine (Cut.gap_triangle t (b ⊓ (D ⊔ a)) y).trans (add_le_add ?_ ?_)
  · rw [Cut.gap_def, ← inf_assoc, inf_of_le_left tb, ← Cut.gap_def]
  rw [← inf_sup_assoc_of_le _ ab,inf_comm b,Cut.gap_eq,sup_assoc,sup_of_le_right ay,
    ← Cut.gap_eq]
  have r : D ⊓ a ⊔ p ≤ y := sup_le (inf_le_right.trans ay) py
  refine (Cut.gap_anti_right r _).trans ?_
  rw [Cut.gap_eq,Cut.gap_eq,Cut.gap_eq,← sup_assoc,
    sup_of_le_left (inf_le_inf_left D ab)]
  linarith

namespace Slots

open TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y : MP G ι} {x y : Cut S}
variable {C H : MP G ι}

namespace Coast

open Langlands

variable (c : A.Coast P Q z) (t : Ticket Q)

lemma wake (i : ZIdx)
    (f : A.Flank P x X C (c.land t))
    (g : A.Flank Q y Y H (t.trim i))
    (small : H.mass ≤ zMass i)
    {tax : ℝ}
    (access : (A.rect (P.cut X) (Q.cut Y) C H).gap
      (c.D i ⊔ (A.box (P.cut X) (Q.cut Y)).lo) ≤ tax * C.mass) :
    (A.filled P x (X+C) - A.filled P x X) * (A.voids Q y (Y+H) - A.voids Q y Y) ≤
      (c.residue t x y i (X+C) Y - c.residue t x y i X Y)
      + (tax + (zMass i - H.mass)) * C.mass := by
  have sill : (A.box (P.cut (X+C)) (Q.cut Y)).lo =
      f.box.cyl g.box f.cell := by
    rw [← Chart.cut_cut,box,← f.m.slotIn_eq]
  have a : c.path t x y i ≤ f.both g := by
    rw [path,c.hold_eq t g.has]
    exact f.roof g
  have b : (f.test g).gap (f.both g) ≤ tax * C.mass +
      ((A.lost P Q (c.D i) (X+C) Y).gap (c.path t x y i) -
      (A.lost P Q (c.D i) X Y).gap (c.path t x y i)) := by
    refine (increment (c.D i) ?_ ?_ (f.floor g) a).trans (add_le_add_left access _)
    · rw [sill]
      exact (f.cell_has.cyl _).1
    rw [sill]
    exact Ivl.rect_mono _ _ le_rfl g.cell_has.2
  rw [f.toll g (Ne.symm c.p.sep)] at b
  have bound : A.voids P x (X+C) - A.voids P x X ≤ C.mass :=
    (le_add_of_nonneg_left f.wet_has.size_nonneg).trans_eq f.split
  have err := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr small)
  unfold voids at *
  rw [residue,residue]
  linarith only [b,err]

end Coast
variable [LinearOrder ι]
namespace Pier
variable (c : A.Pier P Q z) (j : ι)

lemma access : ∀ᶠ i in thinU.f,
    ∀ X Y : Profile G, ∀ s t : Strip G, Test (c.f i) s t →
    ∀ g : Profile G, g ≤ s.profile →
      let U := P.cut (Finsupp.single j X)
      let V := Q.cut (Finsupp.single j Y)
      (A.rect U V (.single j g) (.single j t.profile)).gap
        (c.D i ⊔ (A.box U V).lo) ≤ c.ballot.tax i * g.mass := by
  filter_upwards [c.ballot.access,c.ballot.escape.eventually (eventually_le_atBot j)]
    with i h σ X Y s t test g hg
  dsimp only
  rw [c.draw, ← c.p.mds.draw_cut c.p.mobile c.p.sep]
  · exact h _ _ j s t test g hg
  intro v hv
  have e := ((c.ballot.early i v hv).trans_le σ).ne
  simp [e.symm]

end Pier
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
