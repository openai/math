module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Spar.SparAnvil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SectionTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Binary synthesis by saturation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Spar
open _root_.Filter Forge BlochKato.Square
variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q : Post G ι} {F : Packets G ι}

lemma axis {T : Set (MP G ι)} (h : A.Seams) (d : A.Detects T)
    {a : Cut S} (ha : a.Hom (P.box A) (Q.box A)) (i)
    (slot : ∀ X ∈ T, a.image (P.slot A i X) ≤ Q.slot A i X)
    (X) : a.image (P.slot A i X) ≤ Q.slot A i X := by
  have sep (R : Post G ι) : Apart (R.get i) (A.obj (R.get (!i))) :=
    h.mobile.apart_obj (Chart.apart_iff.mpr (R.wire_ne _))
  rw [P.box_eq A i,Q.box_eq A i] at ha
  exact d.passive (A.bare_obj _) (A.bare_obj _) (sep P) (sep Q) ha slot X

variable [T2Space G] [SecondCountableTopology G] [Infinite ι] [ZoomGeometry] [Zoom] [Replay S 2]

namespace Cross
open scoped Pointwise

variable {c : Cross A P Q F} {a : Cut (zoom S 2)} {f : Profile G}
variable (e : c.Effect f a) (l : PlayFilter S)
include e

lemma Effect.replayKill :
    ∀ᶠ z in l.f, ∀ b, z.ReRel c.L c.R a b → A.tri P.h P.v f ≤ b.ker := by
  refine tri_induction A P f (r := fun x =>
    ∀ᶠ z in l.f, ∀ b, z.ReRel c.L c.R a b → x ≤ b.ker) ?_
    (fun _ _ s t => (s.and t).mono fun _ h b r => sup_le (h.1 b r) (h.2 b r))
    (.of_forall fun _ _ r => r.rel'.has_ker.1) ?_
  · rw [← isSeqClosed_iff_isClosed]
    intro _ _ h t
    exact (eventually_countable_forall.mpr h).mono fun _ g b r =>
      le_of_tendsto' t (fun n => g n b r)
  intro i s t ht
  have h := c.toSeams
  have d : Apart c.L.r (A.tile P.h P.v i s t) := by
    rw [Slots.tile,rect h]
    exact Q.wires_apart.mpr ((c.d.slotP h _ _).infK (c.d.slotP h _ _))
  exact (l.ev_payload c.L (A.has_tile ..) d).mono fun _ g _ r =>
    (g.le_iff r.ker).mp (e.kill i ht)

lemma Effect.replaySlot (i) :
    ∀ᶠ z in l.f, ∀ b, z.ReRel c.L c.R a b →
      ∀ X, b.image (P.slot A i X) ≤ (P.cut F).slot A i X := by
  obtain ⟨T,t,u,-⟩ := c.smallTests Set.infinite_univ zero_lt_one
  have h := c.toSeams
  filter_upwards [(eventually_countable_ball u).mpr fun X _ =>
    (l.ev_payload c.L (P.has_slot h i X) (Q.wires_apart.mpr (c.d.slotP h i X))).and
    (l.ev_payload c.R ((P.cut F).has_slot h i X) (Q.wires_apart.mpr (c.d'.slotP h i X)))]
    with z g b r
  exact axis h t (r.epic e.epic).hom i fun X m =>
    ((r.image (g X m).1).le_iff (g X m).2).mp (e.slot i X)

end Cross

open BlochKato.Section

theorem kill (h : A.Stations) (P : Post G ι) (F : Packets G ι) (f)
    (hp : (P.cut F).Pos)
    (lt : A.number f (weight F false) (weight F true) <
      weight F false * weight F true) :
    ∃ a, A.BiHorizontal P.h P.v (P.cut F).h (P.cut F).v a ∧
      a.ran = ((P.cut F).box A).hi ∧ A.tri P.h P.v f ≤ a.ker := by
  obtain ⟨Q,w,d⟩ := Post.exists_apart G ι (weight F) P.supported
  have n i : 0 ≤ Q.w i := by rw [w]; exact (F i).mass_nonneg
  rw [← w] at lt
  have pos := (h.market.nonneg ..).trans_lt lt
  have hq : Q.Pos := by
    rintro (_|_)
    · exact pos_of_mul_pos_left pos (n _)
    · exact pos_of_mul_pos_right pos (n _)
  have small : A.tri Q.h Q.v f ≠ (Q.box A).hi := by
    intro eq
    have z : (Q.box A).size (A.tri Q.h Q.v f) = A.number f (Q.w false) (Q.w true) :=
      h.size Q.ne f
    rw [eq,Ivl.size_hi,Q.rk_box h.toSeams,vol,max_eq_left (n _),max_eq_left (n _)] at z
    exact lt.ne' z
  have c : Cross A P Q F := ⟨h,d,w.symm,hq,hp⟩
  obtain ⟨a,e⟩ := c.shoot f small
  let l := h.sat.play
  obtain ⟨z,⟨b,r⟩,k,s⟩ := ((l.ev_replay c.L c.R e.epic.hom.rel).and
    ((e.replayKill l).and (eventually_all.mpr (e.replaySlot l)))).exists
  have ep := r.epic e.epic
  exact ⟨b,⟨ep.hom,s false b r,s true b r⟩,ep.ran,k b r⟩

theorem sectionLaws (stations : A.Scene → A.Stations) : A.SectionLaws where
  exists_section h P Q d f X Y x y lt := by
    refine kill (stations h) (.pair P Q d) (fun i => if i then Y else X) f ?_ lt
    rw [Post.Pos,Post.w_cut]
    exact Bool.forall_bool.mpr ⟨sub_pos.mpr x,sub_pos.mpr y⟩

end Spar
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
