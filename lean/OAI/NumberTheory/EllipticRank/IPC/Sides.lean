module

public import OAI.NumberTheory.EllipticRank.IPC.Through

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

open Stage
namespace Cut
variable {C : D.Cut} {T : D.Stage} {a : D.Box}

/-- Compatible expansion: with supply avoiding props. -/
def Side (C : D.Cut) (T U : D.Stage) : Prop :=
  ∃ a, Supply (C.post T).τ.roots a ∧ U = T.plus a

lemma Side.refl : C.Side T T := ⟨∅,.empty,T.plus_empty.symm⟩

lemma supply (s : Supply (C.post T).τ.roots a) : Supply T.τ.roots a :=
  s.mono (C.roots T)

lemma foyer_plus (C : D.Cut) (T : D.Stage) (a : D.Box) :
    C.foyer (T.plus a) = (C.foyer T).enlarge (sites a) := (C.larger ..).symm

namespace Feasible
variable (h : C.Feasible T) (g : T.Safe) (s : Supply (C.post T).τ.roots a)

include h s

lemma plus : C.Feasible (T.plus a) := by
  have e : (C.foyer T).Extends (C.foyer (T.plus a)) := by
    rw [foyer_plus]; exact extends_left ..
  refine ⟨h.take.trans Finset.subset_union_left, ?_, h.owned, h.typed, h.sites.trans e.1,
    h.larger_dis s.dis,h.ht,h.out.persist e,h.recover.persist e⟩
  intro x m y n
  rcases Finset.mem_union.mp m with i | i
  · exact h.sep _ i _ n
  exact fun l => (s.fresh _ i).free (l ▸ h.owned y n)

include g

lemma apart_more : Disjoint C.take a := (g.dis (supply s)).mono_left h.take

lemma hold_more : C.hold (T.plus a) = C.hold T + tray a := by
  rw [hold,hold,T.base_shift (g.dis (supply s)) (h.apart_more g s),add_right_comm]

lemma tape_more : C.tape (T.plus a) = C.tape T + tray a := by
  rw [tape,tape,h.hold_more g s,add_assoc]

lemma keep_more : C.keep (T.plus a) = C.keep T ∪ a := by
  ext x
  simp [keep, box_plus]
  have k : x ∈ a → x ∉ C.take := fun m => Finset.disjoint_right.mp (h.apart_more g s) m
  tauto

lemma post_more (R : D.Ready) : C.post (T.plus a) = (C.post T).plus a := by
  refine Stage.ext ?_ ?_ rfl
  · change (C.foyer (T.plus a)).step _ _ = _
    rw [foyer_plus,h.hold_more g s]
    exact Supply.step (τ := C.foyer T) R s (h.ready g) (by rw [order_eq]; exact C.y T)
  · simp only [box_plus,post,h.keep_more g s]
    ac_rfl

end Feasible

namespace Side
variable {U : D.Stage}

lemma opens (o : C.Side T U) : T.Opens U := by
  obtain ⟨_,s,rfl⟩ := o; exact T.opens (supply s)

lemma feasible (o : C.Side T U) (h : C.Feasible T) : C.Feasible U := by
  obtain ⟨_,s,rfl⟩ := o; exact h.plus s

lemma post (o : C.Side T U) (R : D.Ready) (h : C.Feasible T) (g : T.Safe) :
    (C.post T).Opens (C.post U) := by
  obtain ⟨_,s,rfl⟩ := o; exact ⟨_, s, h.post_more g s R⟩

lemma charge (o : C.Side T U) (R : D.Ready) (h : C.Feasible T) (g : T.Safe) :
    C.charge U = C.charge T := by
  obtain ⟨_,s,rfl⟩ := o
  rw [Cut.charge,Cut.charge,foyer_plus,h.tape_more g s]
  exact Supply.p (τ := C.foyer T) R s (h.good g) (C.y T)

end Side
end Cut
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
