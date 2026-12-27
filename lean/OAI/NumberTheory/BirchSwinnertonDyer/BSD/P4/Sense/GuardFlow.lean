module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Entails
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GuardTail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slot

/-!
# Transporting guards

We have already transported cohomological bounds and regularity,
via the mod-p flag. To keep **literal** annihilation by a given
shift on a quotient slot, work at the original level, detecting
jointly by étale coordinates and by window coordinates.
See GuardKill (anchors), GuardSplit (p-part and away part),
GuardTail (noncompact seam via comparison).
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

variable {ps : List (Cut (SBase p I))} {g : Cut (SBase p I)}
variable (x : Wrd I) (l : I → Leg)

omit [Finite I] [LinearOrder I] in
private lemma plain_inc {D : Type*} [Category* D] (P : MorphismProperty D)
    (F : STw p I ⥤ D)
    (h : ∀ l d, P (QSlot.inc ((LegTwist.slice l).functor ⋙ F) g d)) (d) :
    P (QSlot.inc F (STw.plainCut g) d) := by
  have hz (y) (he : LegTwist.slice d.leg (d.twist-g.val) = y) (f : y ⟶ d) : P (F.map f) := by
    subst y
    exact h _ _
  exact hz _ ((LegTwist.slice d.leg).sub d.twist g.val) _

theorem full_reg (hp : QSlot.Regular S.mat ps) (hg : QSlot.Reg (QSlot S.mat ps) g) :
    QSlot.Reg (S.slot x (ps.map STw.plainCut)) (STw.plainCut g) :=
  plain_inc (fun _ _ f => Mono f) _ (fun l =>
    (S.slice_reg x l hp hg).of_iso (QSlot.reindex (S.X x) ps (LegTwist.slice l)))

theorem Transfers.full {S : Sense R p I} (h : S.Transfers ps)
    (hg : QSlot.Killed (QSlot S.mat ps) g) :
    S.Killed (ps.map STw.plainCut) (STw.plainCut g) :=
  fun x => plain_inc (fun _ _ f => f = 0) _ (fun l =>
    (h x l hg).of_iso (QSlot.reindex (S.X x) ps (LegTwist.slice l)))


theorem full_regular (hp : QSlot.Regular S.mat ps) :
    QSlot.Regular (S.X x) (ps.map STw.plainCut) := by
  intro a bs hab
  let f : Cut (STw p I) → Cut (SBase p I) := fun c => ⟨c.val.twist,c.2.1⟩
  have e : ((a::bs).map f).map STw.plainCut = a::bs := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id ..)
    intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (hab.subset hc)
    rfl
  obtain ⟨g,qs,_,rfl,rfl⟩ := List.map_eq_cons_iff.mp e
  have h : (g::qs).Subperm ps :=
    (List.map_subperm_map_iff (f := STw.plainCut) (fun _ _ h => congrArg f h)).mp hab
  exact S.full_reg x (hp.subperm (List.subperm_cons_self.trans h)) (hp g qs h)


theorem frame_of_transfers {G : Rules (SBase p I)}
    (h : IsFrame 0 0 G (RΓ S.mat))
    (hs : ∀ {a b g}, G a b g → S.Transfers [a,b]) :
    IsFrame (x.bias Letter.hi l) (-x.bias Letter.lo l) G
      (RΓ (S.slice x l)) where
  toInertia := S.slice_inertia x l
  cr := S.slice_cr x l
  single t := S.slice_expected x l (h.single t)
  contact t := S.slice_expected x l (h.contact t)
  pair t := S.slice_expected x l (h.pair t)
  guard t := by
    have hp := h.regular_pair S.mat_pMat.toIsSheaf t
    have hk := S.mat_pMat.toIsSheaf.killed_qslot hp (h.guard t)
    exact ((S.sheaf_slice x l).killed_qslot_iff (S.slice_regular x l hp)).mp
      (hs t x l hk)


variable {a b : Cut (SBase p I)}

theorem transfers_rule (t : FrameRule a b g) : S.Transfers [a,b] := by
  have hp := S.mat_frame.regular_pair S.mat_pMat.toIsSheaf t
  have hg := S.mat_frame.killed_pair S.mat_pMat.toIsSheaf t
  cases t with
  | costPin hij | side hij => exact S.transfers_seam hij
  | covers hij =>
    exact S.transfers_pair hp hij (QSlot.killed _ List.mem_cons_self)
      (QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | triangle ij ik jk hs ht =>
    refine S.transfers_window hp (fun i => .inl ?_)
    exact S.mat_pMat.toIsSheaf.reg_qslot hp
      (S.mat_frame.forest .edgeFrame (.path_mark ij ik jk hs ht
        (ForestSite.rev_edge (RefinedPole p) ℝ hs)
        (ForestSite.rev_edge (RefinedPole p) ℝ ht) i (winPole p))).nonneg
  | @costEdges i j n s t _ hs ht ha =>
    have hs' : edge (revCut s).val := ForestSite.rev_edge (RefinedPole p) ℝ hs
    have ht' : edge (revCut t).val := ForestSite.rev_edge (RefinedPole p) ℝ ht
    have ha' : apart (revCut s).val (revCut t).val := SeamSite.apart_rev ha
    obtain ⟨_,c⟩ := ForestSite.costs (P := RefinedPole p) ℝ hs' ht' ha'
    have g := S.mat_frame.killed_pair S.mat_pMat.toIsSheaf
      (.costEdges n.symm hs' ht' ha' c)
    rw [seamCut_rev,seamCut_rev] at g
    exact S.transfers_pair hp n g hg

theorem frame_slice :
    IsFrame (x.bias Letter.hi l) (-x.bias Letter.lo l) FrameRule
      (RΓ (S.slice x l)) :=
  S.frame_of_transfers x l S.mat_frame (fun t => S.transfers_rule t)


theorem frame_bonus_slice {J : Bonus (RefinedPole p) Seam}
    (h : IsFrame 0 0 J.Rule (RΓ S.mat)) :
    IsFrame (x.bias Letter.hi l) (-x.bias Letter.lo l) J.Rule
      (RΓ (S.slice x l)) := by
  apply S.frame_of_transfers x l h
  intro a b g t
  have hp := h.regular_pair S.mat_pMat.toIsSheaf t
  have ha := QSlot.killed (ps := [a,b]) S.mat List.mem_cons_self
  have hb := QSlot.killed (ps := [a,b]) S.mat (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases t with t|t
  · exact S.transfers_rule t
  · cases t with
    | covers hij => exact S.transfers_pair hp hij ha hb
    | side hij => exact S.transfers_seam hij

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
