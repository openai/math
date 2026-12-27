module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Builder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Caps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCalc

/-! Forest bounds including legs, for every sensor. -/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open LegTwist

variable (x : Wrd I)

/-- Slice-by-slice frame. -/
theorem sliceFrame :
    SliceFrame (RΓ (S.X x)) (x.bias Letter.hi) (-x.bias Letter.lo) FrameRule :=
  S.frame x

private theorem acyclic_of_apart (i : I) (l : Cut Leg)
    {r q : Cut (RefinedPole p)} (ha : apart r.val q.val)
    (hk : QSlot.Killed (QSlot (S.X x) [legCut i l]) (pinCut i r)) :
    SlotAcyclic (RΓ (S.X x)) [legCut i l, pinCut i q] := by
  have hr : QSlot.Regular (S.X x) [legCut i l] :=
    QSlot.regular_singleton.mpr (S.reg_leg x i l)
  have hcr : SlotAcyclic (RΓ (S.X x)) [pinCut i r,pinCut i q] :=
    (S.sliceFrame x).sliced.cr i ha
  have hx := (S.isPMat x).toIsSheaf
  exact ((hx.iso_qslot_iff hr).mp
    ((hr.crt hx hcr).1.iso_of_killed_left hk)).subperm (List.Perm.swap ..).subperm

private theorem killed_leg_here (i : I) (l : Cut Leg) :
    ∃ r : Cut (Duration p), S.Killed [legCut i l] (STw.dur i r) := by
  obtain ⟨k,h⟩ := S.moored_leg i l
  exact ⟨_, h.killed⟩

/-- A leg and a coprime-place pin are disjoint. -/
theorem acyclic_leg_away (i : I) (l : Cut Leg)
    {q : Cut (RefinedPole p)} (hq : q.val.here = 0) :
    SlotAcyclic (RΓ (S.X x)) [legCut i l, pinCut i q] := by
  obtain ⟨r,hk⟩ := S.killed_leg_here i l
  exact S.acyclic_of_apart x i l
    (r := ⟨RefinedPole.ofDuration r, map_nonneg _ r.2⟩)
    (by rw [RefinedPole.apart_ofDuration_left, hq]
        exact Apart.symm (Apart.zero_left _))
    (hk x)

theorem adjustable : Adjustable (RΓ (S.X x)) := by
  intro i l d
  obtain ⟨r,hk⟩ := S.killed_leg_here i l
  let r' : Cut (RefinedPole p) := ⟨RefinedPole.ofDuration r, map_nonneg _ r.2⟩
  obtain ⟨b,hb,hdb⟩ := exists_ge_ge 0 d
  obtain ⟨q,hq,ha,h⟩ := PoleSite.fresh r'.2 hb
  exact ⟨⟨q,hq⟩,hdb.trans h.ge,S.acyclic_of_apart x i l ha (hk x)⟩

theorem flex :
    Flex (RΓ (S.X x)) true (fun s => s.val.Capped) (x.bias Letter.hi) (-x.bias Letter.lo) :=
  ((S.sliceFrame x).flex Pays.seam).upgrade (S.adjustable x)

theorem flexEdge :
    Flex (RΓ (S.X x)) true (fun s => edge s.val) (x.bias Letter.hi) (-x.bias Letter.lo) :=
  (S.flex x).downgrade le_rfl (fun _ => Seam.Capped.of_edge)

/-- All individual cuts are regular. -/
theorem reg (d : Cut (STw p I)) :
    QSlot.Reg (S.X x) d := by
  let := Fintype.ofFinite I
  let l (i : I) : Cut (STw p I) :=
    legCut i ⟨d.val.leg i, d.2.2 i⟩
  let r : Cut (SBase p I) := ⟨d.val.twist,d.2.1⟩
  have he : d = plainCut r + ∑ i, l i := by
    let f : Cut (STw p I) →+ STw p I := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
    apply Subtype.ext
    change d.val = f (plainCut r + ∑ i, l i)
    rw [map_add, map_sum]
    change d.val = plain d.val.twist + ∑ i, oneLeg i (d.val.leg i)
    apply LegTwist.ext
    · simp
    · funext i; simp
      rw [Fintype.sum_eq_single i, ite_eq_left rfl]
      intro _ h; rw [ite_eq_right (Ne.symm h)]
  rw [he]
  refine ((S.sliceFrame x).reg_plain (S.isPMat x).toIsSheaf r).add ?_
  exact Finset.sum_induction l (QSlot.Reg _) (fun _ _ => QSlot.Reg.add)
    (QSlot.reg_zero _) (fun _ _ => S.reg_leg x _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
