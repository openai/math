module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GuardKill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GuardSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TailCosts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TestZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.DecayLemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Transfer of guards by seam truncation

For seam + unary, we have literal guard transfer for edge + unary,
and comparison cones of total length tending to zero. The guard
therefore already works at the noncompact seam.

`killed_of_rank`: to test length for faithfulness we can use high
twists. Cohomology degree 0 there, by regularity, is sections
on the slot; both it and the shifted one are represented, so rank
detects zero map there. Thus the guard-action on the sheaf itself
is zero, recovering vanishing in every Koszul cohomology too.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Sense
open SharedCat P2 P3 Selvage
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

variable {i j : I} (hij : i ≠ j) {r : Cut (RefinedPole p)}
variable (x : Wrd I) (l : I → Leg)
variable {g : Cut (SBase p I)}

private lemma killed_of_rank {ps}
    (h : QSlot.Regular (S.slice x l) ps)
    (z : ∀ d n, S.len.rk ((cohom (KSlot (RΓ (S.slice x l)) ps) n).map
      (homOfLE (le_add_of_nonneg_right g.2 : d ≤ d + g.val))) = 0) :
    QSlot.Killed (QSlot (S.slice x l) ps) g := by
  let Y := QSlot (S.slice x l) ps
  have hp := (S.slice_pMat x l).qslot h
  have e : cohom (KSlot (RΓ (S.slice x l)) ps) 0 ≅ Γ Y :=
    h.slot_rel.homologyIso 0 ≪≫ ΓzeroIso _
  have k : (Sat.id Y).relax g.2 = 0 := by
    refine S.zero_of_rk hp hp fun d => ?_
    have hd := z d 0
    rw [rank_map_iso S.len e] at hd
    exact hd
  intro d
  exact congrArg (fun f => Sat.app f (d - g.val) d (sub_add_cancel ..).le) k

include hij

/-- Even if we just know scalar annihilation for all edge subcuts. -/
public lemma kill_of_edge (s : Cut Seam)
    (h : ∀ t : Cut Seam, t ≤ s → edge t.val →
      QSlot.Killed (QSlot S.mat [seamCut i j t, unaryCut i r]) g) :
    QSlot.Killed (QSlot (S.slice x l) [seamCut i j s, unaryCut i r]) g := by
  have reg (a : Cut Seam) :=
    S.slice_regular x l
      (S.mat_frame.regular_contact S.mat_pMat.toIsSheaf (.seam hij a r))
  refine S.killed_of_rank x l (reg s) fun d n => ?_
  refine (S.seam_decay x l (i := i) (j := j) s).seam_rank (fun t => ?_)
  exact ((S.sheaf_slice x l).killed_qslot_iff (reg (core s t))).mp
    (S.edge_kill x l hij (core_compact s t) (h _ (core_le s t) (core_compact s t))) d n

public lemma transfers_seam {s : Cut Seam} :
    S.Transfers [seamCut i j s, unaryCut i r] := by
  intro x l g h
  refine S.kill_of_edge hij x l s fun t ht _ => h.res ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact (QSlot.killed _ List.mem_cons_self).mono (Twist.pair_mono i j ht)
  · exact QSlot.killed _ (by simp)

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
