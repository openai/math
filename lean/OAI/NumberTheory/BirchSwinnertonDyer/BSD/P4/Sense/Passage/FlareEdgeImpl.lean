module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Cargo

/-! # Transporting periods via the scalar compatibility -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Common.Hodge _root_.CategoryTheory CategoryTheory Limits

variable {I : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p I)
variable {ps : List (Cut (STw p I))} {D N : ℕ}

namespace Passage
variable {S} (q : Passage I) (bg : Option (Wrd I))
variable {v : (q.cross.job p).X.DC} {u r : q.cross.ι → Mist p}

lemma skew_fixed {ws} (c : S.Channel q.cross.x q.cross.y q.E ws)
    (mx : S.Flood (shallow ws) q.cross.x D)
    (h : q.E.val.Horizon p D N) (hv : Cris.phi (Common.Hodge.base p) _ v = v)
    (hu : (q.cross.job p).X.Shines q.cx D v u)
    (hr : (q.cross.job p).X.Shines q.cy N v r)
    (i) : q.skew u r c i = 0 := by
  have sync : Set.univ ⊆ (q.cross.job p).X.sync q.E v v :=
    (MatRep.sync_of_fixed hv).ge
  exact sub_eq_zero.mpr (((c.rides (q.walkable p)).shines mx.pond h .univ sync hu hr).all i)

lemma fixed
    (hk : S.Killed ps (LegTwist.edgeCut q.cross.x q.cross.y q.E))
    (mx : S.Flood ps q.cross.x D) (my : S.Moored ps q.cross.y)
    (h : q.E.val.Horizon p D N) (hv : Cris.phi (Common.Hodge.base p) _ v = v)
    (hu : (q.cross.job p).X.Shines q.cx D v u)
    (hr : (q.cross.job p).X.Shines q.cy N v r) :
    ((q.op bg).eval S ps).prepend
      (S.puff _ bg q.cross.unaryX my (Brume.ofMist p ∘ r)) =
    (Sat.ofNat (S.puff _ bg q.cross.unaryY mx.moored (Brume.ofMist p ∘ u))).relax
      (q.cost_nonneg bg p) := by
  have w := q.walkable p
  have c := S.channel_race w.ne w.compact List.mem_cons_self D
  have z := q.keeps_column bg u r c (S.clearView_race w.ne w.compact List.mem_cons_self D)
    (S.restr_self _) (S.restr_race hk mx) 1 (by
      intros i s t st B σ _
      rw [q.skew_fixed c (S.flood_race _ _ _ _ _) h hv hu hr,one_smul,Sat.zero_app,zero_comp])
  rwa [KeepsColumn,one_smul,one_smul] at z

end Passage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
