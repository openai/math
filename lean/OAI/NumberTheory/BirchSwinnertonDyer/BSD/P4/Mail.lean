module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ViewerStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SendsTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Refinements at sensor sections

`Sense.Step.mail`: `Step.sec` allowing equal words as endpoints.
We track it through boxes and identify arithmetic restriction at
the viewer for every elementary refinement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 _root_.CategoryTheory CategoryTheory SharedCat

namespace Sense.Step

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
    [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps qs rs : List (Cut (STw p I))} {a b c : STw p I} {x y z : Wrd I}

/-- Movement on sections (cast-friendly version of `sec`). -/
abbrev mail (h : S.Step ps a qs b) (e : x = y) :
    S.sec x ps a ⟶ S.sec y qs b :=
  Eq.rec (motive := fun y _ => S.sec x ps a ⟶ S.sec y qs b) (h.sec x) e

lemma mail_rfl (h : S.Step ps a qs b) (e : x = x) :
    h.mail e = h.sec x := rfl

@[reassoc]
lemma mail_comp (h : S.Step ps a qs b) (k : S.Step qs b rs c) (e : x = y) (e' : y = z) :
    h.mail e ≫ k.mail e' = (h.trans k).mail (e.trans e') := by
  subst y z
  exact h.sec_comp x k

end Sense.Step

namespace WX.Box

variable {C : Context} {W : WX C} {x y z : W.Box}
    (s : W.Probe)

/-- The sensor movement predicate for two boxes. -/
abbrev Towards (s : W.Probe) (x y : W.Box) :=
  s.sense.Step (s.cuts W.dial x.ps) (s.tw W.dial x.d)
    (s.cuts W.dial y.ps) (s.tw W.dial y.d)

lemma Refines.towards (h : x.Refines y) :
    Towards s x y := by
  refine s.sense.step ((s.tw W.dial).monotone h.d) ?_
  intro p hp
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,qm,e⟩ := h.ps p pm
  apply (s.sense.killed (List.mem_map_of_mem qm)).mono
  have le : (q : W.T) ≤ p + (y.d - x.d) :=
    (le_sub_comm.mp e).trans_eq (by abel)
  change ((s.tw W.dial).cut q).val ≤
    ((s.tw W.dial).cut p).val + (s.tw W.dial y.d - s.tw W.dial x.d)
  rw [TMap.coe_cut,TMap.coe_cut,TMap.sub_apply,← map_add]
  exact (s.tw W.dial).lin.monotone' le

/-- Sensor arrow of a refinement. -/
abbrev Refines.mail (h : x.Refines y) : x.xs s ⟶ y.xs s :=
  (h.towards s).mail (congrFun h.w s.i)

lemma tracks_mail (hx : x.Solid) (hy : y.Solid)
    (h : x.Sends y) (k : Towards s x y) :
    Tracks s hx hy h.hom (k.mail (congrFun h.w s.i)) := by
  obtain ⟨⟨w,qs⟩,b⟩ := y
  have e : x.w = w := h.w
  subst w
  have r := Txn.rel_qslot_move (s.rays_tw W.dial)
    (hy.scan.pmSense s).toIsWeak (W.scan hx.valid).pm.conc_high hx.reg
    (hx.natRel_π s) (hy.natRel_π s) h.step.move (k _).move (by rw [TMap.sub_apply])
  exact tracks_Sat s hx hy r (add_sub_cancel ..).le

lemma Refines.tracks (h : x.Refines y) (hx : x.Solid) (hy : y.Solid) :
    Tracks s hx hy h.hom (h.mail s) :=
  tracks_mail s hx hy h.sends (h.towards s)

namespace Film

variable {X Y : Dress C} (a : x.Film s.i X) (b : y.Film s.i Y)

/-- Viewer restriction formula. -/
lemma peer_mail (h : x.Refines y) :
    (a.chart s).peer (b.chart s) (h.mail s) = s.raw.map (X.res Y) := by
  rw [peer_send s a b (h.tracks s _ _), a.sees.send_res b.sees h]

lemma peer_mail_works (h : x.Sends y) (k : Towards s x y)
    (e : (PlayG.res C (.clear _)).Works X.cell Y.cell) :
    (a.chart s).peer (b.chart s) (k.mail (congrFun h.w s.i)) =
      s.raw.map (X.res Y) := by
  rw [peer_send s a b (tracks_mail s _ _ h k), a.sees.send_res_of_works b.sees h e]

end Film
end WX.Box

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
