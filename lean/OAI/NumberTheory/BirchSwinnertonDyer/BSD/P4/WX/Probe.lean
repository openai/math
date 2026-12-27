module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Transfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat

variable {C : Context} (W : WX C)

abbrev dial : Dial W.b W.I W.T := Dial.leg W.b W.I

abbrev Probe := Sonde C.R W.b W.B

variable {W} {V U : WX C}

namespace Step
variable (s : W.Step V) (t : V.Probe)

/-- Source probe. -/
abbrev probe : W.Probe := t.atIndex (s.r t.i)

@[simp] lemma probe_i : (s.probe t).i = s.r t.i := rfl
@[simp] lemma probe_p : (s.probe t).p = t.p := rfl
@[simp] lemma probe_n : (s.probe t).n = t.n := rfl

theorem probe_refl : (refl V).probe t = t := rfl
theorem probe_trans (s' : V.Step U) (t : U.Probe) :
    (s.trans s').probe t = s.probe (s'.probe t) := rfl

theorem probe_sub : (s.probe t).sense.B.Sub s.e t.sense.B :=
  (s.sub _).map phy

abbrev probeTM : TMap (STw t.p W.I) (STw t.p V.I) := LegTwist.inflateTMap t.sense.ref s.e

theorem tw_tm (d : W.T) :
    t.tw V.dial (s.tm d) = s.probeTM t ((s.probe t).tw W.dial d) := by
  simp only [Sonde.tw_apply, dial, Dial.leg_eval, tm_eval, STw.ofTT_inflate]
  rfl

theorem tm_tw :
    s.tm.trans (t.tw V.dial) = ((s.probe t).tw W.dial).trans (s.probeTM t) :=
  TMap.ext (s.tw_tm t)

theorem tw_lin_tm (d : W.T) :
    (t.tw V.dial).lin (s.tm.lin d) = (s.probeTM t).lin (((s.probe t).tw W.dial).lin d) := by
  rw [← TMap.trans_lin, tm_tw, TMap.trans_lin]

theorem tw_cut_tm (p : Cut W.T) :
    (t.tw V.dial).cut (s.tm.cut p) = (s.probeTM t).cut (((s.probe t).tw W.dial).cut p) := by
  rw [← TMap.trans_cut, tm_tw, TMap.trans_cut]

theorem cuts_tm (ps : List (Cut W.T)) :
    t.cuts V.dial (ps.map s.tm.cut) = ((s.probe t).cuts W.dial ps).map (s.probeTM t).cut := by
  simp only [Sonde.cuts,List.map_map,Function.comp_def,tw_cut_tm]

theorem MatchTray.probe_ps {s : W.Step V} {x : W.Tray} {y : V.Tray} (h : s.MatchTray x y) :
    (((s.probe t).cuts W.dial x.ps).map (s.probeTM t).cut).Perm (t.cuts V.dial y.ps) := by
  rw [← cuts_tm]
  exact h.ps.map _

end Step

namespace Limb

variable (L M : V.Limb) (t : V.Probe)

abbrev probe := L.step.probe t

abbrev probeJoin : TMap₂ (STw t.p L.I) (STw t.p M.I) (STw t.p V.I) :=
  LegTwist.joinMap t.sense.ref L.e M.e
theorem tw_boxplus (d e : V.T) :
    t.tw V.dial (d.boxplus V.ref e) = (t.tw V.dial d).boxplus t.sense.ref (t.tw V.dial e) := by
  simp only [Sonde.tw_apply,dial,Dial.leg_eval,LegTwist.eval_boxplus,STw.ofTT_boxplus]
  rfl

theorem tw_joinMap (d : L.wx.T) (e : M.wx.T) :
    t.tw V.dial (L.joinMap M d e) =
      L.probeJoin M t ((L.probe t).tw L.wx.dial d) ((M.probe t).tw M.wx.dial e) := by
  rw [joinMap_apply, tw_boxplus, Step.tw_tm, Step.tw_tm]
  rfl

variable {L M}

theorem Apart.probe_disjoint (h : L.Apart M) :
    Disjoint (L.probe t).sense.B.s (M.probe t).sense.B.s := by
  apply Set.disjoint_image_of_injective phy.injective
  exact h t.i

end Limb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
