module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.QuietRef

/-!
# Past stability

Finishing the past-stability argument. The contradiction uses higher
and higher orders as a convenience, yielding an open set at some
finite order (chosen after the center).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past

set_option autoImplicit false
public section

section

open Filter Topology

theorem stability [WideAPI] [ReferenceAPI] [ExteriorAPI] : Stability where
  exists_open {d} hd := by
    obtain ⟨m,R,hm,hr,href⟩ := ReferenceAPI.exists_quiet_ref hd
    suffices ∃ k, ∃ ε > 0, ∀ e : Data, e.SmoothVac → wideSq k (e - d) < ε → Complete e by
      obtain ⟨k,_,hε,h⟩ := this
      refine ⟨k, fun j hj => ?_⟩
      obtain ⟨s,hs,hds,hsg⟩ := (hd.wide j).exists_open hε
      exact ⟨s, hs, hds, fun e he => h e (hs.wide _ he).toSmoothVac
        ((WideAPI.mono hj _).trans_lt (hsg e he))⟩
    by_contra! hn
    obtain ⟨b,-,hbpos,hb⟩ := exists_seq_strictAnti_tendsto' (show (0:ENNReal) < 1 from one_pos)
    choose f smooth bound bad using fun n => hn n (b n) (hbpos n).1
    obtain ⟨n,hc⟩ := ExteriorAPI.stable f hm hd.1 hr href smooth fun k =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb (.of_forall fun _ => bot_le)
        ((eventually_ge_atTop k).mono fun n hn => (WideAPI.mono hn _).trans (bound n).le)
    exact bad n hc

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.stability

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past
