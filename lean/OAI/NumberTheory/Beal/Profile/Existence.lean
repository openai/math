module
public import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.Profile.ZoomSaturation

public section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ScaledModel.Zooming

theorem profiles [Bose] : Profiles where
  laws Z := {
    win_const := win_const Z
    win_mono_ae := win_mono_ae Z
    win_sup := win_sup Z
    win_inf := win_inf Z
    win_raise := win_raise Z
    win_res := win_res Z
    win_shift := win_shift Z
    win_len_sub := win_len_sub Z
    win_cap_μ := win_cap_μ Z
    win_hinge := win_hinge Z
    win_pull_scale := win_pull_scale Z
    win_pull_unary_le := win_pull_unary_le Z
    win_pull_unary := win_pull_unary Z
    win_pull_bilin_le := win_pull_bilin_le Z
    has_view_bilin_mixed hf hg hh hu hv hi hj he β _ _ _ hx hy :=
      has_view_bilin_mixed Z hf hg hh hu hv hi hj he β hx hy
    has_win_frob hf he q hq _ _ hx := has_win_frob Z hf he q hq hx
    at_of_win hs hq hc l hl _ _ _ hx := at_of_win Z hs hq hc l
      (hl.mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩) hx
    interp_view hf hg hh _ he _ _ _ _ _ hx := interp_view Z hf hg hh he hx
  }

end OAI.NumberTheory.Beal
