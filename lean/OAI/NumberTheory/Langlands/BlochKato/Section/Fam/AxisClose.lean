module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Relax
import OAI.NumberTheory.Langlands.BlochKato.Section.Euler

/-!
# Closure of the axis API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

/-- S4–5. -/
theorem axisAPI : AxisAPI where
  ax F := {
    turn_sect d M := M.turn_sect d
    cut_sect p M := M.cut_sect p
    koszul d e M := M.koszul d e
    sect_meet {_ _} h {_ _} := Model.sect_meet h
    sect_bot := Model.sect_bot
    sect_all := Model.sect_all
    hilb_all := Model.hilb_all
    hilb_twist_pr p M := M.hilb_twist_pr p
    good_bot := F.good_bot
    good_top := F.good_top
    good_inf := Good.inf
    good_sup := Good.sup
    dense_good := F.dense_good
    good_charge M i {_} h := h.charge M i
    charge_bot := Model.charge_bot
    charge_top := Model.charge_top
    charge_change {_ _} h i {_} := Model.charge_change h i
    axis_limit := Model.axis_limit
    charge_le_axis M i {_} := M.charge_le_axis i
    axis_change {_ _} h i {_} := Model.axis_change h i
    axis_mono := Model.axis_mono
    axis_total := Model.axis_total
    axis_twist d M := M.axis_twist d
    axis_upper := Model.axis_upper
    axis_upper' := Model.axis_upper'
    charges_line := Model.charges_line
    charges_free := Model.charges_free
    charges_twist := Model.charges_twist
    charges_sub := Model.charges_sub
    charges_mono := Model.charges_mono
    charges_modular := Model.charges_modular
    band_profit := Model.band_profit
    sweep_opt {_ _} h {_ _} := Model.sweep_opt h
    charge_limit M i {_} := M.charge_limit i
    chi_ne_top := Model.chi_ne_top
    chi_limit := Model.chi_limit
    chi_le := Model.chi_le
    resid_anti := Model.resid_anti
    chi_free := Model.chi_free
    chi_super := Model.chi_super
    finiteChi_line := Model.finiteChi_line
    chi_twist_pr p M := M.chi_twist_pr p
    poly_all := Model.poly_all
    resid_all := Model.resid_all
  }

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
