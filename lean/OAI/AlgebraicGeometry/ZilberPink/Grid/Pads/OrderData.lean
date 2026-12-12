module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Band
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open Nonstandard ValuedLattice Filter
open StateSpace

class SortData (M : World) [Arith M] : Prop where

  low_viable {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y : Roll a t i} (hx : x.Viable) (hy : y.Viable) : (x.low y).Viable
  high_viable {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y : Roll a t i} (hx : x.Viable) (hy : y.Viable) : (x.high y).Viable
  low_length {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y : Roll a t i} (hx : x.Viable) (hy : y.Viable) :
    (x.low y).length = x.length - x.D y + x.D x
  high_length {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y : Roll a t i} (hx : x.Viable) (hy : y.Viable) :
    (x.high y).length = y.length + x.D y - x.D x
  sorter {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y z : Roll a t i} (hx : x.Viable) (hy : y.Viable) (hz : z.Viable) :
    (x.low y).D z + (x.high y).D z ≤ x.D z + y.D z

theorem SortData.event : ∀ᵂ M, SortData M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i
  · intro x y hx hy
    exact ⟨localized_dial _ (localized_lowOut hx.1 hy.1),Maxwell_normalizedLow hx.2 hy.2⟩
  · intro x y hx hy
    exact ⟨localized_dial _ (localized_highOut hx.1 hy.1),Maxwell_normalizedHigh hx.2 hy.2⟩
  · intro x y hx hy
    rw [normalizedLow,length_dial _ (localized_lowOut hx.1 hy.1),D_eq_length_low hx.1 hy.1,
      RMaxwell_D_self (Maxwell_real hx.2) hx.1,Real.log_sqrt (by norm_num)]
    ring
  · intro x y hx hy
    rw [normalizedHigh,length_dial _ (localized_highOut hx.1 hy.1),D_eq_length_high hx.1 hy.1,
      RMaxwell_D_self (Maxwell_real hx.2) hx.1,Real.log_sqrt (by norm_num)]
    ring
  · intro x y z hx hy hz
    have p : (x.normalizedLow y).D (z.normalizedLow z) +
        (x.normalizedHigh y).D (z.normalizedHigh z) ≤ x.D z + y.D z := by
      unfold normalizedLow normalizedHigh D dial
      rw [Ds_act le_rfl (dialMatrix_det_ne _ _),Ds_act le_rfl (dialMatrix_det_ne _ _)]
      exact Ds_out le_rfl _ _ _ _
    rw [RMaxwell_normalizedLow_self (Maxwell_real hz.2),
      RMaxwell_normalizedHigh_self (Maxwell_real hz.2)] at p
    have nx : x.D z ≠ ⊤ := (Ds_lt_top le_rfl hx.1 hz.1).ne
    have ny : y.D z ≠ ⊤ := (Ds_lt_top le_rfl hy.1 hz.1).ne
    have nt := ENNReal.add_ne_top.mpr ⟨nx,ny⟩
    obtain ⟨nl,nh⟩ := ENNReal.add_ne_top.mp (p.trans_lt (lt_top_iff_ne_top.mpr nt)).ne
    rw [← ENNReal.toReal_add nl nh,← ENNReal.toReal_add nx ny]
    exact ENNReal.toReal_mono nt p

export SortData (
  low_viable high_viable low_length high_length sorter)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
