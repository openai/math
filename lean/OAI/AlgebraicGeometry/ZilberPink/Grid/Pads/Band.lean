module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Measurement
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Nonstandard ValuedLattice Filter

@[implicit_reducible] def Fit [M : World] (a : ★ Arena) : Prop := ☆(a.FlagInterpolation ∧ Nonempty a.Fold)

open StateSpace Topology

private lemma converge {a : Arena} [a.FlagInterpolation] [a.Fold] {t : Therm} {I : Type} [Finite I]
    {x y : StateSpace a t I} (hx : x.Localized) (hy : y.Localized) :
    Tendsto (fun n => Arena.D (x.rho n) (y.rho n)) atTop (𝓝 (x.D y).toReal) := by
  simpa [StateSpace.D] using! tendsto_real_D_rho le_rfl hx hy

class BandMaps (M : World) [Arith M] : Prop where

  band_caps {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (x : Roll a t i) (K : Band) : (x.band K).Caps t
  mirror_neg {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x : Roll a t i} (hx : x.Viable) (K : Band) :
    ∃ e : Relabel (K.wire i) (K.wire i), e.Mirrors (-Hom.id _) ∧ e.play (x.band K) = x.band K
  band_D_le {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y : Roll a t i} (hx : x.Viable) (hy : y.Viable) (K : Band) :
    (x.band K).D (y.band K) ≤ x.D y
  D_self {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x : Roll a t i} (hx : x.Viable) :
    x.D x = i.card * t.width * sLog 2
  rd_nonneg {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (x y : Roll a t i) : 0 ≤ x.rd y
  band_rd_le {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (x y : Roll a t i) (K : Band) :
    (x.band K).rd (y.band K) ≤ x.rd y
  approx {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y : Roll a t i} (hx : x.Viable) (hy : y.Viable) :
    ∃ K : Band, x.D y ≤ (x.band K).D (y.band K) + 1 ∧ x.rd y ≤ (x.band K).rd (y.band K) + 1
  D_sub {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x y : Roll a t i} (hx : x.Viable) (hy : y.Viable) :
    x.D y - y.D x = x.length - y.length

theorem BandMaps.event : ∀ᵂ M, BandMaps M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i
  · exact fun x K => caps_restrict _ _
  · intro x hx K
    refine ⟨AddEquiv.neg _,?_,?_⟩
    · rw [DigitWindows.PairedData.tr_neg,DigitWindows.PairedData.tr_id]; rfl
    · simpa only [RMaxwell_neg (Maxwell_real hx.2)] using! (restrict_neg_one x (K.all _)).symm
  · intro x y hx hy K
    apply (ENNReal.ofReal_le_iff_le_toReal (Ds_lt_top le_rfl hx.1 hy.1).ne).mp
    simpa [StateSpace.D] using! D_restrict_le 0 x y (K.all _)
  · intro x hx
    rw [RMaxwell_D_self (Maxwell_real hx.2) hx.1]
    simp [Nat.card_eq_fintype_card]
    ring
  · intros; exact dist_nonneg
  · intro x y K
    exact ((lipschitz_restrict _).dist_le_mul x y).trans_eq (by simp)
  · intro x y hx hy
    have h : Tendsto (fun n => dist (x.rho n) (y.rho n)) atTop (𝓝 (dist x y)) := by
      simpa [(AmbientSpace.isometry_embed _).dist_eq] using! (tendsto_rho x).dist (tendsto_rho y)
    obtain ⟨n,p,q⟩ := (((converge hx.1 hy.1).eventually
      (lt_mem_nhds (sub_lt_self _ zero_lt_one))).and (h.eventually
      (lt_mem_nhds (sub_lt_self _ zero_lt_one)))).exists
    exact ⟨Region.radius n,(sub_lt_iff_lt_add.mp p).le,(sub_lt_iff_lt_add.mp q).le⟩
  · intro x y hx hy
    apply tendsto_nhds_unique ((converge hx.1 hy.1).sub (converge hy.1 hx.1))
    refine ((tendsto_length hx.1).sub (tendsto_length hy.1)).congr (fun n => ?_)
    rw [Arena.D_sub]
    unfold DigitBand.len
    ring

export BandMaps (
  band_caps mirror_neg band_D_le D_self rd_nonneg band_rd_le approx D_sub)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
