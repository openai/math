module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Action
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Sharp
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionDial
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RowProperties
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FullBandRulesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FullBandDefects.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open Nonstandard ValuedLattice Filter

class ScaleData (M : World) [Arith M] : Prop where

  scale_loss {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} {x : Roll a t i} (hx : x.Viable) {z : ★ ℂ} (nz : z ≠ 0) :
    (x.scale z).D x = t.width * (i.card * sLog (1 + cnorm z ^ 2))
  scale_two {a : ★ Arena} (na : Fit a) {t : Temp} {i : Ix} (K : Band) (j : ★ ℤ) (x : Roll a t i) :
    ∃ e : Relabel _ _, e.Mirrors (Band.rise i K (K.shift j)) ∧
      e.play ((x.scale (2^j : ★ ℝ)).band K) = x.band (K.shift j)

open StateSpace DigitWindows in
theorem ScaleData.event : ∀ᵂ M, ScaleData M := by
  eventually M =>
  constructor
  all_goals transfer
  all_goals rintro a ⟨_,⟨_⟩⟩ t i

  · intro x hx z nz
    rw [(FlagInterpolation.FullBandDefects.defect x hx.2 hx.1 z nz).1]
    simp [Nat.card_eq_fintype_card]
    ring
  · intro K j x
    let e := (K.all (i.α × Bool)).slide (fun _ => j)
    refine ⟨e,?_,?_⟩
    · rw [PairedData.tr_crise]
      apply AddMonoidHom.ext
      intro p; funext k
      change wordDown (K.shift j) K (p k) =
        (ZMod.ringEquivCongr (by simp)).symm (p k)
      rw [wordDown_eq (by simp)]
      change DigitRing.low (by simp) (p k) =
        (ZMod.ringEquivCongr (by simp)).symm.toRingHom (p k)
      congr 1
      exact Subsingleton.elim ..
    · let y := x.wire ((↑(2 ^ j : ℝ) : ℂ) • 1)
      have s : y.dial (Real.log (tick j)) = x := by
        unfold y
        have k : (2 ^ j : ℝ) = Real.exp (Real.log (tick j)) := by
          rw [Real.exp_log (tick_pos j)]
          simp [tick,show Digit.val = 2 from rfl]
        rw [k,wire_positive_scalar,← dial_add,add_neg_cancel,dial_zero]
      have h := restrict_ticks (fun _ => j) (K.all _) y
      rw [dial,DialAux.dialMatrix_tick] at s
      exact h.symm.trans (congrArg (fun p : ComplexState a t i.α => p.restrict ((K.shift j).all _)) s)

export ScaleData (
  scale_loss scale_two)

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}

attribute [local instance low] ixOf_finite

open Matrix
variable [TurnEnv M]

variable [ScaleData M]

theorem band_scale_two (I : Type) [FrameIx I] [Fintype I] (K : Band) (j : ★ ℤ) (X : Orb b (ixOf I)) :
    (scale I (2^j : ★ ℝ) X).band K =
      pull (Band.rise (ixOf I) K (K.shift j)) (X.band (K.shift j)) := by
  classical
  obtain ⟨e,m,h⟩ := scale_two b.fit K j X.raw
  have p := ((X.sounds.turn_scale (I:=I) (PadCalculus.two_ne j)).band K).play m
  rw [h] at p
  rw [(X.sounds.band _).uniq p, pull_push m.bij.1]

theorem scale_le (I : Type) [FrameIx I] [Fintype I] {z : ★ ℂ} (nz : z ≠ 0)
    (h : Subpower k (cnorm z)) (X : Orb b (ixOf I)) : scale I z X ≤ X := by
  classical
  rw [← toll_zero, (X.sounds.turn_scale nz).toll_eq X.sounds,
    scale_loss b.fit X.sounds.viable nz,b.good.zoom_width_mul,← Band.card_cast,
    ← nsmul_eq_mul,map_nsmul,← stamp]
  have p : (1 : ★ ℝ) ≤ 1 + cnorm z ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have s := (Subpower.one b.huge_k).add (h.pow (cnorm_pos nz).le 2 b.huge_k) b.huge_k
  rw [le_antisymm ((stamp_subpower b.huge_k (zero_lt_one.trans_le p)).mpr s)
      ((stamp_one k).symm.trans_le (stamp_mono b.huge_k zero_lt_one p)),smul_zero]

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
