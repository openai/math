module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Action
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.RowProperties
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

/-!
Compare FullBand.onBand_wire (DigitWindows/Foam/Swivel), FlagInterpolation/Flares/Proof (`dual_eq`).

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds

open Nonstandard ValuedLattice Filter

open Matrix

class IntEnv (M : World) [Arith M] [BandRules M] : Prop where
  beam {a : ★ Arena} (ha : Fit a) {t : Temp} {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
      (K : Band) (g : Matrix I I (★ ℤ)) (hg : IsUnit g.det) (x : Roll a t (ixOf I)) :
    ∃ e : Relabel _ _, e.Mirrors (K.zMap g) ∧
      (turn (g.map (algebraMap (★ ℤ) (★ ℂ))) x).band K = e.play (x.band K)

attribute [local linStar] turn_rule.linRule

open Band DigitWindows in
theorem IntEnv.event : ∀ᵂ M, ∀ [BandRules M], IntEnv M := by
  eventually M =>
  intro _
  constructor
  intro a ha t I _ _ _ K g' hg x
  obtain ⟨g,rfl⟩ := ‡(asMat_surjective ℤ) I I g'
  rw [zMap_asMat]
  lin_transfer [ha,hg]
  rintro ⟨_,⟨_⟩⟩ hg
  let G := ((isUnit_iff_isUnit_det g).mpr hg).unit
  refine ⟨ccontraAdd (Word K) G, ?_, StateSpace.restrict_wire_int x G K⟩
  rw [rawZ,PairedData.tr_copZ]
  apply AddMonoidHom.ext
  intro p
  change copZ K G.valᵀ p = (ccontra (Word K) G)⁻¹ p
  rw [← map_inv,ccontra_copZ,inv_inv]

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}

attribute [local instance low] ixOf_finite

variable [TurnEnv M] {I : Type} [FrameIx I]

theorem band_integral [IntEnv M] [Fintype I] [DecidableEq I] (K : Band)
    {g : Matrix I I (★ ℤ)} (hg : IsUnit g.det) (X : Orb b (ixOf I)) :
    (play (g.map (algebraMap (★ ℤ) (★ ℂ))) X).band K = push (K.zMap g) (X.band K) := by
  have n : (g.map (algebraMap (★ ℤ) (★ ℂ))).det ≠ 0 := by
    have p := (hg.map (algebraMap (★ ℤ) (★ ℂ))).ne_zero
    rw [RingHom.map_det] at p
    exact p
  refine ((sounds_play n X).band K).uniq ?_
  obtain ⟨e,m,r⟩ := IntEnv.beam b.fit K g hg X.raw
  rw [r]
  exact (X.sounds.band K).play m

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
