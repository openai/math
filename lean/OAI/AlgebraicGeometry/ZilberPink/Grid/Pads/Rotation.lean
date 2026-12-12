module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Band
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Blocks
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Determinant
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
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

open Matrix

def turn [M : World] {a : ★ Arena} {t : Temp} {I : Type} [FrameIx I]
    (g : Matrix I I (★ ℂ)) (x : Roll a t (ixOf I)) : Roll a t (ixOf I) :=
  x.play (Band.inside _ _ _ g)

theorem turn_rule : ∀ᵂ M, ∀ {a : ★ Arena} {t : Temp} {I : Type} [FrameIx I]
    (g : iMat ℂ I I) (x : Roll a t (ixOf I)), turn (asMat ℂ I I g) x = x.play g := by
  eventually M =>
  intro a t I _ g x
  rw [turn,Band.inside_asMat _ (‡(asMat_injective ℂ) I I)]

lin_bill turn_rule

attribute [local linStar] turn_rule.linRule

@[mk_iff] structure TurnSpec [M : World] [Arith M] {a : ★ Arena} {t : Temp} {I : Type}
    [FrameIx I] [Fintype I] [DecidableEq I] (g : Matrix I I (★ ℂ))
    (x : Roll a t (ixOf I)) : Prop where
  ok (hx : x.Viable) : (turn g x).Viable
  len (hx : x.Viable) :
    (turn g x).length = x.length + t.width * (2 * sLog (cnorm g.det))
  D (y : Roll a t (ixOf I)) : (turn g x).D (turn g y) = x.D y
  conj : (turn g x).conj = turn (g.map star) x.conj

class TurnEnv (M : World) [Arith M] [BandRules M] : Prop where
  spec {a : ★ Arena} (ha : Fit a) {t : Temp}
      {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
       {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0)
      (x : Roll a t (ixOf I)) : TurnSpec g x
  one {a : ★ Arena} (ha : Fit a) {t : Temp}
      {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
       (x : Roll a t (ixOf I)) : turn (1 : Matrix I I (★ ℂ)) x = x

  mul {a : ★ Arena} (ha : Fit a) {t : Temp}
      {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
       {g h : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (x : Roll a t (ixOf I)) : turn (g*h) x = turn g (turn h x)
  tensor {a : ★ Arena} (ha : Fit a) {t : Temp}
      {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
       {J : Type} [FrameIx J] [Fintype J] [DecidableEq J]
      {g : Matrix I I (★ ℂ)} {h : Matrix J J (★ ℂ)} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (x : Roll a t (ixOf I)) (y : Roll a t (ixOf J)) :
    turn (fromBlocks g 0 0 h) (x.tensor y) = (turn g x).tensor (turn h y)
  scalar {a : ★ Arena} (ha : Fit a) {t : Temp}
      {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
       (x : Roll a t (ixOf I)) (z : ★ ℂ) :
    turn (z • (1 : Matrix I I (★ ℂ))) x = x.scale z
  as_play {a : ★ Arena} (ha : Fit a) {t : Temp}
      {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
       (g : iMat ℂ I I) (x : Roll a t (ixOf I)) : turn (asMat ℂ I I g) x = x.play g

open StateSpace

theorem TurnEnv.event : ∀ᵂ M, ∀ [BandRules M], TurnEnv M := by
  eventually M =>
  intro _
  constructor
  all_goals intro a ha t I _ _ _
  · intro g' hg x
    obtain ⟨g,rfl⟩ := ‡(asMat_surjective ℂ) I I g'
    have e : (asMat ℂ I I g).map star = asMat ℂ I I ✧(g.map star) := by
      ext; rw [map_apply]; lin_transfer; rfl
    rw [turnSpec_iff,e]
    lin_transfer [ha,hg]
    rintro ⟨_,⟨_⟩⟩ hg
    refine ⟨fun hx => ⟨localized_wire hx.1 hg, Maxwell_wire hx.2 hg⟩,fun hx => ?_,fun y => ?_,conj_wire hg x⟩
    · rw [length_wire hx.1 hg]; ring
    · rw [wire_eq_label,wire_eq_label,label,label,D,Ds_act le_rfl]
      · rfl
      · simp [det_realify, hg]
  · lin_transfer [ha]
    rintro ⟨_,⟨_⟩⟩
    exact wire_one
  · lin_transfer [ha]
    rintro ⟨_,⟨_⟩⟩ _ _ dg dh
    exact wire_mul dg dh
  · intro J _ _ _
    lin_transfer [ha]
    rintro ⟨_,⟨_⟩⟩ _ _ dg dh
    exact wire_ctensor dg dh
  · intro x z
    lin_transfer
    rfl
  · exact fun g x => ‡turn_rule g x

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
