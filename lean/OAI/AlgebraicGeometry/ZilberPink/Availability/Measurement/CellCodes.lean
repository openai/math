module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Antipodal
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-! A dictionary for playing cell stacks. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps

namespace OrientationData

section
variable [M : World] {a : ★ Arena} (I : Type) [FrameIx I]

def notate (W : Sheet a) (p q : iVec ℤ I) :
    Files a rig (ixOf I) := ☆(fun i => W (p i, q i))

variable [Arith M]
abbrev Codes (d : I → ℤ) (p : iVec ℤ I) :=
  (fun i => (d i : ★ℤ)) = asVec ℤ I p

end

lemma Codes.negative : ∀ᵂ M, ∀ {I : Type} [FrameIx I] {d p},
    Codes I d p → Codes I (-d) ✧(-p) := by
  eventually M =>
  intro I _ d p h
  unfold Codes at *
  funext i
  rw [Pi.neg_apply, Int.cast_neg,congrFun h i]
  lin_transfer
  rfl

lemma sound_notate : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Finite I]
    {d d' p q}, Codes I d p → Codes I d' q →
    e.Sound (notate I e.W p q).stack (stack fun i => e.node (d i,d' i)) := by
  eventually M =>
  intro _ k β a c e I _ _ d d' p q h t
  refine sound_stack _ _ (fun i => ?_)
  have b : notate I e.W p q (toIx I i) = cellAt e.W (d i,d' i) := by
    change notate I _ _ _ _ = cell e.W (d i) (d' i)
    rw [congrFun h i,congrFun t i]
    unfold notate
    lin_transfer
    rfl
  rw [b]; exact e.sound _

lemma sound_act : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {x} {X : e.Orb I}, e.Sound x X →
    ∀ g : iGL ℂ I, e.Sound (x.play ✧g.val) (act (asGL ℂ I g) X) := by
  eventually M =>
  intro _ k β a c e I _ _ _ x X h g
  rw [act_apply, ‡(asGL_val ℂ)]
  apply h.play
  rw [← ‡(asGL_val ℂ)]
  exact (asGL ℂ I g).det_ne_zero

end OrientationData
end OAI.AlgebraicGeometry.ZilberPink.Availability
