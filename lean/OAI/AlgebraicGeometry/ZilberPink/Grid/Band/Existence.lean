module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Rules
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Special
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

namespace Band
open DigitWindows

theorem ExternalKit.event : ∀ᵂ M, ExternalKit M := by
  eventually M =>
  have := ‡IndexKit.event
  have := ‡TwoAdic.event
  have z : ∀ (K : Band) {I J : Type} [FrameIx I] [FrameIx J] (f : iMat ℤ J I),
      K.zMap (asMat ℤ J I f) = K.mapZ f :=
    fun K I J _ _ f => by rw [zMap, inside_asMat _ (‡(asMat_injective ℤ) J I)]
  have p : ∀ (K : Band) {I J : Type} [FrameIx I] [FrameIx J] (f : iMat ℤ_[2] J I),
      K.pMap (asMat ℤ_[2] J I f) = K.mapP f :=
    fun K I J _ _ f => by rw [pMap, inside_asMat _ (‡(asMat_injective ℤ_[2]) J I)]
  refine' { toIndexKit := inferInstance, toTwoAdic := inferInstance, .. }
  · intros; exact z _ _
  · intro _ _ _ _ _ _ _
    lin_simp [z]
    intros; transfer; exact copZ_add ..
  · intro _ _ _ _ _ _ _ _ _ _
    lin_simp [z]
    intros; transfer; exact copZ_mul ..
  · intros
    lin_simp [z]
    transfer; exact copZ_one _
  · intros; lin_simp [z]; transfer; rfl
  · intros; lin_simp [z]; transfer; rfl
  · intros; lin_simp [z]; transfer; rfl
  · intros; lin_simp [z]; transfer; rfl
  · intros; exact p _ _
  · intro _ _ _ _ _ _ _
    lin_simp [p]
    intros; transfer; exact copP_add ..
  · intro _ _ _ _ _ _ _ _ _ _
    lin_simp [p]
    intros; transfer; exact copP_mul ..
  · intros
    lin_simp [p]
    transfer; exact copP_one _
  · intros; lin_simp [p]; exact mapP_matInl ..
  · intros; lin_simp [p]; exact mapP_matInr ..
  · intros; lin_simp [p]; exact mapP_matFst ..
  · intros; lin_simp [p]; exact mapP_matSnd ..
  · intro _ _ _ _ _ _ _
    lin_simp [p,z]
    intro; transfer; exact copP_int ..
  · intro I _ _ _ f
    obtain ⟨g,rfl⟩ := ‡(asMat_surjective ℤ) I I f
    rw [inside_asMat _ (‡(asMat_injective ℤ) I I)]
    lin_simp
    transfer; rfl

end Band

open Band

theorem BandRules.event : ∀ᵂ M, BandRules M := by
  eventually M =>
  exact ⟨‡ExternalKit.event,‡RegisterKit.event,‡ExchangeKit.event⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid
