module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Symbol
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-! Smooth symbols: internal/external tensor dictionary and gloss. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Availability PeriodBounds MarkedSystems FormalFlags FlagInterpolation

lemma PolarizedFrame.fits : ∀ᵂ M, ∀ {S : Scale}
    {i : Type} [Fintype i] [DecidableEq i] [FrameIx i] {x w} {D : GL i (★ℝ)},
    S.PolarizedFrame x w D → ∀ {d : ℕ}, pairHeight x ≤ d →
    Fits d (sailFlag (i := i) x) ∧ ☆(Antitone (⬡(✧x.F : iFlt ℂ i))) := by
  eventually M =>
  intro S i _ _ _ x w D h d b
  apply (‡(asFlt_fits ℂ) i _ d).mpr
  have g := h.anti
  transfer [g,b]
  exact Fits.mono ⟨g.1.anti,g.1.top,g.1.bot⟩ ‹_›

structure Surface [M : World] [Arith M] [TwoAdic M] (S : Scale)
    {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    (x : Sm (ixOf i)) (w : ★ℤ) (d : ℕ) (D : GL i (★ℝ))
    (m : GL i (★ℚ_[2])) (F : ModuleFlag (★ℂ) i) : Prop where
  gloss : S.PolarizedFrame x w D
  bound : pairHeight x ≤ d
  move : m = sailMove x
  flag : F = sailFlag x

lemma Surface.unit : ∀ᵂ M, ∀ [TwoAdic M] (S : Scale) [Giant S.k]
    (i : Type) [Fintype i] [DecidableEq i] [FrameIx i],
    S.Surface (i := i) ✧(Smooth.unit _) 0 0 1 1 (ModuleFlag.jump 0) := by
  eventually M =>
  intro _ S _ i _ _ _
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · transfer
    exact OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing.Antipodal.unit _
  · have e : sailPair (i := i) ✧(Smooth.unit _) = 1 := by
      unfold sailPair
      lin_transfer
      apply Units.ext
      rfl
    rw [e]
    exact Both.one
  · refine ⟨✧1, ?_,?_⟩
    · transfer
      exact ⟨_, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.unit _⟩
    · have e : asGL ℂ i ✧1 = 1 := by lin_transfer; rfl
      rw [map_one,e]
      exact GaugeClose.refl 1
  · transfer
    exact Nat.zero_le _
  · unfold sailMove
    lin_transfer
    rfl
  · unfold sailFlag
    funext t
    lin_transfer
    rfl

lemma Surface.dual : ∀ᵂ M, ∀ [TwoAdic M] {S : Scale}
    {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    {x w d} {D : GL i (★ℝ)} {m F},
    S.Surface x w d D m F →
    S.Surface ✧(Smooth.dual x) (-w) d (glDual D) (glDual m) (FlagGeneration.dualF F) := by
  eventually M =>
  rintro _ S i _ _ _ x w d D m F ⟨h,t,rfl,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · have a := h.anti
    transfer [a]
    exact a.dual
  · have e : sailPair (i := i) ✧(Smooth.dual x) = glDual (sailPair x) := by
      unfold sailPair
      lin_transfer
      apply Units.ext
      rw [glDual_val,GeneralLinearGroup.coe_inv]
      rfl
    rw [e]
    exact h.polar.dual
  · obtain ⟨g,b,c⟩ := h.frame
    refine ⟨✧(glDual g),?_,?_⟩
    · transfer [b]
      obtain ⟨_,b⟩ := b
      exact ⟨_,b.glDual⟩
    · have e : asGL ℂ i ✧(glDual g) = glDual (asGL ℂ i g) := by lin_transfer; rfl
      rw [map_glDual,e]
      exact c.dual
  · transfer [t]
    exact t
  · unfold sailMove
    lin_transfer
    rfl
  · unfold sailFlag FlagGeneration.dualF
    funext r
    lin_transfer [show ((1-r : ℤ) : ★ℤ) = 1-(r : ★ℤ) by simp]
    intro e
    rw [e]; rfl

lemma Surface.tensor : ∀ᵂ M, ∀ [TwoAdic M] [IndexWorld M] {S : Scale} [Giant S.k]
    {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
    {x w d} {D : GL i (★ℝ)} {m F}
    {y w' d'} {E : GL j (★ℝ)} {m' F'},
    S.Surface x w d D m F → S.Surface y w' d' E m' F' →
    S.Surface ✧(Smooth.tensor x y) (w+w') (d+d') (glTens (D,E)) (glTens (m,m')) (F.tensor F') := by
  eventually M =>
  rintro _ _ S _ i _ _ _ j _ _ _ x w d D m F y w' d' E m' F'
    ⟨h,t,rfl,rfl⟩ ⟨h',t',rfl,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · have a := h.anti
    have a' := h'.anti
    transfer [a,a']
    exact a.tensor a'
  · have e : sailPair (i := i × j) ✧(Smooth.tensor x y) = glTens (sailPair x,sailPair y) := by
      unfold sailPair
      lin_transfer
      apply Units.ext
      rfl
    rw [e]
    exact h.polar.tens h'.polar
  · obtain ⟨g,b,c⟩ := h.frame
    obtain ⟨g',b',c'⟩ := h'.frame
    refine ⟨✧(glTens (g,g')),?_,?_⟩
    · transfer [b,b']
      obtain ⟨_,b⟩ := b
      obtain ⟨_,b'⟩ := b'
      exact ⟨_,b.tensor b'⟩
    · have e : asGL ℂ (i × j) ✧(glTens (g,g')) = glTens (asGL ℂ i g,asGL ℂ j g') := by
        lin_transfer
        rfl
      rw [map_glTens,e]
      exact c.tens c'
  · rw [Nat.cast_add]
    transfer [t,t']
    exact Nat.add_le_add t t'
  · unfold sailMove
    lin_transfer
    rfl
  · obtain ⟨c,b⟩ := ‡PolarizedFrame.fits h t
    obtain ⟨c',b'⟩ := ‡PolarizedFrame.fits h' t'
    refine (‡(asFlt_tensor ℂ) i j _ _ b b' ⟨_,c.hi⟩ ⟨_,c'.hi⟩).trans ?_
    unfold sailFlag
    funext r
    lin_transfer
    rfl

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
