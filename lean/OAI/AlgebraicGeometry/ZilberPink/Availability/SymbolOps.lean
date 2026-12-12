module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.TensorComparison
public import OAI.AlgebraicGeometry.ZilberPink.Availability.SmoothTensor
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization

/-! Tensor and dual of symbols. Mill rules. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Availability PeriodBounds MarkedSystems FormalFlags FlagInterpolation

open scoped LaurentSeries

section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]
variable {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
variable {S : Scale} {X : ComparisonFamily S.diagram i} {F : ModuleFlag S.K⸨X⸩ i} {D} {w : ★ℤ} {x : S.PhaseSection (ixOf i)}

lemma Symbol.surf (h : S.Symbol X F D w x) : ∃ d : ℕ, ∀ v,
    S.Surface (x v) w d (D v.p) (X.move v.p v.phase.turn) (sailFlag (x v)) := by
  obtain ⟨_,b⟩ := h.bound
  exact ⟨_,fun v => ⟨h.gloss _,b v,h.move _,rfl⟩⟩

lemma surface_symbol {d} {f : S.Visitor → ModuleFlag (★ℂ) i}
    (a : S.HorizontalData X F D) (b : ∀ p, X.GradingCompatibility p F.sp)
    (s : ∀ v, S.Surface (x v) w d (D v.p) (X.move v.p v.phase.turn) (f v))
    (m : ∀ v l h, NearFlags S.Error (S.focusHead X F v l h) (f v)) :
    S.Symbol X F D w x where
  toHorizontalData := a
  painted := b
  bound := ⟨_,fun v => (s v).bound⟩
  gloss v := (s v).gloss
  move v := (s v).move
  blur v l h := (s v).flag ▸ m v l h

end

lemma symbol_unit : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M] {S : Scale},
    S.Good → S.Symbol (ComparisonFamily.unit _) (ModuleFlag.jump 0) 1 0 (PhaseSection.unit S _) := by
  eventually M =>
  intro _ _ _ S h
  have := h.giant
  have := h.breeze_giant
  have := h.starboard_giant
  refine surface_symbol HorizontalData.unit (fun p => ?_) (fun _ => ‡Surface.unit S Unit) ?_
  · rw [ModuleFlag.sp_jump]
    exact ComparisonFamily.GradingCompatibility.unit p
  · intro v l t
    rw [glint_unit]
    exact NearFlags.refl _

lemma Symbol.dual : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale}
    {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    {X : ComparisonFamily S.diagram i} {F : ModuleFlag S.K⸨X⸩ i} {D} {w : ★ℤ} {x : S.PhaseSection (ixOf i)}, S.Symbol X F D w x →
    S.Symbol X.dual (FlagGeneration.dualF F) (fun p => glDual (D p)) (-w) x.dual := by
  eventually M =>
  intro _ _ S i _ _ _ X F D w x a
  obtain ⟨_,s⟩ := a.surf
  refine surface_symbol a.toHorizontalData.dual (fun p => ?_) (fun v => ‡Surface.dual (s v)) ?_
  · rw [FlagGeneration.sp_dual a.good]
    exact (a.painted p).dual
  · intro v l t
    rw [a.toHorizontalData.glint_dual]
    exact (a.blur v l t).dual

lemma Symbol.tensor : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M] {S : Scale}, S.Good →
    ∀ {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
      {j : Type} [Fintype j] [DecidableEq j] [FrameIx j]
      {X : ComparisonFamily S.diagram i} {F D w x} {Y : ComparisonFamily S.diagram j} {F' E w' y},
      S.Symbol X F D w x → S.Symbol Y F' E w' y →
      S.Symbol (X.tensor Y) (F.tensor F') (fun p => glTens (D p,E p)) (w+w') (x.tensor y) := by
  eventually M =>
  intro _ _ _ S h i _ _ _ j _ _ _ X F D w x Y F' E w' y a b
  have := h.giant
  have := h.breeze_giant
  have := h.starboard_giant
  obtain ⟨_,s⟩ := a.surf
  obtain ⟨_,s'⟩ := b.surf
  refine surface_symbol (a.toHorizontalData.tensor b.toHorizontalData) (fun p => ?_)
    (fun v => ‡Surface.tensor (s v) (s' v)) ?_
  · rw [FlagGeneration.sp_tensor a.good b.good]
    exact (a.painted p).tensor (b.painted p)
  · intro v l t
    rw [a.toHorizontalData.glint_tensor _ _ _ b.toHorizontalData]
    exact (a.blur v l t).tens (b.blur v l t) (BoundLE.nonpos (by norm_num))

variable [Tangent.Current]

lemma mill_rules : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale}, S.Good → (mill S).Rules := by
  eventually M =>
  intro _ _ S h
  have := ‡indexWorld
  constructor
  · rintro _ _ _ _ _ _ ⟨_,_,a,_⟩
    exact a.good
  · exact ⟨inferInstance,_,‡symbol_unit h, .unit _ (ixOf_finite _)⟩
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨_,_,a,p⟩ ⟨_,_,b,q⟩
    have c := ‡Symbol.tensor h a b
    rw [add_zero] at c
    exact ⟨inferInstance,_,c,p.tensor q⟩
  · rintro _ _ _ _ _ _ ⟨_,_,a,p⟩
    have c := ‡Symbol.dual a
    rw [neg_zero] at c
    exact ⟨inferInstance,_,c,p.dual⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
