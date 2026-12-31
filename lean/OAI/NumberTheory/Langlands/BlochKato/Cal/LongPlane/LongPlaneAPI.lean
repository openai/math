module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reach
public import OAI.NumberTheory.Langlands.EN.Physical
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open Probability.Langlands.Cov EN Filter

class LongPlane : Prop where
  rings {I κ : Type} {U : UFrame I} {L : I → ℝ} {E : κ → Type}
      {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
      {X : I → Geo finiteKit} [∀ i, IsCone (X i)] [∀ i, Split (X i)]
      {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
      {c : Tapestry E W X} {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}
      {m n z : Type} [Fintype m] [Fintype n] [Fintype z]
      [DecidableEq m] [DecidableEq n] [DecidableEq z]
      {S : Stack E m} {T : Stack E n} {R : Stack E z}
      {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ}
      {D : Matrix z m ℂ} {dm : I → Matrix n m ℂ} {r : ℝ}
      (rate : ∀ i, ∃ a, HasRate (X i) a)
      (eye : ∀ᶠ i in U.f, ∃ μ, (e i).Law μ ∧ (e i).Prismatic)
      (weighs : Weighs U.f r c)
      (wings : Wings U L c e w)
      (reaches : Reaches U L c e w S T R A M D dm) :
    RingsAt U.f r c e w S T A M


end OAI.NumberTheory.Langlands.BlochKato.Cal
