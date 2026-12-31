module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Core
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.Port.Apart
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Fiber argument and the intervening reading event

§9 of P5, toward `bridge:comparison`. These interfaces are used after
conditioning on motion, relative to a common base; `Test` is a way to
express enough of projection/commutation. We want a **fiber** result:
upgrade from mean test to pointwise test. Intermediate joint readings
are a version of `bridge:reading` — high and low can detect the same
event under pins (weighted cuts).
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

set_option autoImplicit false
open _root_.MeasureTheory

section
variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} [H.Complete] [L.Complete]
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  (J : Joint H L Ω) (i : B.Emb H)

def Readings (v : Measure Ω) (E : Set Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (X : W) (x : H.pred X) (y : L.pred X) (k : ℝ),
      0 ≤ k ∧ B.mass X = 1 ∧ 1 - ε ≤ k * rk x ∧ rk y ≤ v.real E + ε ∧
      Thin i ((Score.ind x).scale k) 1 ∧
      v.real E - ε ≤ ∫ ω in E, J.pair ω ((Score.ind x).scale k) (.ind y) ∂v

def ReadingEvent (j : B.Emb L) : Prop :=
  ∃ v : Measure Ω, IsProbabilityMeasure v ∧ J.Test i v ∧ ∃ E : Set Ω,
    MeasurableSet E ∧ 0 < v.real E ∧ v.real E < 1 ∧
      Readings J i v E ∧ Readings J.swap j v E

end

/-- Given a would-be counterexample, produce a new probability
with a readable event. No uniqueness assertion. -/
class OptKit : Prop where
  produce {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
    [H.Complete] [H.Independent] [L.Complete] [L.Independent]
    [B.Attained] [B.HasTransverse] [B.Independent]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L}
    {m : Measure Ω} [IsProbabilityMeasure m] :
    J.Agree i j → J.Test i m → Sums i → Sums j →
      ∀ ω, ω ∈ m.support →
      ¬ J.Test i (Measure.dirac ω) → ReadingEvent J i j

/-- Fiber statement (P5 bridge): the test upgrades from mean
to pointwise on support under the richness and splitting hypotheses,
and the hypotheses used for producing a reading event above. -/
class FiberKit : Prop where
  fiber {W : Ac.{0}} [Tensor W] {H L B : WireSys W}
    [H.Complete] [H.Independent] [L.Complete] [L.Independent]
    [B.Attained] [B.HasTransverse] [B.Independent]
    {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    {J : Joint H L Ω} {i : B.Emb H} {j : B.Emb L}
    {m : Measure Ω} [IsProbabilityMeasure m] :
    (∀ R : ℕ → W, (∀ a, B.mass (R a) = 1) → ∃ X : W, B.mass X = 1 ∧
      ∃ p : ∀ a, Port (R a) X, Pairwise fun a b => (p a).Apart (p b)) →
    B.AllSplit → UniversalTransverse B.mass →
    J.Agree i j → J.Test i m → Sums i → Sums j →
      ∀ ω, ω ∈ m.support → J.Test i (Measure.dirac ω)

end OAI.ArithmeticGeometry.Langlands.Viaduct
