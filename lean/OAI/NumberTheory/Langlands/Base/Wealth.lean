module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sep
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.Ribbon.Arith

/-! # Persistence of arithmetic wealth (interface) -/

public section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

/-- A package of properties to retain when making changes of arithmetic
(starting from a valid base). In words: a separating reduced arithmetic
with coherent ribbons. -/
structure Wealth (B : Base) : Prop where
  full : B.R.Full
  trimmed : B.R.Trimmed
  ambient : B.R.Ambient
  ordinary : B.Ordinary
  regular : B.Regular
  separates : ∃ D, B.R.SeparatesAbove D
  ribbon : ∃ I : Ribbon B.R.B, I.Valid

class HaveWealth : Prop where
  start (B : Base) [B.Valid] : B.Wealth
  scale {A : Base} (h : A.Wealth) (c : {x : ℝ // 0 < x}) : (A.scale c).Wealth
  strong {A B : Base} (h : A.Wealth) {m : A.R.Map B.R}
    [B.R.Full] [B.R.Trimmed] (hm : m.Strong) (hp : A.Preserves B m) : B.Wealth
  relay {I : Type} {U : UFrame I} [U.CI] {A : I → Base} (h : ∀ i, (A i).Wealth)
    {B : Base} [B.R.Full] [B.R.Trimmed] (r : Relay U A B) : B.Wealth
  reach {A : Base} (h : A.Wealth) : ∃ B : Base, B.Valid ∧
    ∃ m : A.R.Map B.R, m.Strong ∧ A.Preserves B m

namespace Wealth
export HaveWealth (scale strong reach)
end Wealth

end OAI.NumberTheory.Langlands.Base
