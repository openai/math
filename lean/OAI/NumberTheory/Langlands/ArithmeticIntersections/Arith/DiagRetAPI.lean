module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-! # Diagonal return theorems -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter

/-- Germ return from any full trimmed extension of an EC arithmetic, even large. -/
class ECRetAPI : Prop where
  ret {R S : Arith} [Full S] [Trimmed S] {Λ} :
    R.EC Λ → ∀ m : Map R S, m.Strong → m.HasRet
  large {R S : Arith} [Full S] [Trimmed S] {Λ} :
    R.EC Λ → ∀ m : Map R S, m.Strong →
      ∃ (I : Type) (l : Filter I), l.NeBot ∧ CardinalInterFilter l Λ.ord.cof ∧
        Nonempty (ERet l m)

theorem EC.diagRet [ECRetAPI] {R : Arith} {Λ} (h : R.EC Λ) : DiagRet R where
  ret d := ECRetAPI.ret h _ d.strong

/-- Trimmed limits admit diagonal germ returns (P4 `law:diagonal`, return part;
cf. P5 `ret:diagonal`). -/
class LimitRetAPI : Prop where
  diagRet {I : Type} {U : UFrame I} [U.CI] {R : I → Arith} [∀ i, Compatible (R i)]
    {T L : Arith} [IsDense T] [Trimmed T] {s : Map T L}
    (l : ALim U R s) : DiagRet T

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
