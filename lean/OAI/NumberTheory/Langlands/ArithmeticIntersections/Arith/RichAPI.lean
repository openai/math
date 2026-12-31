module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale

/-!
# Stability and supply of richness

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

class RichAPI : Prop where
  good {B : Base} {D} (h : B.Good D) : B.R.Supports D ∧ DiagRet B.R ∧ Rich B.R
  along {R S : Arith} [Full S] [Trimmed S] {m : Map R S} {D}
    (h : R.Supports D) (s : m.Strong) : S.Supports D
  scale {R : Arith} {D} (h : R.Supports D) (c : {x : ℝ // 0 < x}) :
    (R.scale c).Supports D
  based {R : Arith} [NeutralTensor R] {D} (h : R.Supports D) : R.based.Supports D
  lim {I : Type} {U : UFrame I} [U.CI] {R : I → Arith} {D}
    (h : ∀ i, (R i).Supports D)
    {T L : Arith} [Full T] [Trimmed T] {s : Map T L} (l : ALim U R s) :
    T.Supports D ∧ DiagRet T ∧ Rich T
  ready (R : Arith) [R.Rich] : R.based.Ready

namespace Supports
export RichAPI (along scale based lim)
end Supports

variable [RichAPI]

theorem richBase (B : Base) [B.Valid] : B.R.Rich := by
  obtain ⟨D,h⟩ := Base.Valid.exists_good (B := B)
  exact (RichAPI.good h).2.2

theorem retBase (B : Base) [B.Valid] : DiagRet B.R := by
  obtain ⟨D,h⟩ := Base.Valid.exists_good (B := B)
  exact (RichAPI.good h).2.1

theorem hRich (R : Arith) [R.Rich] [R.DiagRet] : R.based.HRich where
  toReady := RichAPI.ready R
  model := ⟨R, inferInstance, inferInstance, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
