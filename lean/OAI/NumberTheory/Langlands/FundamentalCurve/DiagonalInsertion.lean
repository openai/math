module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Insertion

/-! # Diagonal lines after insertion — API -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

class DiagonalInsertionAPI : Prop where
  enrich {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {I J : Type} [Finite J] {y : J} {e : T.Active y} [e.Valid]
    {U : UFrame I} [U.CI] {p : Passage U (fun _ => B.R) e.R} [p.T.IsDense]
    {d : Diagonal p e.m} {z : I → J → T.Z}
    (hz : T.Early z U.f (some y)) (h1 : ∀ i j, (z i j).2 = 1)
    (h : e.Reads z d) : ∃ d : e.Diagonal, d.Good

/-- Pure negative time placements exist. -/
theorem Tower.exists_early_pure
    {B : Base} (T : Tower B) {I J : Type} [Finite J] (y : J)
    {l : Filter I} {t : I → ℝ} (ht : Filter.Tendsto t l Filter.atTop) :
    ∃ z, T.Early z l (some y) ∧ ∀ i j, (z i j).2 = 1 := by
  classical
  obtain ⟨e,he⟩ := (inferInstance : Countable J).exists_injective_nat
  let v (j : J) : ℝ := if y = j then 0 else (e j : ℝ) + 1
  have inj : Function.Injective v := by
    intro j k h
    simp only [v] at h
    split_ifs at h with hj hk hk
    · exact hj.symm.trans hk
    · exact ((show (e k : ℝ) + 1 ≠ 0 by positivity) h.symm).elim
    · exact ((show (e j : ℝ) + 1 ≠ 0 by positivity) h).elim
    · exact he (Nat.cast_injective (add_right_cancel h))
  have hv : ∀ j, some y ≠ some j → 0 < v j := by
    intro j hj
    simp only [v, ite_eq_right (mt (congrArg some) hj)]
    positivity
  refine ⟨_, T.early_of_offsets _ v inj hv ?_ ht, fun _ _ => rfl⟩
  exact fun j hj => ite_eq_left (Option.some.inj hj)

end OAI.NumberTheory.Langlands.FundamentalCurve
