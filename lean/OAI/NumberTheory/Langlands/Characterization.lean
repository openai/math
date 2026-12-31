module

public import OAI.NumberTheory.Langlands.Base.Good
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.PlaceTower
import OAI.NumberTheory.Langlands.PlaceTowerComp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.OC.BaseClosure

/-! Criterion for valid bases; also existence of place tower. -/

public section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

/-- Validity is precisely EC separating reduced arithmetic.
Ambient is a consequence. -/
theorem validity (B : Base) :
    B.Valid ↔ (∃ Λ, B.R.EC Λ) ∧ B.Ordinary ∧
      ∀ [LengthComplete B.R.N], Separating B.R.N := by
  constructor
  · intro hb
    exact ⟨B.exists_ec, B.ordinary, fun {_} => B.separating⟩
  · rintro ⟨⟨Λ,ec⟩,ord,sep⟩
    have := ec.full
    have := OC.baseAPI
    obtain ⟨_,d⟩ := exists_separatesAbove sep
    exact (good (OC.BaseAPI.regular ord) ec d ord).valid

/-- Two consequences: ambient structure and the required length
completeness. -/
theorem valid_extra (B : Base) [B.Valid] :
    B.R.Ambient ∧ LengthComplete B.R.N := by
  have := HaveTiltTrick.proved
  exact ⟨inferInstance, inferInstance⟩

end OAI.NumberTheory.Langlands.Base

namespace OAI.NumberTheory.Langlands.PlaceTower

/-- Place towers can begin with any given field. -/
theorem first (F : GField) : ∃ T : PlaceTower, T.K 0 = F := by
  obtain ⟨T⟩ : Nonempty PlaceTower := inferInstance
  obtain ⟨n,f⟩ := T.cofinal F
  let K : ℕ → GField
    | 0 => F
    | m+1 => T.K (n+m)
  have h : Monotone K := monotone_nat_of_le_succ (by
    intro m
    cases m with
    | zero => exact f
    | succ m => exact T.mono (add_le_add le_rfl m.le_succ))
  have cofinal (E) : ∃ m, E ≤ K m := by
    obtain ⟨m,e⟩ := T.cofinal E
    exact ⟨m+1, e.trans (T.mono (Nat.le_add_left m n))⟩
  obtain ⟨T', eq⟩ := exists_of_chain K h cofinal
  exact ⟨T', congrFun eq 0⟩

end OAI.NumberTheory.Langlands.PlaceTower
