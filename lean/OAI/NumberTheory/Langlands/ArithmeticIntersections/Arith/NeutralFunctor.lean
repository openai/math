module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-! # Strong maps on neutral categories -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith}

private theorem neutral_iff_tilt (A : R.Bundle) :
    A.Neutral ↔ A.deg = 0 ∧ A.tiltSup [] 0 ≤ 0 := by
  simp only [Bundle.tiltSup, List.map_nil, List.sum_nil, zero_mul, EReal.coe_zero,
    add_zero, sub_zero, iSup_le_iff]
  exact ⟨fun h => ⟨h.deg, h.nonpos⟩, fun h => ⟨h.1, h.2⟩⟩

namespace Map.Strong

variable {m : Map R S} (h : m.Strong)

include h in
theorem neutral_bundle_iff (A : R.Bundle) :
    (m.bundle A).Neutral ↔ A.Neutral := by
  have e : (m.bundle A).deg = A.deg := m.deg_eq _
  rw [neutral_iff_tilt, neutral_iff_tilt, ← h A [] 0, List.map_nil, e]

/-- Functor on neutral bundles. -/
def neutralAF : AF R.N S.N :=
  S.nSub.lift (R.nIncl.seq m.bundleAF)
    fun X => (h.neutral_bundle_iff _).mpr (R.neutral_ofN X)

theorem exact_neutralAF : h.neutralAF.Exact :=
  AF.Exact.of_seq (R.exact_nObj.seq m.exactC) S.faithful_nObj

@[simp] theorem len_neutralAF (X : R.N) :
    len S.N (h.neutralAF X) = len R.N X :=
  m.rank_eq (R.ofN X).gen

variable [R.NeutralTensor] [S.NeutralTensor]

/-- Tensor functor on neutral bundles. -/
def neutral : TFun R.N S.N :=
  S.nSub.liftT (R.nSub.restrictT m.bundleT)
    fun X => (h.neutral_bundle_iff _).mpr (R.neutral_ofN X)

theorem exact_neutral : h.neutral.Exact := h.exact_neutralAF

@[simp] theorem len_neutral (X : R.N) :
    len S.N (h.neutral X) = len R.N X :=
  h.len_neutralAF X

end Map.Strong

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
