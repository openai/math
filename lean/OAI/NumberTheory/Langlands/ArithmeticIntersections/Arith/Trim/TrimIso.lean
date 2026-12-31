module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimIsoAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimExtend
import OAI.NumberTheory.Langlands.FactorDenseIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim.TrimIsometry
import OAI.NumberTheory.Langlands.TransformationBasic

/-!
# Extending comparison from bundles to dense trimmed arithmetics
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim

open scoped Ac

variable {R T L : Arith}

def fiberTI (m : R.Map L) : TI (m.cT.seq L.ηT) (R.ηT.seq m.gT) :=
  ⟨⟨m.fiber, fun X Y => (Mor.seq_assoc ..).trans (m.fiber_mul X Y)⟩,
    (Mor.seq_assoc ..).trans m.fiber_unit⟩

/-- Extend comparison of coherent functors. -/
public theorem extend_c [IsDense R] [Trimmed R] (m n : R.Map L) (i : TI m.cT n.cT) :
    ∃ e : MapIso m n, e.c = i := by
  let k := (fiberTI m).symm.trans ((i.post L.ηT).trans (fiberTI n))
  have hk {X} (p : Sb (R.η X)) : (k.app X).hom.push (m.g.sub p) = n.g.sub p := by
    induction p using (R.dense_range_sub X).induction_on with
    | hp =>
      exact isClosed_eq
        ((push_isometry (k.app X)).comp (sub_isometry m _)).continuous
        (sub_isometry n _).continuous
    | ih p => rw [← R.exact.seq_sub, ← R.exact.seq_sub]; exact k.toAI.push_sub p
  obtain ⟨b,hb⟩ := (Trimmed.subquotDense R).exists_tensor_iso
    (h := m.gT) m.exactG n.exactG k hk
  refine ⟨⟨i,b,fun X => ?_⟩, rfl⟩
  rw [hb]
  simp [k, fiberTI]

public theorem isoAPI : TrimIsoAPI := by
  constructor
  intro R S _ _ m n i naturality mul unit
  obtain ⟨e,he⟩ := extend_ti (F := m.cT) (G := n.cT) m.exactC n.exactC i naturality mul unit
  obtain ⟨k,rfl⟩ := extend_c m n e
  exact ⟨k,he⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trim
