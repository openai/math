module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict

/-! Strict associativity of based maps. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} {R S T U : Arith}

namespace BasedAddMap

variable {F F' : AF C R.B} {G G' : AF C S.B} {H : AF C T.B} {K : AF C U.B}

theorem hext {m n : BasedAddMap F G}
    (h : m.toAddMap = n.toAddMap)
    (hi : ∀ X, HEq (m.ciso X).hom (n.ciso X).hom) : m = n := by
  cases m; cases n; cases h
  congr 1
  exact AI.ext fun X => eq_of_heq (hi X)

variable (m : BasedAddMap F G)

theorem seq_assoc (n : BasedAddMap G H) (p : BasedAddMap H K) :
    (m.seq n).seq p = m.seq (n.seq p) :=
  hext (AddMap.seq_assoc _ _ _) fun X => heq_of_eq (by simp)

theorem seq_id : m.seq (BasedAddMap.id G) = m :=
  hext (AddMap.seq_id _) fun X => heq_of_eq (by simp [Map.id])

theorem id_seq : (BasedAddMap.id F).seq m = m :=
  hext (AddMap.id_seq _) fun X => heq_of_eq (by simp [Map.id])

end BasedAddMap

variable [Tensor C] {F F' : TFun C R.B} {G G' : TFun C S.B} {H : TFun C T.B} {K : TFun C U.B}

namespace BasedTMap

theorem ext_seqData {m n : BasedTMap F G}
    (h : m.toBasedAddMap = n.toBasedAddMap)
    (k : m.toTMap = n.toTMap) : m = n := by
  cases m; cases n; cases h
  dsimp [toTMap] at k
  cases k
  rfl

variable (m : BasedTMap F G)

theorem seq_assoc (n : BasedTMap G H) (p : BasedTMap H K) :
    (m.seq n).seq p = m.seq (n.seq p) :=
  ext_seqData (BasedAddMap.seq_assoc _ _ _) (TMap.seq_assoc _ _ _)

theorem seq_id : m.seq (BasedTMap.id G) = m :=
  ext_seqData (BasedAddMap.seq_id _) (TMap.seq_id _)

theorem id_seq : (BasedTMap.id F).seq m = m :=
  ext_seqData (BasedAddMap.id_seq _) (TMap.id_seq _)

/-- Change endpoints, e.g. along associativity of wire functors, preserving
underlying map. If objects are definitionally equal, components of the comparison
are definitionally unchanged. -/
@[instance_reducible] def copyEnds (h : F = F') (k : G = G') :
    BasedTMap F' G' :=
  m.toTMap.based (m.tiso.copyEnds (by rw [← h]) k)

end BasedTMap

namespace BasedMap

theorem ext_toBasedTMap {m n : BasedMap F G}
    (h : m.toBasedTMap = n.toBasedTMap) : m = n := by
  cases m; cases n; cases h; rfl

variable (m : BasedMap F G)

theorem seq_assoc (n : BasedMap G H) (p : BasedMap H K) :
    (m.seq n).seq p = m.seq (n.seq p) :=
  ext_toBasedTMap (BasedTMap.seq_assoc _ _ _)

theorem seq_id : m.seq (BasedMap.id G) = m :=
  ext_toBasedTMap (BasedTMap.seq_id _)

theorem id_seq : (BasedMap.id F).seq m = m :=
  ext_toBasedTMap (BasedTMap.id_seq _)

/-- Change endpoints. -/
@[instance_reducible] def copyEnds (h : F = F') (k : G = G') :
    BasedMap F' G' where
  toBasedTMap := m.toBasedTMap.copyEnds h k
  rank_eq := m.rank_eq
  deg_eq := m.deg_eq

end BasedMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
