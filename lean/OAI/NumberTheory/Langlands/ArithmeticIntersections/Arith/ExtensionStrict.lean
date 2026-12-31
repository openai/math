module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.FunctorStrict

/-! Strict associativity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S T U : Arith}

namespace AddMap

theorem hext {m n : AddMap R S} (hc : m.c = n.c) (hg : m.g = n.g)
    (hf : HEq m.fiber n.fiber) : m = n := by
  cases m; cases n
  cases hc; cases hg; cases hf
  rfl

theorem seq_assoc (m : AddMap R S) (n : AddMap S T) (p : AddMap T U) :
    (m.seq n).seq p = m.seq (n.seq p) :=
  hext rfl rfl (heq_of_eq (AI.ext fun X => by simp))

theorem seq_id (m : AddMap R S) : m.seq (Map.id S).toAddMap = m :=
  hext rfl rfl (heq_of_eq (AI.ext fun X => by simp [Map.id]))

theorem id_seq (m : AddMap R S) : (Map.id R).toAddMap.seq m = m :=
  hext rfl rfl (heq_of_eq (AI.ext fun X => by simp [Map.id]))

end AddMap

namespace TMap

theorem ext_seqData {m n : TMap R S} (h : m.toAddMap = n.toAddMap)
    (hc : m.cT = n.cT) (hg : m.gT = n.gT) : m = n := by
  have hc : HEq m.tc n.tc := by
    change HEq m.cT.monoidal n.cT.monoidal
    rw [hc]
  have hg : HEq m.tg n.tg := by
    change HEq m.gT.monoidal n.gT.monoidal
    rw [hg]
  cases m; cases n
  cases h; cases hc; cases hg
  rfl

theorem seq_assoc (m : TMap R S) (n : TMap S T) (p : TMap T U) :
    (m.seq n).seq p = m.seq (n.seq p) :=
  ext_seqData (AddMap.seq_assoc _ _ _)
    (m.cT.seq_assoc n.cT p.cT) (m.gT.seq_assoc n.gT p.gT)

theorem seq_id (m : TMap R S) : m.seq (Map.id S).toTMap = m :=
  ext_seqData (AddMap.seq_id _) m.cT.seq_id m.gT.seq_id

theorem id_seq (m : TMap R S) : (Map.id R).toTMap.seq m = m :=
  ext_seqData (AddMap.id_seq _) m.cT.id_seq m.gT.id_seq

/-- Transport an isomorphism, e.g. along associativity. If objects are
definitionally equal, components are unchanged definitionally. -/
@[instance_reducible] def Iso.copyEnds {m n m' n' : TMap R S} (i : Iso m n)
    (h : m = m') (k : n = n') : Iso m' n' where
  c := i.c.copyEnds (congrArg _ h) (congrArg _ k)
  g := i.g.copyEnds (congrArg _ h) (congrArg _ k)
  fiber := by cases h; cases k; exact i.fiber

end TMap

namespace Map

theorem ext_toTMap {m n : Map R S} (h : m.toTMap = n.toTMap) : m = n := by
  cases m; cases n; cases h; rfl

theorem seq_assoc (m : Map R S) (n : Map S T) (p : Map T U) :
    (m.seq n).seq p = m.seq (n.seq p) :=
  ext_toTMap (TMap.seq_assoc _ _ _)

theorem seq_id (m : Map R S) : m.seq (id S) = m :=
  ext_toTMap (TMap.seq_id _)

theorem id_seq (m : Map R S) : (id R).seq m = m :=
  ext_toTMap (TMap.id_seq _)

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
