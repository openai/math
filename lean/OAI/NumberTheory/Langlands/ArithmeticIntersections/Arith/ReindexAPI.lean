module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reindexing.Reindex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-! # Existence of reindexing maps -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class ReindexAPI : Prop where
  wide {I J : Type} {U : UFrame I} {V : UFrame J} {R : I → Arith} {S S' L : Arith}
      {s : Map S L} (r : V.Reindex U) (l : ALim U R s)
      (l' : ALim V (fun j => R (r j)) (Map.id S')) :
    ∃ m, Nonempty (Reindexing r l.pass l'.pass m)
  reindex {I J : Type} {U : UFrame I} {V : UFrame J} {R : I → Arith} {S S' L : Arith}
      {s : Map S L} [IsDense S] [Trimmed S] (r : V.Reindex U) (l : ALim U R s)
      (q : Passage V (fun j => R (r j)) S') :
    ∃ m, Nonempty (Reindexing r l.pass q m)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
