module

public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Seed-level spectator carriage -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Graph

open scoped Ac

/-- Raw spectator rules on vertices and edges; no coherence requested. -/
structure Carriage (Q : Graph) (A : Ac) where
  sit : Q.Obj → A → Q.Obj
  edge {x y} (f : Q.edge x y) (a : A) : Q.edge (sit x a) (sit y a)
  push (x) {a b} (f : Mor a b) : Q.edge (sit x a) (sit x b)

variable {A B : Ac} {Q : Graph}

/-- Pulling back the rules to smaller spectators. -/
abbrev Carriage.restrict (r : Q.Carriage A) (f : AF B A) : Q.Carriage B where
  sit x b := r.sit x (f b)
  edge g b := r.edge g (f b)
  push x _ _ h := r.push x (f.map h)

end OAI.NumberTheory.Langlands.DG.Graph
