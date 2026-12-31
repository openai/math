module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Color
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds

/-!
# Offset theorem, conclusion
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith}

/-- Properties of the colored emitter tape obtained by spindle offset completion. -/
structure Spindle.Closes (s : Spindle R) (A : Palettes R) (S : Set GField) (r : ℝ) :
    Prop where
  box : s.BoxValid A.P r
  valid : (s.complete A.P r).Valid
  cheap : (s.complete A.P r).Cheap 100
  ev (B) {w} : 0 ≤ w → ((s.complete A.P r).evG B w).range = s.box w B
  color {F} : F ∈ S → (s.color A.P r F).Valid
  cell_ev {F} (B) {w} (Z : Set F.G) : F ∈ S → 0 ≤ w →
    ((s.complete A.P r).evG B w).push ((s.color A.P r F).cell B w Z) =
      s.slot w F (B.bar Z.toFinite.measurableSet)
  refines {F K} (h : F ≤ K) : F ∈ S → K ∈ S →
    (s.color A.P r K).Refines (s.color A.P r F) h
  clustered {F} : F ∈ S → (s.color A.P r F).Clustered (A F)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
