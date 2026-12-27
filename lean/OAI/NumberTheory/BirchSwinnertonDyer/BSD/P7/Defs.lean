module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Diag

/-!
# Uniform error bounds
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
open SharedCat
universe u

/-- Uniform transport bound on the far graph. -/
def TransportBound (p : Plan) (n : ℕ) (h ε : ℝ) : Prop :=
  ∀ {Y Z : Type} [Fintype Y] [Fintype Z]
    {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {s : Source p n Y}
    {g : Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)}
    (_ : Far s g)
    (D : Diagram g X)
    (A : Arena X (p.Strings n) (p.score n)) (t : ℝ), |t| ≤ h →
    |cost h t (A.bySide h D.S (fun y => (s.initial y).fst)) -
      cost h t (A.bySide h D.S (fun y => (s.finish y).fst))| ≤ ε

noncomputable section

variable {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Ω : Type} {n : ℝ}
variable {I J Y Z : Type} [Fintype Y] [Fintype Z] {δ : ℝ} {g : Bip I J Y Z δ}

def Diagram.edges (D : Diagram g X) (i : I) (j : J) (x : Y × Z) :=
  D.E (i,x.1) (j,x.2)

/-- Cost for observations refined from sources to edges. -/
def Arena.edgeCost [Fintype I] (A : Arena X Ω n) (h t : ℝ) (D : Diagram g X) (j : J)
    (o : I × Y → Obs Ω) :=
  cost h t (A.bySide h (fun y : I × (Y × Z) => D.edges y.1 j y.2) (fun y => o (y.1,y.2.1)))

end

/-- Uniform shear bound on the near graph. -/
def ShearBound (p : Plan) (n : ℕ) (h ε : ℝ) : Prop :=
  ∀ {Y Z : Type} [Fintype Y] [Fintype Z]
    {X : Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {s : Source p n Y}
    {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
    (G : Near s g)
    (D : Diagram g X)
    (A : Arena X (p.Strings n) (p.score n)) (t : ℝ), |t| ≤ h →
    |cost h t (A.bySide h D.S (fun y => (s.finish y).fst)) -
      cost h t (A.bySide h D.S (fun y => (s.reference y).fst))| ≤ ε ∧
    |A.edgeCost h t D 0 (fun y => (s.reference y).fst) -
      A.edgeCost h t D 0 (fun y => (G.ideal y).fst)| ≤ ε

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
