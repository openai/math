module

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.Space
public import OAI.NumberTheory.Langlands.AG.QcqsScheme.Qcqs
public import OAI.NumberTheory.Langlands.AG.LinePic

/-! Ampleness descends through perfection. -/

public section

namespace OAI.NumberTheory.Langlands.AG
open Space QC

class PerfectAmpleAPI : Prop where
  power {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} [QcqsScheme X] (L : Line (X.perfection p)) :
    ∃ n : ℕ, ∃ M : Line X, (M.pull (perfection.proj p X)).cls = (L.pow (p^n)).cls
  ample {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} [QcqsScheme X] (L : Line X) :
    Ample (L.pull (perfection.proj p X)) ↔ Ample L
  qp {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} [QcqsScheme X] (hf : FiniteType (toPt X))
    (L : Line (X.perfection p)) (ha : Ample L) :
    QP X

end OAI.NumberTheory.Langlands.AG
