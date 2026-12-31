module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Rack
public import OAI.Probability.Langlands.CovarianceProducts
public import OAI.NumberTheory.Langlands.DegreesPair

/-!
# The passive geometry for SR

Part of the interface between pressure and activation. See sr-pressure §23.
We axiomatize a family of spaces with two degrees over racks of markers.
One can append arbitrary blocks with chosen covariance, or drop blocks.
These operations are nondecreasing for both degrees, and commute for disjoint
blocks (we need it when at most one operation is a drop). Inserting a marker
embeds a product with its chart.

Total heat treated separately. Heat, assays with rays, etc. are additional
structures on a Grove.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Probability.Langlands

open Cal

variable {κ : Type} {E : κ → Type}

def Cal.Join.block {a b c : Rack E} (j : Join a b c) (P : Cov.Point a.ι)
    (Q : Cov.Point b.ι) : Cov.Point c.ι :=
  (P.prod Q).reindex j.equiv

namespace SR

/-- Select horizontal (false) or vertical (true). -/
def side {X : Type} [PseudoMetricSpace X] (D : DegreePair X) : Bool → Concave X
  | false => D.h
  | true => D.v

/-- Nondecrease for extended real-valued functions in domain format. -/
def Raises {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : Concave X) (g : Concave Y) (T : X → Y) : Prop :=
  ∀ x ∈ f.dom, T x ∈ g.dom ∧ f x ≤ g (T x)

/-- Grove data. `n` is squared-speed denominator for charts, e.g. d². -/
structure Grove (E : κ → Type) where
  X : Rack E → Type
  [metric (a) : MetricSpace (X a)]
  [cat (a) : CAT0 (X a)]
  [complete (a) : CompleteSpace (X a)]
  o (a) : X a
  d (a) : DegreePair (X a)
  ins {a b c} : Join a b c → X a → Cov.Point b.ι → X c
  drop {a b c} : Join a b c → X c → X a
  n : ℝ

attribute [instance] Grove.metric Grove.cat Grove.complete

/-- Structural laws of passive insertion. -/
structure Grove.Law (G : Grove E) : Prop where
  n_pos : 0 < G.n
  chart {a b c} (j : Join a b c) (x y) (P Q) :
    dist (G.ins j x P) (G.ins j y Q) ^ 2 = dist x y ^ 2 + dist P Q ^ 2 / G.n
  ins_o {a b c} (j : Join a b c) : G.ins j (G.o a) 1 = G.o c
  ins_good {a b c} (j : Join a b c) (P) (i) :
    Raises (side (G.d a) i) (side (G.d c) i) (fun x => G.ins j x P)
  assoc {a b c ab bc t} {j : Join a b ab} {k : Join ab c t}
    {g : Join b c bc} {h : Join a bc t} :
    j.Assoc k g h → ∀ x P Q, G.ins k (G.ins j x P) Q = G.ins h x (g.block P Q)
  drop_ins {a b c} (j : Join a b c) (x) (P) : G.drop j (G.ins j x P) = x
  drop_le {a b c} (j : Join a b c) (x y) : dist (G.drop j x) (G.drop j y) ≤ dist x y
  drop_good {a b c} (j : Join a b c) (i) :
    Raises (side (G.d c) i) (side (G.d a) i) (G.drop j)
  drop_square {a b c ab ac t} {j : Join a b ab} {k : Join ab c t}
    {l : Join a c ac} {m : Join ac b t} :
    j.Square k l m → ∀ x Q, G.drop m (G.ins k x Q) = G.ins l (G.drop j x) Q

/-- Analytic controls, including slopes at origins. -/
structure Grove.Capped (G : Grove E) (C : ℝ) : Prop where
  reserve (a) : (G.d a).HasReserve 0
  mem (a) : G.o a ∈ (G.d a).dom
  zero (a) (i) : side (G.d a) i (G.o a) = 0
  upper (a) (i) {x} : x ∈ (side (G.d a) i).dom → side (G.d a) i x ≤ C * dist x (G.o a)

end SR
end OAI.NumberTheory.Langlands.BlochKato
