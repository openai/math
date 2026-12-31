module

public import OAI.NumberTheory.Langlands.Requests
public import OAI.NumberTheory.Langlands.MixedMaxAPI

/-!
# API: synchronized generic data, ready for height maximization

Internal interface for Paper 1 Q:realize.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open LMS

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} [Fintype I]

/-- Input for max and linearization. -/
structure Conductor (T : I → LMS C) (w : I → ℝ) where
  G : LMS C
  cone : G.Cone
  pure : G.Pure
  sun (i) : G.Solar (T i)
  k : G.Section
  bounded (A) : IsScalarBound 0 (k A)
  q : G.Quotes
  gen : q.Generates
  budget : q.Budget w sun k Finset.univ

variable {B : SG.{0,0}} {L : LabelCat C B} [L.Law] {S : LMS C}
  {M T : I → LMS L.cat}

/-- Synchronized generic data and payload. -/
structure Assembly (req : Requests L M)
    (e : ∀ i, S.Embedding ((M i).pull L.inclR))
    (p : S.Section) (R : ∀ i, (M i).Solar (T i)) where
  c : Conductor T 1
  j (i) : c.G.Embedding (M i)
  old : S.Embedding (c.G.pull L.inclR)
  old_comm (i) {A} (x : S A) : j i (old x) = e i x
  sun (i) {A} (x : c.G A) : c.sun i x = R i (j i x)
  k_old (A) : c.k (L.inclR.row A) = old (p A)
  k_sensor (s) : c.k (L.sensorRow s) = 0
  hit {s X r} (hx : req.cap s X r) :
    ∃ x, c.q.cap x r ∧ ∀ i, j i x = X i

class AssemblyAPI : Prop where
  exists_assembly
    {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} [Fintype I] [Nonempty I]
    {B : SG.{0,0}} {L : LabelCat C B} [L.Law] {M T : I → LMS L.cat} [∀ i, (M i).Cone]
    {S : LMS C} [S.Cone] [S.Pure]
    {req : Requests L M} {e : ∀ i, S.Embedding ((M i).pull L.inclR)}
    {p : S.Section} {R : ∀ i, (M i).Solar (T i)}
    (gen : S.Generates (fun x => S.Split x))
    (bounded : ∀ A, IsScalarBound 0 (p A)) (b : req.Budget e p.val R) :
    Nonempty (Assembly req e p R)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
