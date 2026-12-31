module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Iced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.LiteralWings
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.RampAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Places
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Sample

/-!
# Boundary comparison

Statement of simultaneous availability of wings. The comparison rules
for all signed expressions then apply (`InsignOps`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands

open Arith Mixed Reel

/-- For any choice of vertex neighborhoods, jointly:

* literal generators on them and on trunk (`HasLiterals.insign`);
* all prescribed ramps at this evaluation. -/
def Boundary [GenericKit.{0}] [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}]
    {B : Base} (s : Spindle B.R)
    {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p} (D : Chamber a)
    (e : (B.prime p).Eval)
    {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
    [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]
    {r : RowFun B.R.B (FB N)}
    (f : e.system.Embedding ((FB.system N).pull r))
    (q : Shelf p (BF N)) : Prop :=
  ∀ U, (∀ v ∈ D.box.bd, v ∈ U v) → (∀ v ∈ D.box.bd, IsOpen (U v)) →
  ∃ W : Wings D.box (FB.system N), W.U = U ∧ W.HasLiterals q (Study.line (C p)) ∧
    ∀ L : Belt p s, L.Fits a → e.Picks (B.place L.b.F (.finite L.b.v)) → ∀ hx,
      W.Iced D.center_mem (fun i =>
        (r.row (L.X.row hx)).asCell (f (D.frozen (L.static e hx) i)))

/-- Simultaneous mixed systems afford boundary comparisons in every
chamber and every scalar evaluation model. -/
def BoundaryPrinciple : Prop :=
  ∀ [GenericKit.{0}] [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}]
    {B : Base} [Full B.R] [B.Regular] [SlopeTensor B.R]
    {T : PlaceTower} {s : Spindle B.R} {d : Flow B s} {A : Archive B}
    {p : Nat.Primes} [IsAlgClosed (C p)],
    s.Valid B.pal Set.univ 1 → d.Good T → A.Valid →
    Marking.JointAt (d.marking T ⊔ A.marking) p →
    letI := (A p).central
    ∀ {a : Params p} (D : Chamber a) (e : (B.prime p).Eval)
      {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
      [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]
      {F : STFun (B.prime p).Tors N} (h : F.LocalTensor) (k : ∀ X, len N (F X) = e.length X),
    (FB.system N).Convolution →
      Boundary s D e (h.emb e k) ((A p).shelf.sample h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
