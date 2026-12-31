module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.FFV
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Score

/-!
# Vertical specialization API

Split y away from x in the child `Lock` product, using the
residue at address 1. Assume single-slot amplifications (`M`,
reservoir of colors in `κ`, base pack in AJ orientation).
Both stocks in V. The audio+lantern enabling Day asks only for one donor;
FFV applies to samplings at *any* donor satisfying the hypotheses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve

variable [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
  {σ : SpoolData B.R.N.op}
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {G H : Stock B.R.N.op (Slots.store κ)}
  {L : T.Lock} {J J' : Type} [Finite J] [Finite J']

/-- All properties together. `r` is the passive tie (AJ). -/
structure Winter
    (g : Console M.op (L.prod (Option J)).op G)
    (h : Console M.op (L.prod J').op H)
    (wt : UnitWeight σ) (A : T.Atlas)
    (x : Option J) (y : J) (i : J' ↪ Option J)
    (r : (L.prod (Option J)).Spec (L.prod J'))
    {s : Stage σ (Slots.store κ)} (k : Sky s G H) : Prop where
  residue {X} (p : (L.prod (Option J)).pred X) :
    (L.prodSub (Option J)).incl (L.reindex i (r.sp p)) =
      T.residue (some y) x 1 ((L.prodSub (Option J)).incl p)
  back {X} (p : (L.prod J').pred X) :
    r.sp (L.reindex i p) = p
  turn (j) (hj : i j = x) {X} (p : L.unary.pred X) :
    r.sp (L.axis (some y) p) = L.axis j p
  tie : (g.tie h r.op (L.reindex i).op).Laws
  sky : k.Laws (g.tie h r.op (L.reindex i).op)
  ffv : k.FFV g wt A x y
  scored : ∃ motif, Nonempty (s.Score motif)
  day (w : Audio L) : w.Good A → Nonempty (Lantern M w.V) → k.Daylight

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
open FundamentalCurve

class API : Prop where
  winter [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.ProductLaws] [Evaluators T.K] [T.Valid] [SecondCountableTopology T.K]
    {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
    {G H : Stock B.R.N.op (Slots.store κ)} [G.Sound] [H.Sound]
    {L : T.Lock} {J J' : Type} [Finite J] [Finite J']
    (g : Console M.op (L.prod (Option J)).op G)
    (h : Console M.op (L.prod J').op H)
    {σ : SpoolData B.R.N.op} (wt : UnitWeight σ)
    (A : T.Atlas) [A.Valid] [A.Unit]
    (x : Option J) (y : J) (hx : x ≠ some y)
    (i : J' ↪ Option J) (hi : ∀ j, j ∈ Set.range i ↔ j ≠ some y) :
    ∃ r, ∃ (s : Stage σ (Slots.store κ)) (k : Sky s G H), Winter g h wt A x y i r k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
