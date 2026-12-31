module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.Slots

/-!
# Reference forecast
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {J J' : Type} [Finite J] [Finite J']

/-- A residue tie, passive. -/
structure Hinge {L : T.Lock} (x y : J) (i : J' ↪ J)
    (r : (L.prod J).Spec (L.prod J')) : Prop where
  ne : x ≠ y
  range (j) : j ∈ Set.range i ↔ j ≠ y
  residue {X} (p : (L.prod J).pred X) :
    (L.prodSub J).incl (L.reindex i (r.sp p)) =
      T.residue y x 1 ((L.prodSub J).incl p)
  back {X} (p : (L.prod J').pred X) : r.sp (L.reindex i p) = p
  turn (j) (hj : i j = x) {X} (p : L.unary.pred X) :
    r.sp (L.axis y p) = L.axis j p

variable {L : T.Lock} {κ : Type}
    {M : PackOn (Slots.book κ) B.R.N}

structure North (x y : J) (i : J' ↪ J)
    (r : (L.prod J).Spec (L.prod J')) (b : Breeze M (L.prod J)) : Prop where
  hinge : Hinge x y i r
  reads : b.Reads r (L.reindex i)
  long : b.Long
  trace {V : B.R.N → Type} {I : Type} {X} {d : ℝ} (hd : 0 < d)
      (t : PPTrial V I X) (p : ∀ {Y}, V Y → (L.prod J).pred Y) (a : I → ℝ) :
    Tendsto (fun j => (b.site j).val d t p a) b.U.f
      (𝓝 ((T.diagRead y x 1 d).val t (fun j => (L.prodSub J).incl (p j)) a))

variable {G H : Stock B.R.N.op (Slots.store κ)} {E : Cloud}
    {F : TFun B.R.N.op E.N}

/-- The passive trace formula, in an arbitrary weather. -/
def TrueNorth (x y : J) (g : Console M.op (L.prod J).op G) (w : Weather G H E F) : Prop :=
  ∀ {V : B.R.N → Type} {I : Type} {X} {d : ℝ}, 0 < d →
  ∀ (t : PPTrial V I X) (p : ∀ {Y}, V Y → (L.prod J).pred Y) (a : I → ℝ),
    w.trace g d t p a = (T.diagRead y x 1 d).val t (fun j => (L.prodSub J).incl (p j)) a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
open FundamentalCurve

class NorthKit : Prop where
  polar [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
      {B : Base} [B.R.NeutralTensor] [B.Valid]
      {T : Tower B} [T.ProductLaws] [T.Valid] [SecondCountableTopology T.K]
      {κ : Type} (M : PackOn (Slots.book κ) B.R.N)
      (L : T.Lock) {J J' : Type} [Finite J] [Finite J']
      (hm : M.Small (L.prod J).mass)
      (x y : J) (hx : x ≠ y) (i : J' ↪ J) (hi : ∀ j, j ∈ Set.range i ↔ j ≠ y) :
    ∃ r, ∃ b : Breeze M (L.prod J), North x y i r b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
