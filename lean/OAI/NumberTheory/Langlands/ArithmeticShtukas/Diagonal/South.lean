module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.FFV

/-!
# Sampling as survey; realm forecast protocol
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {L : T.Lock} {J : Type} [Finite J]

/-- The survey belonging to the specified fog sampling. -/
def Sampling.breeze {I : Type} {U : UFrame I} (s : Sampling L M J U) :
    Breeze M (L.prod (Option J)) where
  I := I
  U := U
  site i :=
    { C := s.song.C
      V := s.song.V
      lamp := s.lamp i
      picked := s.pickup i
      scale := s.Q i
      pos := s.pos i
      mass := fun X => (s.route_rank i X.op).trans
        (((L.prodSub _).incl.mass_eq X).trans (Tower.ProductLaws.mass ..)).symm }

variable {G H : Stock B.R.N.op (Slots.store κ)}
open ArithmeticIntersections

/-- Extra prediction used only at one valid survey. Masked slot crossing,
when the tape width is broad; in V. -/
def Masked (A : T.Atlas) (x y : J)
    (g : Console M.op (L.prod J).op G) {E : Cloud} {F : TFun B.R.N.op E.N}
    (w : Weather G H E F) : Prop :=
  ∃ k : ℝ,
  ∀ {i j : Box (1/50)}, j.band = i.band → j.age < i.age →
  ∀ {s : Set T.K} (hs : MeasurableSet s),
    (∀ a ∈ L.H, ∀ b, b*a ∈ s ↔ b ∈ s) →
  ∀ {c}, k * i.age < c →
  ∀ (hc : (A.tape.T c).Neutral) (p q : L.unary.pred hc.inN),
  L.ambient p = A.label.kernel c (i.bar hs) →
  L.ambient q = A.label.kernel c (j.bar hs) →
  ∀ {d : ℝ}, 0 < d → d < (i.age - j.age) * i.band.lower →
    w.cut d (Weather.bare g (L.axis x q)) ≤ w.cut d (Weather.bare g (L.axis y p))

variable [Serre.Available.{0}] [Brew] {J' : Type} [Finite J']

/-- Survey properties in relation to a reference `w`.
All these fields are logically independent goals;
`masked` can use the canonical unit motion sampling. -/
structure South (A : T.Atlas) (x : Option J) (y : J)
    (i : J' ↪ Option J) (r : (L.prod (Option J)).Spec (L.prod J'))
    (g : Console M.op (L.prod (Option J)).op G)
    (h : Console M.op (L.prod J').op H)
    {E : Cloud} {F : TFun B.R.N.op E.N}
    (w : Weather G H E F) : Prop where
  reads {I : Type} {U : UFrame I} {s : Sampling L M J U} (hs : s.Good A x y) :
    s.breeze.Reads r (L.reindex i)
  vouched : w.Vouched w
  pair {I : Type} {U : UFrame I} {s : Sampling L M J U} (hs : s.Good A x y)
      {w'} (hw' : s.breeze.Forecast g h r (L.reindex i) w') :
    w.Vouched w'
  masked {song : Audio L} (hs : song.Good A) (l : Lantern M song.V) :
    ∃ (I : Type) (U : UFrame I) (s : Sampling L M J U), s.Good A x y ∧
      ∀ w', s.breeze.Forecast g h r (L.reindex i) w' →
        Masked A x (some y) g w'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
open FundamentalCurve

class SouthKit : Prop where
  meridian [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
      {B : Base} [B.R.NeutralTensor] [B.Valid]
      {T : Tower B} [T.ProductLaws] [Evaluators T.K] [T.Valid] [SecondCountableTopology T.K]
      {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
      {G H : Stock B.R.N.op (Slots.store κ)} [G.Sound] [H.Sound]
      {L : T.Lock} {J J' : Type} [Finite J] [Finite J']
      {g : Console M.op (L.prod (Option J)).op G}
      (h : Console M.op (L.prod J').op H)
      (A : T.Atlas) [A.Valid] [A.Unit]
      {x : Option J} {y : J} {i : J' ↪ Option J}
      {r : (L.prod (Option J)).Spec (L.prod J')}
      (hr : Hinge x (some y) i r)
      {E : Cloud} {F : TFun B.R.N.op E.N}
      {w : Weather G H E F} (hw : TrueNorth x (some y) g w) :
    South A x y i r g h w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
