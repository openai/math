module

public import OAI.AlgebraicGeometry.ZilberPink.Degree
public import OAI.AlgebraicGeometry.ZilberPink.AG.Imm
public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleCoord
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotient

/-!
# Compactification

An SNC compactification of a PeriodQuotient.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open AG

variable {s : PureDomain}

/-- Good local SNC coordinates on a variety T with interior `X`. -/
structure GoodChart {T I : Type} [Var T] [Finite I] (X : Set T)
    (z : T → I → ℂ) (b : Finset I) (x : T) : Prop where
  coord : EtaleCoord z x
  mem : ∀ᶠ y in znhds x, y ∈ X ↔ ∀ i ∈ b, z y i ≠ 0

/-- A compactification with simple normal crossings. -/
structure SNCModel (V : PeriodQuotient s) where
  T : Type
  [inst : Var T]
  smooth : _root_.AlgebraicGeometry.Smooth (model T).π
  u : V.X → T
  openImm : OpenImm u
  dense : DenseRange u
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  j : T → CP ι
  closedImm : ClosedImm j
  snc (x) : ∃ (I : Type) (_ : Fintype I), ∃ z, ∃ (b : Finset I),
    GoodChart (range u) z b x

attribute [instance] SNCModel.inst SNCModel.fin SNCModel.dec

variable {V : PeriodQuotient s} (C : SNCModel V)

namespace SNCModel

/-- Projection. -/
def p (d : s.D) : C.T := C.u (V.p d)

/-- Good local SNC coordinates. -/
abbrev Chart {I : Type} [Finite I] (z : C.T → I → ℂ) (b : Finset I) (x : C.T) :=
  GoodChart (range C.u) z b x

/-- Good chart throughout a q-open set. -/
structure QChart [QForm C.T] {I : Type} [Finite I]
    (z : C.T → I → ℂ) (b : Finset I) (x : C.T) : Prop where
  qmorphAt : QMorphAt z x
  eventually_chart : ∀ᶠ y in qnhds x, C.Chart z b y

/-- Everything over qbar. -/
structure Rational [QForm V.X] [QForm C.T] : Prop where
  u : QMorph C.u
  j : QMorph C.j
  snc (x) : ∃ (I : Type) (_ : Fintype I), ∃ z, ∃ (b : Finset I),
    C.QChart z b x

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
