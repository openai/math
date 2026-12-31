module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Gusset
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Resolution
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Peep
public import OAI.NumberTheory.Langlands.Price.Scan

/-! # Bounded cargo on board -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]

open Filter Bench

namespace Plan

/-- Bounded wire family repeated on the voyage. -/
structure Cargo (x : Plan s) where
  X : x.Y → K
  baseBound : ∃ b, ∀ᶠ i in x.y.f, x.home.rank (X i) ≤ b
  vertical : ∃ b, ∀ᶠ i in x.y.f, s.D.W.rank (s.root (X i)) ≤ b
  eastBound : ∃ b, ∀ᶠ i in x.y.f, x.east.rank (X i) ≤ b

namespace Cargo
variable {x : Plan s}
omit [Serre.Available.{0}]

abbrev base (A : x.Cargo) : thread x.y x.base.waters :=
  ⟨fun i => x.home.wires (A.X i), A.baseBound⟩

abbrev horizon (A : x.Cargo) : thread x.y x.horizon.waters :=
  ⟨fun i => x.east.wires (A.X i), A.eastBound⟩

abbrev above (A : x.Cargo) {I : Type} {V : UFrame I} (b : x.y.Branch V) :
    thread V (fun _ => s.D.bench) :=
  ⟨fun i => wires s (A.X (b.base i)), A.vertical.imp fun _ h => b.tendsto.eventually h⟩

abbrev slow (A : x.Cargo) : thread x.tide.slow x.slow.waters :=
  A.above x.tide.thin

abbrev late (A : x.Cargo) : thread x.tide.late x.late.waters :=
  A.above x.tide.blade

abbrev rank (A : x.Cargo) (i) := s.D.W.rank (s.root (A.X i))

end Cargo
end Plan
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

/-! # Fitting the gusset for the thin crossing -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]

open PIT

namespace Chart
variable {x : Plan s}
  (z : Chart x) (h : x.Helm)

/-- Choose any gust on the Thin leg. -/
abbrev Gust :=
  (h.thin.projector z.p.F z.m z.m.slow).Gusset z.p.c
    (x.base.screen x.y z.p.F z.m)
    (x.slow.screen x.tide.slow z.p.F z.m.slow)
    (z.thin h)

variable {z h} {a : x.Flag}

abbrev Live.cleat (l : z.Live a) (A : x.Cargo) :
    ((x.base.lot x.y z.p.F z.m).core.seeds z.p.F.plainHead.eff).Obj :=
  (⟨a.skiff.grain A.X,
      (l.base.with z.p.F.plainHead.eff A.base).1.property⟩, a.skiff.yaw)

def Gust.launch (g : z.Gust h) (l : z.Live a) (A : x.Cargo)
    {Z : z.base.C.Obj} (t : l.base.obj A.base ⟶ Z) :
    l.slow.obj A.slow ⟶ (z.thin h).obj Z :=
  g.shoot (i := l.cleat A) t

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

/-! # The alarm that would persist after the Thin crossing -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Diagonal Confluence Filter Bench

structure Budget where
  k : ℝ
  M : ℝ
  δ : ℝ
  α : ℝ
  lo : ℝ
  hi : ℝ

namespace Budget

/-- Reserved depth (small width). -/
abbrev depth (q : Budget) (t : ℝ) := q.α * t

structure Valid (q : Budget) : Prop where
  nn : 0 ≤ q.k
  max_nn : 0 ≤ q.M
  left : -3 / 4 ≤ q.lo
  right : q.hi ≤ -1 / 4
  res : Energy.Resolution q.lo q.hi q.δ q.M q.α

end Budget

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

namespace Chart
variable {x : Plan s} {z : Chart x} {a : x.Flag} {h : x.Helm}

/-- A discrepancy in the Slow slot, after sending a given outgoing arrow
to Slow by Thin, with given gusset. -/
structure Alarm (q : Budget) (g : z.Gust h) (l : z.Live a) (u : z.slow.Rate)
    (P B : x.Cargo) where
  bound : ∀ᶠ i in x.y.f, q.k * P.rank i ≤ q.M
  Z : z.base.C.Obj
  t : l.base.obj B.base ⟶ Z
  narrow : ∃ b < 1 / 8, z.slow.price.Ioc (-(1 / 8)) b ((z.thin h).obj Z)
  f : Thread.Arr P.slow B.slow
  hf : Thread.Supported x.slow.portside f
  n : Thread.Arr P.slow P.slow
  hn : Thread.Supported x.slow.portside n
  mark : ∀ᶠ i in x.tide.slow.f, Marked s.D.W (X := s.root (P.X i.1)) (Y := s.root (P.X i.1))
    (x.width i.2) ((x.width i.2 : ℝ) - q.depth (x.width i.2)) (n i)
  detect : ∀ b ∈ Set.Ioo q.lo q.hi,
    z.slow.price.readIm u b (l.slow.map _ _ n hn ≫ l.slow.map _ _ f hf ≫ g.launch l B t)
      ≤ -(q.δ * q.α)

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
