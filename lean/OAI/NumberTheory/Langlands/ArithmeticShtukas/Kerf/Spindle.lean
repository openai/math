module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Friendly
public import OAI.NumberTheory.Langlands.LatticeModifications.KerfNoon
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Oar
public import OAI.NumberTheory.Langlands.Price.Scan

/-!
# The spindle

Input data for Last narrowing. Remember only the one positive
X seed and packet earning a given λ-test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

abbrev W₁ : Win := ⟨1, by norm_num⟩

/-- Static choices, with one-reel-per-width data. -/
structure Spindle (K : Ac.{0}) [Tensor K] {I : Type} (S : Theme I) (M : Type) where
  -- station
  R : River I
  x : CloudYears K S R.A
  U : UFrame I
  F : Face
  G : Face
  center : G → ℂ
  m : S.Records
  c : Perch (x.years W₁) U F G m
  -- recipes
  recipe (w : Win) : Recipe U ((x.years w).lamp m) M
  Ω : M
  -- chosen lease
  v : Grain (x.noon.machine m).N
  p : Sheet (x.noon.machine m).N Idle
  moon : Aglet I
  grownX : ((x.noonAt c.A).noonHedge m U F).Grown v
  grownY : ((x.noonAt c.B).noonHedge m U G).Grown (moon.root _)
  clear : ((x.noonAt c.B).noonHedge m U G).Open
  -- coefficient bound (also follows via lease)
  bounded : ∃ z : ℝ, ∀ᶠ i in U.f, (R.bench i).rank
    ((x.noon.machine m).value
      (Freight.stack ((x.noonAt c.A).stamp m F).batch v.box p.box) i) ≤ z

namespace Spindle

variable (d : Spindle K S M)

abbrev wr := d.R.thread d.U
abbrev gear := d.x.noon.machine d.m

abbrev sceneryX := d.x.noonAt d.c.A
abbrev sceneryY := d.x.noonAt d.c.B

abbrev hedgeX := d.sceneryX.noonHedge d.m d.U d.F
abbrev hedgeY := d.sceneryY.noonHedge d.m d.U d.G
abbrev seedsX := d.sceneryX.noonSeeds d.m d.U d.F
abbrev seedsY := d.sceneryY.noonSeeds d.m d.U d.G

abbrev perch (w : Win) : Perch (d.x.years w) d.U d.F d.G d.m :=
  ⟨⟨d.c.A,d.c.B,d.c.gap,d.c.gapX⟩⟩

abbrev seed (w : Win) : (d.perch w).seed := ⟨_,d.grownX⟩

abbrev stamp := Freight.stack (d.sceneryX.stamp d.m d.F).batch d.v.box d.p.box

abbrev box : d.wr := ⟨d.gear.value d.stamp,d.bounded⟩

abbrev X (w : Win) := (d.perch w).X
abbrev Y (w : Win) := (d.perch w).Y

abbrev seedX (w : Win) : (d.X w).Obj := (d.perch w).Xgen (d.seed w)

abbrev sat : d.seedsY.Obj := (⟨_,d.grownY⟩,0)

abbrev price (w : Win) : Price (d.Y w).triCat := (d.perch w).vY.P.price d.center

abbrev pole (w : Win) : d.seedsY.Rep (d.Y w).Obj :=
  Stand.gen (d.perch w).ey d.U d.G d.m

open Bench Thread

abbrev loaded (a : d.wr) : d.seedsY.Obj := Hedge.loaded d.sat a

abbrev r : Lot d.R := d.hedgeY.region

abbrev sk (w : Win) (a : d.wr) : (d.Y w).Obj :=
  (d.pole w).obj (d.loaded a)

abbrev skim (w : Win) (a b : d.wr) (f : Arr a b) (hf : Supported d.r f) :
    d.sk w a ⟶ d.sk w b :=
  (d.pole w).map (d.clear.load d.sat a b f hf)

abbrev trolley (w : Win) (lx ly : Qty → Prop) : Trolley (d.perch w) M :=
  ⟨lx,ly,d.recipe w,d.Ω,d.moon⟩

variable [GeneralizedBooleanAlgebra M]

structure Reel (w : Win) where
  lx : Qty → Prop
  ly : Qty → Prop
  ok : (d.perch w).program.ok d.p
  s : Nick M (d.X w) (d.Y w)
  hot : lx (d.v.width + d.p.tag.width)
  glad : (d.trolley w lx ly).Friendly s ⟨d.p,ok⟩
  yy : (d.Y w).Obj → ℝ

abbrev Stock := ∀ w, d.Reel w

namespace Reel

variable {d} {w : Win} (l : d.Reel w)

abbrev t := d.trolley w l.lx l.ly
abbrev px : (d.perch w).tX.Packet := ⟨_,l.ok⟩
abbrev row := l.s.eval (d.seedX w)
abbrev target := l.row.tgt
abbrev lease : l.t.LeaseY (d.seed w) l.px l.row := l.glad.lease _ l.hot

abbrev rent : l.row.src ≅ d.sk w d.box := l.lease.iso

abbrev bolt : d.sk w d.box ⟶ l.target := l.rent.inv ≫ l.row.cash d.Ω

abbrev badge (a : d.wr) : Kerf.Badge d.R d.U d.r a d.box where
  target := l.yy l.target
  read n hn f hf b := (d.price w).readIm l.yy b
    (d.skim w _ _ n hn ≫ d.skim w _ _ f hf ≫ l.bolt)

end Reel
end Spindle

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
