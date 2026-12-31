module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Beat

/-! # Rates on the vertical voyage -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]

variable {x : Plan s}

abbrev Pier.Valid {I : Type} {T : Theme I} (P : Pier K T) (w : P.Rate) :=
  IsCharge (C := P.C.triCat) w

namespace Chart
variable (z : Chart x)

/-- Conservation on two sides of the crossing.
This is enough to prove quiet on the Thin side. -/
structure Calm (h : x.Helm) (u : z.slow.Rate) (v : z.late.Rate) : Prop where
  valid : z.late.Valid v
  replay (X) : v ((z.replay h).obj X) = u X
  still (X) : v ((z.intern h).obj X) = 0

abbrev songbook :=
  Lab.Catalog.family (L := z.p.F.cone) x.tide.rows fun i => (z.row i).venue

abbrev sample : z.fast.C ⟶ z.songbook.book.C :=
  z.depot.scan x.late x.tide.sampler z.p.F z.m.fast

abbrev Choir :=
  x.late.Choir x.tide.sampler x.lateKey z.p.schedule z.p.F z.m.fast

/-- The carried rates. -/
structure Fees where
  slow : z.slow.Rate
  late : z.late.Rate
  fast : z.fast.Rate
  port : ∀ d, (z.port d).Rate

namespace Fees
open Filter
open scoped Topology

variable {z} (f : z.Fees)

abbrev row (i : x.tide.Rows) : (z.row i).Rate := f.port _

structure Priced (h : x.Helm) : Prop where
  calm : z.Calm h f.slow f.late
  valid (d) : (z.port d).Valid (f.port d)
  par (d X) : |f.port d X| ≤ (z.port d).price.mass X
  sample :
    ∃ v : z.songbook.book.C.Obj → ℝ,
      IsCharge (C := z.songbook.book.C.triCat) v ∧
      (∀ X : z.songbook.bup.pre.Obj,
        Tendsto (fun i => f.row i (X.1 i)) x.tide.rows.f
          (𝓝 (v (z.songbook.bup.ob X)))) ∧
      (∀ X, v (z.sample.obj X) = f.fast X)

end Fees
end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

/-! # The crew's licenses for the vertical voyage -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open PIT Filter
variable {x : Plan s}

namespace Plan

/-- A skiff to be repeated. -/
structure Flag (x : Plan s) where
  skiff : Skiff x.Y Idle

namespace Flag
variable (a : x.Flag)

abbrev slow : Skiff x.tide.Slow Idle :=
  ⟨fun i => a.skiff.w i.1, a.skiff.width, a.skiff.yaw⟩
abbrev late : Skiff x.tide.Late Idle :=
  ⟨fun i => a.skiff.w i.1, a.skiff.width, a.skiff.yaw⟩
abbrev fast : Skiff x.tide.Late Idle :=
  ⟨fun i => a.skiff.w i.2.2.2.2, a.skiff.width, a.skiff.yaw⟩
end Flag
end Plan

namespace Chart
namespace Fees
variable {z : Chart x} (f : z.Fees) (a : x.Flag)

abbrev fore : Buoy z.p x.late x.tide.late :=
  ⟨z.m.late, a.late, f.late⟩

abbrev aft : Buoy z.p x.late x.tide.late :=
  ⟨z.m.fast, a.fast, f.fast⟩

end Fees

variable (z : Chart x)

/-- Visibility credentials of the crew. -/
structure Live (a : x.Flag) : Prop where
  base : z.base.Live a.skiff
  slow : z.slow.Live a.slow
  late : z.late.Live a.late
  fast : z.fast.Live a.fast
  horizon : z.horizon.Live a.skiff
  port (d) : (z.port d).Live a.skiff

abbrev Live.row {z : Chart x} {a : x.Flag} (l : z.Live a) (i) : (z.row i).Live a.skiff :=
  l.port _

structure Wind : Prop where
  slow : z.slow.Wind
  late : z.late.Wind
  port (d) : (z.port d).Wind

/-- Permissions to set sail and to carry out the acceleration and scan. -/
structure Licensed (h : x.Helm) (f : z.Fees) (a : x.Flag) : Prop where
  cohort : z.Cohort h
  live : z.Live a
  wind : z.Wind
  choir : z.Choir
  priced : f.Priced h
  beat : Beat x.lateKey (f.fore a) (f.aft a)

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
