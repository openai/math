module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Tide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Vessel
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShiftChains

/-! # Plan for the vertical excursion -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open LatticeModifications Emission Supply Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  [Wires.ExtensionKit.{0, 0}]

abbrev Duration := {x : ℝ // 0 < x}

structure Plan (s : Stage σ S) [QLinear s.D.C] where
  Y : Type
  y : UFrame Y
  M : Type
  m : UFrame M
  N : Type
  n : UFrame N
  width : M → Duration
  g : Script
  seed : S.Region
  V : Duration → Vessel s g
  home : Year K g
  east : Year K g
  vKey : ∀ d, ((V d).year seed d).Buttons
  homeKey : home.Buttons
  eastKey : east.Buttons

namespace Plan

variable {s : Stage σ S} [QLinear s.D.C] (x : Plan s)

abbrev tide : Tide := Caravel.tide x.y x.m s.U x.n x.y
abbrev land (I : Type) : Theme I := fun _ => x.g
abbrev base : Years K (x.land x.Y) := fun _ => x.home
abbrev horizon : Years K (x.land x.Y) := fun _ => x.east
abbrev port (d : Duration) : Years K (x.land x.Y) := fun _ => (x.V d).year x.seed d

abbrev slow : Years K (x.land x.tide.Slow) := fun b => x.port (x.width b.2) b.1
abbrev late : Years K (x.land x.tide.Late) := fun b => x.slow (x.tide.replay.base b)

abbrev Records := (x.land x.Y).Records

namespace Records
variable {x : Plan s} (m : x.Records)
abbrev slow : (x.land x.tide.Slow).Records := fun i => m i.1
abbrev late : (x.land x.tide.Late).Records := fun i => m i.1
abbrev fast : (x.land x.tide.Late).Records := fun i => m i.2.2.2.2
end Records

abbrev baseKey : x.base.Buttons := fun _ => x.homeKey
abbrev horizonKey : x.horizon.Buttons := fun _ => x.eastKey
abbrev slowKey : x.slow.Buttons := fun _ => x.vKey _
abbrev lateKey : x.late.Buttons := fun _ => x.vKey _

end Plan
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

/-! # The steering diagram of year shifts -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory
open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

namespace Plan

structure Helm (x : Plan s) where
  thin : Shift x.base x.tide.thin x.slow
  replay : Shift x.slow x.tide.replay x.late
  drop : Shift x.base (.id x.y) x.horizon
  intern : Shift x.horizon x.tide.blade x.late
  blade : Shift x.base x.tide.blade x.late

variable {x : Plan s}

namespace Helm

structure Chains (h : Helm x) : Prop where
  top : h.thin.Chains h.replay h.blade
  bottom : h.drop.Chains h.intern h.blade

end Helm
end Plan
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
