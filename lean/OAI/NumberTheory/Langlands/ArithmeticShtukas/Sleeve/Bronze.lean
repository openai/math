module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Cinching
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut

/-!
# One direction at a two-slot width station

This records common data for a maneuver involving a change of
orientation between the two stations. Incoming: optionally change
the slot layout and widen the width. Then at some fixed width, use
a mountaineering rig to exchange X for Y.

We want some data in common across the widths, e.g. tasks should
qualify at all widths and eligibility for grants is recorded for
all widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Supply PIT Emission Cache Mountain
open Reservoir _root_.CategoryTheory

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]

/-- Width-free: refer to the station of width 1 to prepare static layouts. -/
abbrev mold : Width := ⟨1, by norm_num⟩

structure Bronze (K : Ac.{0}) [Tensor K] {I : Type} (S : Theme I)
    (A : I → Cloud) [∀ i, QLinear (A i).C] (U : UFrame I) (M : Type) where
  x : CloudYears K S A
  p : x.Helms
  s : ℕ → ℕ
  m : S.Records
  t : Stereo.Twin
  cfg : Cache.Config (x.years mold)
  o : Thermo t
  r : Sweep.Rigging
  attend : Mountain.Task M → Prop
  g (w : Width) (τ : Mountain.Task M) : Grant M (x.years w) U m
  baseFee (w) : (((x.years w).resize cfg.B).venue U .direct t.fx m).C.Obj → ℝ
  feeY (w) : (((x.years w).resize cfg.B).venue U .direct t.fy m).C.Obj → ℝ

namespace Bronze

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} {M : Type}

variable (b : Bronze K S A U M)

abbrev X : Auric K S A U :=
  Auric.cinch ⟨b.x, _, b.o.X, b.m⟩ b.cfg.A

abbrev Y : Auric K S A U :=
  Auric.cinch ⟨b.x, _, b.o.Y, b.m⟩ b.cfg.B

/-- Incoming X before change of layout. -/
abbrev baseX : Auric K S A U :=
  Auric.cinch ⟨b.x, _, b.o.X, b.m⟩ b.cfg.B

/-- Fee at X: precompose with enrollment into the base station. -/
abbrev feeX (w) : (b.X.port w).C.Obj → ℝ :=
  b.baseFee w ∘ (b.baseX.enlarge b.cfg.A w).obj

abbrev h (w) : Perch (b.x.years w) U b.t.fx b.t.fy b.m :=
  ⟨⟨b.cfg.A, b.cfg.B, b.cfg.gap, b.cfg.gapX⟩⟩

end Bronze
