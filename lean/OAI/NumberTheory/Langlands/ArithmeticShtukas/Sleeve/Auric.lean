module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Tuning

/-!
# Yearly width stations with pricing slice

One sleeve station fixes the yearly geometry, to be viewed at all
widths. Its dial at each width is the *raw* dial of the venue. We mark
births obtained from exact seeds, also from narrower widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Supply PIT Emission Mountain
open Reservoir _root_.CategoryTheory

/-- Width-independent data for a sleeve station. -/
structure Auric (K : Ac.{0}) [Tensor K] {I : Type} (S : Theme I) (A : I → Cloud)
    (U : UFrame I) [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}] where
  x : CloudYears K S A
  F : Face
  b : Beam F
  m : S.Records

namespace Auric

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
    {U : UFrame I} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]
variable (x : Auric K S A U)

structure Bright : Prop where
  ship : x.x.Ship U x.F x.m
  pos : x.b.Positive

abbrev shore := x.x.shore U x.F x.m
abbrev harbor := x.x.harbor U x.F x.m
abbrev V := x.harbor.Obj

/-- The yearly seed is at exact charge-width -t. -/
def Post (t : ℚ) (v : x.V) : Prop :=
  v.1.val.width = x.b.width (-t) ∧ ∀ᶠ i in U.f, v.1.val.year i = v.1.val.width


variable [Serre.Available.{0}]

abbrev dock := x.x.dock U x.F x.m
abbrev port := x.x.port U x.F x.m
abbrev tack := x.x.tack U x.F x.m

abbrev dial (w : Width) := x.b.dial (x.port w)

abbrev gen (w : Width) := (x.dock w).gen

/-- Generate here or at a narrower width; with specified vertex. -/
abbrev widen (w d : Width) (v : x.V) : (x.port w).C.Obj :=
  (x.tack d w).obj ((x.gen d).obj v)

/-- Locations at which exact births can greet a latch. -/
def home (w : Width) (t : ℚ) : Set (x.port w).C.Obj :=
  {X | ∃ v, x.Post t v ∧ ∃ d ≤ w, X = x.widen w d v}

end Auric
