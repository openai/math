module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FramePush
import OAI.NumberTheory.Langlands.ClearRank
import OAI.NumberTheory.Langlands.RankSubScore

/-! # Frames in arithmetic -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Arith
open scoped Ac

variable {I : Type} {c : Clock I} {R : Arith}

namespace Frame

variable (F : Frame c R.B)

@[instance_reducible]
def bun (X : PureWire c) : R.Bundle := F X

/-- Generic realization. -/
@[instance_reducible]
def generic : Frame c R.G where
  obj X := (F.bun X).gen
  map X Y m := R.gen.map (F.map X Y m)
  mul X Y := R.gen.iso (F.mul X Y)
  unit := R.gen.iso F.unit

theorem generic_eq_push : F.generic = F.push R.genT := by
  have m : F.generic.mul = (F.push R.genT).mul := by
    funext X Y
    exact IsoA.ext (Mor.aid_seq _).symm
  have u : F.generic.unit = (F.push R.genT).unit :=
    IsoA.ext (Mor.aid_seq _).symm
  exact congrArg₂ (Frame.mk F.generic.obj F.generic.map) m u

theorem Law.generic {F : Frame c R.B} (h : F.Law) : F.generic.Law := by
  rw [generic_eq_push]
  exact h.push _

/-- Frame realized by neutral bundles with valid ranks. -/
structure Ground : Prop extends F.Law where
  valid : F.generic.Valid
  neutral (X : PureWire c) : (F.bun X).Neutral

theorem Ground.rank {F : Frame c R.B} (h : F.Ground) (X : PureWire c) :
    (F.bun X).rank = X.mass := h.valid.len_obj X

end Frame

variable [Coherent R]

def Assignment.Clear {F : Frame c R.B} (x : Assignment F.generic) : Prop :=
  ∀ (X : PureWire c) (r : ℝ), (F.bun X).Clear ((x.flag X).ge r)

/-- A recovered family exists on the given arithmetic frame. -/
def HasRecovery (F : Frame c R.B) (m : ℕ) : Prop :=
  ∃ (h : F.Ground) (x : Fin m → Assignment F.generic),
    Recovered h.valid.toLaw x ∧ ∀ i, (x i).Clear

namespace Assignment

variable {F : Frame c R.B} (h : F.Ground) {x y : Assignment F.generic}
include h

theorem Clear.zero : (0 : Assignment F.generic).Clear := fun X =>
  (h.neutral X).isRankSub_clear.over_zero

theorem Clear.add (hx : x.Clear) (hy : y.Clear) : (x + y).Clear := fun X =>
  Score.Over.add (F := (x.flag X).toScore) (G := (y.flag X).toScore)
    (h.neutral X).isRankSub_clear (hx X) (hy X)

theorem Clear.scale (hx : x.Clear) (a : ℝ) : (x.scale a).Clear := fun X =>
  Score.Over.scale (F := (x.flag X).toScore) (h.neutral X).isRankSub_clear (hx X) a

theorem Wedge.clear_put (p : Wedge x y) (hx : x.Clear) (hy : y.Clear) {a} (ha : a ∈ p.S) :
    (p.put a).Clear := by
  obtain ⟨s,t,-,-,he⟩ := p.put_eq ha
  rw [he]
  exact (hx.scale h s).add h (hy.scale h t)

end Assignment

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
