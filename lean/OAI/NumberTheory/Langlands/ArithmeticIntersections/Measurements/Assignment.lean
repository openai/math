module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
public import OAI.NumberTheory.Langlands.Score2.SbScore2
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Assigning scores to pure wires

A charge is a natural, tensor-additive assignment of L² flags.
`Gaussian` requires also centered Gaussian laws of variance a fixed
multiple of duration. All laws in total mass units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open ProbabilityTheory

variable {K : Ac} [Abel K] [Measured K] [LengthComplete K]

-- Thin wrapper for MapFlag iso action.
def carryRank {X Y : K} (e : IsoA X Y) : RankHom (Sb X) (Sb Y) where
  toFun := e.sub
  map_sup' := e.sub.map_sup
  map_inf' := e.sub.map_inf
  map_top' := map_top e.sub
  map_bot' := map_bot e.sub
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' S := ((len K).sb_push_monic e.hom_monic S).trans (one_mul _).symm

def carry {X Y : K} (e : IsoA X Y) (f : Score2 (Sb X)) : Score2 (Sb Y) :=
  (carryRank e).mapScore2 f

theorem carry_ge {X Y : K} (e : IsoA X Y) (f : Score2 (Sb X)) (a : ℝ) :
    (carry e f).ge a = e.hom.push (f.ge a) := rfl

variable {I : Type} {c : Clock I} [Tensor K]

namespace Frame

/-- Flags realized on a single wire. -/
abbrev Flag (F : Frame c K) (X : PureWire c) := Score2 (Sb (F X))

variable [TensorMeasured K] (F : Frame c K)

/-- External sum on a product wire. -/
def pack (X Y : PureWire c) (f : F.Flag X) (g : F.Flag Y) : F.Flag (X.tensor Y) :=
  carry (F.mul X Y) (f.tensor g)

/-- Flag cylinder, active register first. -/
def left (X Y : PureWire c) (f : F.Flag X) : F.Flag (X.tensor Y) :=
  carry (F.mul X Y) (f.cyl (F Y))

/-- Flag cylinder, active register second. -/
def right (X Y : PureWire c) (g : F.Flag Y) : F.Flag (X.tensor Y) :=
  carry (F.mul X Y) (g.lcyl (F X))

end Frame

/-- A choice of flag on every pure wire in a frame. -/
structure Assignment (F : Frame c K) where
  flag (X : PureWire c) : F.Flag X

namespace Assignment

variable {F : Frame c K}

@[ext] theorem ext {x y : Assignment F} (h : ∀ X, x.flag X = y.flag X) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Zero (Assignment F) := ⟨⟨fun _ ↦ 0⟩⟩
instance : Add (Assignment F) := ⟨fun x y => ⟨fun X ↦ x.flag X + y.flag X⟩⟩

def scale (x : Assignment F) (a : ℝ) : Assignment F :=
  ⟨fun X ↦ (x.flag X).scale a⟩

@[simp] theorem flag_zero (X) : (0 : Assignment F).flag X = 0 := rfl
@[simp] theorem flag_add (x y : Assignment F) (X) : (x+y).flag X = x.flag X + y.flag X := rfl
@[simp] theorem flag_scale (x : Assignment F) (a : ℝ) (X) :
    (x.scale a).flag X = (x.flag X).scale a := rfl

def d (x y : Assignment F) : ℝ :=
  dist (x.flag c.bit) (y.flag c.bit) / Real.sqrt (Real.log 2)

def ip (x y : Assignment F) : ℝ :=
  (x.flag c.bit).pair (y.flag c.bit) / Real.log 2

variable [TensorMeasured K]

/-- A charge. Pure wires suffice to specify, by preservation under inclusions
and projections on sums. -/
structure Charge (x : Assignment F) : Prop where
  natural (X Y : PureWire c) (m : X.Mat Y) (r : ℝ) :
    (F.map X Y m).push ((x.flag X).ge r) ≤ (x.flag Y).ge r
  tensor (X Y : PureWire c) : x.flag (X.tensor Y) = F.pack X Y (x.flag X) (x.flag Y)

/-- Centered Gaussian charge at rate v. -/
structure Gaussian (x : Assignment F) (v : ℝ) : Prop extends Charge x where
  nonneg : 0 ≤ v
  law (X : PureWire c) : (x.flag X).law =
    ENNReal.ofReal X.mass • gaussianReal 0 (X.duration * v).toNNReal

end Assignment

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
