module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.FilteredSplitting
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagPerturbation

/-!
# Cases for measurement

Active and dormant flags plus gauge (real, basis columns defining length).
Independent of the background digit band. Budget for level and gauge exponent.
Map, residue and stability tests.

This follows §§F,L of the manuscript.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]

/-- Active stability. Larger v is weaker stability. -/
abbrev sharp (k : ★ℝ) (v : ℕ) := Cost (sExp k) (-(v : ℝ))

/-- Active scale (inverse sample radius). -/
abbrev swell (k β : ★ℝ) := sExp (k ^ β)

/-- Dormant stability. Use positive ε. -/
abbrev vague (k β : ★ℝ) (ε : ℝ) := Cost (swell k β) (-ε)

/-- Columns of D are orthonormal by definition of the gauged norm. -/
@[ext] structure Case (i : Type) [DecidableEq i] [Fintype i] where
  F : ModuleFlag (★ℂ) i
  G : ModuleFlag (★ℂ) i
  D : GL i (★ℝ)

abbrev zReal := algebraMap (★ℤ) (★ℝ)
abbrev zComplex := algebraMap (★ℤ) (★ℂ)

variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

namespace Case

structure Costs (k : ★ℝ) (m : ℕ) (X : Case i) : Prop where
  active : Fits m X.F
  dormant : Fits m X.G
  gauge : Both (Cost k m) X.D

def Good (k : ★ℝ) (X : Case i) : Prop := ∃ m, X.Costs k m

structure Carries (k : ★ℝ) (X : Case i) (Y : Case j) (f : Matrix j i (★ℝ)) : Prop where
  active : Maps X.F Y.F (f.map cxMap)
  dormant : Maps X.G Y.G (f.map cxMap)
  gauge : ComparisonGauge (Subpower k) X.D Y.D f

/-- Test for pullback residue. No primitive hypothesis. -/
structure Into (k β : ★ℝ) (X : Case i) (Y : Case j) (f : Matrix j i (★ℝ)) : Prop where
  small : MaxEntry (Subpower k) f
  active : SplitMono (Poly (swell k β)) X.F Y.F (f.map cxMap)
  dormant : SplitMono (Poly k) X.G Y.G (f.map cxMap)
  gauge : Inherit (Subpower k) X.D Y.D f

structure Onto (k β : ★ℝ) (X : Case i) (Y : Case j) (f : Matrix j i (★ℝ)) : Prop where
  small : MaxEntry (Subpower k) f
  active : SplitEpi (Poly (swell k β)) X.F Y.F (f.map cxMap)
  dormant : SplitEpi (Poly k) X.G Y.G (f.map cxMap)
  gauge : Descend (Subpower k) X.D Y.D f

structure NearCases (k β : ★ℝ) (v : ℕ) (X Y : Case i) : Prop where
  active : NearFlags (sharp k v) X.F Y.F
  dormant : ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) X.G Y.G
  gauge : GaugeClose (Subpower k) X.D Y.D

end Case

def twoRaised (n : ★ℤ) : (★ℝ)ˣ :=
  Units.mk0 (2^n) (by rw [← RealAPI.rpow_zcast]; exact (RealAPI.rpow_pos_of_pos (by norm_num) _).ne')

def dilate (a : (★ℝ)ˣ) (D : GL i (★ℝ)) : GL i (★ℝ) := a • D

namespace Case

variable (i) in
def marker : Case i := ⟨ModuleFlag.jump 0,ModuleFlag.jump 0,1⟩

def sum (X : Case i) (Y : Case j) : Case (i ⊕ j) :=
  ⟨ModuleFlag.plus X.F Y.F,ModuleFlag.plus X.G Y.G,glSum (X.D,Y.D)⟩

def shift (X : Case i) (n : ★ℤ) : Case i :=
  { X with D := dilate (twoRaised n) X.D }

def changeBy (g : GL i (★ℝ)) (X : Case i) : Case i :=
  ⟨push (cxGL g).val X.F,push (cxGL g).val X.G,g * X.D⟩

end Case
end OAI.AlgebraicGeometry.ZilberPink.Availability
