module

public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Shifted lattice with compatible extended directed gap. -/
class ELat (X : Type*) extends Lattice X where
  eGap : X → X → ℝ≥0∞
  move : X → ℝ → X
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  eGap_zero {x y} : eGap x y = 0 ↔ x ≤ y
  eGap_chain {x y z} : x ≤ y → y ≤ z → eGap z x = eGap z y + eGap y x
  eGap_inf (x y) : eGap x (x ⊓ y) = eGap x y
  eGap_sup (x y) : eGap (x ⊔ y) y = eGap x y
  move_zero (x) : move x 0 = x
  move_move (x s t) : move (move x s) t = move x (s + t)
  monotone_move (x) : Monotone (move x)
  eGap_move (x y s) : eGap (move x s) (move y s) = eGap x y
  eGap_move_self (x) {s} : 0 ≤ s → eGap (move x s) x = ENNReal.ofReal (mass * s)
export ELat (eGap move)

namespace ELat

variable {X : Type*} [ELat X]

def eCall (x y : X) (s : ℝ) : ℝ≥0∞ := eGap y (move x s)

def eD1 (x y : X) : ℝ≥0∞ := eGap x y + eGap y x

def eDsq (x y : X) : ℝ≥0∞ :=
  2 * ∫⁻ s in Ioi 0, eCall x y s + eCall y x s

def eD (x y : X) : ℝ≥0∞ := eDsq x y ^ (2⁻¹ : ℝ)

/-- Sequential completeness of the quadratic metric. -/
class Full (X : Type*) [ELat X] : Prop where
  complete (u : ℕ → X)
    (h : Tendsto (fun p : ℕ × ℕ => eD (u p.1) (u p.2)) atTop (𝓝 0)) :
    ∃ x, Tendsto (fun n => eD (u n) x) atTop (𝓝 0)

/-- Stronger but elementary condition. -/
def Full1 (X : Type*) [ELat X] : Prop :=
  ∀ u : ℕ → X, Tendsto (fun p : ℕ × ℕ => eD1 (u p.1) (u p.2)) atTop (𝓝 0) →
    ∃ x, Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0)

/-- Finite-distance component. -/
@[ext] structure Part (o : X) where
  val : X
  near : eD val o < ⊤
instance (o : X) : CoeOut (Part o) X := ⟨Part.val⟩

end OAI.NumberTheory.HeckeWeil.AR.ELat
