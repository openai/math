module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.StripAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Strip.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices

/-! Cold price and warm-price duo for any separating quiver. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology
open Thin Desk
open scoped Classical
set_option autoImplicit false

open Strip

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

variable {C L : Type} [Finite L]

namespace Strip

/-- None: cold. Some p: warm p-average. -/
abbrev Temp := Option Nat.Primes

def temp : Temp → Pad V L → ℝ
 | none => Pad.rate
 | some p => (·.avg p)

lemma temp_mono {a b : Pad V L} (ha : a.Nice) (hb : b.Nice) (h : a ≤ b) (θ) :
    temp θ a ≤ temp θ b := by
  cases θ
  · exact ha.rate_mono hb h
  · rename_i p
    rw [temp, ← EReal.coe_le_coe_iff, ← ha.av_eq, ← hb.av_eq]
    exact V.B.av_mono p (Pad.pack_mono h p)

@[simp] lemma temp_vert (a : Pad V L) (d : ℝ) (θ) :
    temp θ (a.vert d) = temp θ a := by
  cases θ <;> simp [temp]

end Strip

namespace Quiver

def sheet (q : Quiver V C L) (θ : Temp) (x : C → ℝ) := temp θ (q.board x)

variable [Kit V] [Nonempty L] {q : Quiver V C L} (sep : q.Separates)
include sep

lemma Separates.cold : Cold (q.sheet none) :=
  ⟨(Kit.shape q).rate_scale (Kit.nice sep), (Kit.shape q).rate_add (Kit.nice sep)⟩

lemma Separates.duo (θ) : Duo (q.sheet none) (q.sheet θ) := by
  cases θ
  · exact ⟨sep.cold, sep.cold.step, 0, by simp⟩
  rename_i p
  refine ⟨sep.cold, sep.cold.step_of_le ?_ (fun x ↦ (Kit.nice sep x).avg_le p),
    -q.cost, fun x ↦ ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    obtain rfl : a = 1-b := (eq_sub_iff_add_eq).mpr hab
    exact ((Kit.shape q).arc b x y).avg_bound ⟨hb, sub_nonneg.mp ha⟩
      (Kit.nice sep _) (Kit.nice sep _) (Kit.nice sep _) p
  · rw [neg_add_le_iff_le_add, ← sub_le_iff_le_add]
    exact Kit.loss_le sep x p

end Quiver

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
