module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Estuary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Swell

/-! Uniform packet comparison. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith ArithmeticIntersections.Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}

open FundamentalCurve.Toric
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


local notation "b" => lag H w
local notation "M" => HB.E (H w)

/-- Local comparison available in every tested window of these two axes. -/
structure Route (H : Axes B.R) (w : ℝ) (a : Canal X) (p : Nat.Primes) : Prop where
  wide : 1 ≤ w
  rank : (H w).E.rank = w
  good (T) : 0 ≤ T → ∃ A, Ferry (sounding B p T) a (lag H w) A

namespace Route

variable {p : Nat.Primes} {a : Canal X} (h : Route H w a p) (g : BrLaw (B:=B) H D)
include h

lemma pos : 0 < w := lt_of_lt_of_le zero_lt_one h.wide
lemma left : a.Law := (h.good 0 le_rfl).choose_spec.left.toLaw
lemma right : (b).Law := (h.good 0 le_rfl).choose_spec.right.toLaw
lemma xpos : 0 < X.rank := (h.good 0 le_rfl).choose_spec.xpos

include g

variable {T : ℝ}
local notation "s" => sounding B p T

lemma slab (n : 0 ≤ T) {Δ} (l : (s).sp _ Δ ≤ bank s a b θ) :
    gap ((s).sp _ Δ ⊓ (s).sp (X.tensor M) (.tensor ⊤ ((b).row 1 pocket)))
      ((s).sp _ (.tensor (a.row 1 buoy) ⊤)) ≤ 72*τ*(T*(X.rank*w)) := by
  have f := (h.good T n).choose_spec.slab g h.pos rfl (neg_nonpos.mpr n)
  rw [sounding_time _ n,h.rank] at f
  exact (gap_mono_left (inf_le_inf l le_rfl) _).trans f

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Route
