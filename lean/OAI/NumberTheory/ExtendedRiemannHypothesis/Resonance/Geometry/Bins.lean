module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Basic

/-!
# Slope bins for filtered powering

Bin geometry and gate retention rule, following "A filtered power of one
signal", in particular Definition t:retention.

`Bin.sector` uses **open** sectors to describe the regions of potentially
small wall support. A regular bin also carries its **closed** slope interval
`Bin.I` for testing the horizontal fraction.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Geometric slope of a momentum with nonzero horizontal coordinate. -/
def slope (P : Plane) : ℝ := P 1 / P 0

namespace Params

variable {q : ℕ} (p : Params q)

/-- Number of regular bins. Non-exposed to avoid expensive defeq checks
for types indexed by the bin count. -/
@[no_expose]
def count : ℕ := ⌈2 * p.U / p.wf⌉₊

theorem count_eq : p.count = ⌈2 * p.U / p.wf⌉₊ := by unfold count; rfl

/-- Regular bin width. -/
def mesh : ℝ := 2 * p.U / p.count

/-- The pulse fan: regular bins dividing [-U,U], two extreme bins
in the positive-horizontal half-plane, and the opposite half-plane. -/
def fan : Fan p.count where
  x := !₂[1, 0]
  y := !₂[0, 1]
  cut i := -p.U + p.mesh * (i : ℝ)
  mono _ _ h := by
    have : 0 ≤ p.mesh := div_nonneg (mul_nonneg (by norm_num) p.U_pos.le) (Nat.cast_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) this)
  x_ne_zero := by
    intro h
    simpa using congrArg (fun P : Plane => P 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun P : Plane => P 1) h

/-- Index of a pulse fan bin, parameterized by all pulse parameters. -/
def Bin := Fan.Bin p.count

instance : Inhabited p.Bin := inferInstanceAs (Inhabited (Fan.Bin _))

instance : Fintype p.Bin := inferInstanceAs (Fintype (Fan.Bin _))

variable {p}

namespace Bin

variable (i : p.Bin)

/-- Regular bins are given by bounded slope intervals in [-U,U]. -/
def reg : Prop :=
  match i with
  | .mid _ => True
  | _ => False

/-- Left endpoint (for regular bins). -/
def lo : ℝ :=
  match i with
  | .mid j => p.fan.cut j.castSucc
  | _ => 0

/-- Right endpoint (for regular bins). -/
def hi : ℝ :=
  match i with
  | .mid j => p.fan.cut j.succ
  | _ => 0

/-- Closed slope interval (for regular bins). -/
def I : Set ℝ := Set.Icc i.lo i.hi

/-- Open momentum sector (for any bin, regular or not). -/
def sector : Set Plane := p.fan.inside i

/-- Accepted bins for the degree-one input factor. -/
def AcceptX : Prop := i.reg ∧ i.hi ≤ -p.g

/-- Accepted bins for the higher-degree (or also degree-one) input factor. -/
def AcceptY : Prop := i.reg ∧ p.g ≤ i.lo

/-- Gate retention rule at output degree `n`: we keep precisely those packets
whose bins `x`, `y`, `w` admit slopes witnessing a horizontal fraction within
`p.chi` of `1/n`. Here `w` is the output packet bin. -/
def Retain (x y w : p.Bin) (n : ℕ) : Prop :=
  x.AcceptX ∧ y.AcceptY ∧ w.reg ∧
    ∃ a ∈ x.I, ∃ b ∈ y.I, ∃ c ∈ w.I, |(b - c) / (b - a) - 1 / n| ≤ p.chi

end Bin
end Params
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
