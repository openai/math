module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshLag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stage

/-!
# Timing for comparing two lags

The year-dependent width multiplier is fixed before the alternative
lags; after those we will draw a width factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open Filter
variable {N : ℕ} {I J : Type} {s : Stage N} {U : UFrame I} {V : UFrame J}

structure Twin (s : Stage N) (U : UFrame I) (V : UFrame J) where
  y : s.Packet
  b : U.Branch V
  k : Bool → J → s.Packet → ℤ
  c : I → Multiplier

namespace Twin

variable (t : Twin s U V)

structure Good : Prop where
  fresh (e) : Lags.Fresh t.b (t.k e)
  agree (j) {p} : p ≠ t.y → t.k false j p = t.k true j p
  farther (i) : Tendsto (fun j => t.k true j t.y - t.k false j t.y) (t.b.over i).f atTop

abbrev W := Draw.width (t.c ∘ t.b.base)
abbrev leg := t.b.trans (Draw.after V)

end Twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
