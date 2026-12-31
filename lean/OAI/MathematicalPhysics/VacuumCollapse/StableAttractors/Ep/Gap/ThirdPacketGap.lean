module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineReset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs

/-!
# Low frame projection from edge readings: input (QLine.4)

To recover a low frame gap, transport the previous physical reset operator
through one flight epoch on a narrow radial box. We suppose that, after
transport, it is very close to the current reset in the reading box; this
will be measured using Q pulses. Compare principal symbols and Weyl subprincipal
parts: their low jets follow precisely the frame evolution used by memory
(to the needed accuracy).

All times are relative to the current early epoch, charts centered.
Frequency `ξ` uses actual size. `a` denotes the semiclassical parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth Packet PS ER
open scoped Matrix.Norms.Elementwise

variable [Epoch]

section
variable [Cur]

/-- Reference frequency after division by `K^q`. -/
def front (t : ℝ) : X 3 :=
  X.cons (-Real.exp (-κ*t)) 0

/-- Symbol on the physical two-channel block. -/
abbrev Symb := Symbol (Fin 2) (Fin 2)

/-- Rescaling for linearization in the input, via the first coefficient on
an arc of step `1 / gain`. (Distinct from the scalar gain on a `Glass`.) -/
def gain : ℝ := K.val ^ (10 : ℝ)

/-- Base generator symbol on this block. -/
def base (a : ℝ) : Symb :=
  fun z => (qScope.gen (printGlass false 0 0) a z).submatrix BIndex.y BIndex.y

/-- Generator variation. -/
def delta (i : ℤ) (h : TenF) (a : ℝ) : Symb :=
  gain • K.pcoeff .arc
    (fun t z =>
      (qScope.gen (printGlass false i ((t / gain) • linLowLF h)) a z).submatrix
        BIndex.y BIndex.y) 1

end

/-- Narrow box for position and normalized frequency, centered around
`0` and `front`, of radius `K^(−m)` in powers. -/
def box (m : ℝ) (z : ℋ Z4) : Prop :=
  K.Bd (-m) (X.tail z.1) ∧ K.Bd (-m) (K.val ^ (-q) • z.2 - front (z.1 0))

/-- Derivative costs adapted to `box (2*l)`. -/
def cap : Fin 4 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 2*l) (fun _ => -q + 2*l)

/-- Tube with margins for the symbol transport equation. -/
def during (z : ℋ Z4) : Prop :=
  box (2*l) z ∧ Ev (z.1 0 ∈ Set.Icc (-1.1*Δ) (0.05*Δ))

/-- Hypothesis for recovering a low frame gap.

`S` is an approximate symbol transport over one epoch, with
`a ∂t S = [base,S]_# + a delta` to high accuracy (`#` left product) and
coarse regularity bounds. `S`, like `base`, uses the normalization
with principal symbol at semiclassical power zero. It starts close to
the previous reset (at relative time `-Δ`). The measurement assumption
is `finish`: it comes close enough to the current reset (at `0`) on a
test box. -/
structure Drift (h : ℋ TenF) (i : ℋ ℤ) (S : ℋ (ℝ → Symb)) : Prop where
  sym {z : ℋ Z4} : during z → ∀ a : ℋ ℝ, K.Bd 0 a → K.ASym cap 100 (S a) z
  plot {z : ℋ Z4} : during z → K.Plot .arc (fun a => S a z)
  evolve {z : ℋ Z4} : during z → ∀ a : ℋ ℝ, K.Bd 0 a →
    K.Bd (-2)
      (a • pd (.inl 0) (S a) z -
        ((qScope.plan.prod a (base a) (S a) z - qScope.plan.prod a (S a) (base a) z)
          + a • delta i h a z))
  start {z : ℋ Z4} : box (2*l) z → Ev (z.1 0 = -Δ) → ∀ a : ℋ ℝ, K.Bd 0 a →
    K.Bd (-2) (S a z - reset q (i-1) (linLowLF h) a (X.cons 0 (X.tail z.1), z.2))
  finish {z : ℋ Z4} : box j z → Ev (z.1 0 = 0) → ∀ a : ℋ ℝ, K.Bd 0 a →
    K.Bd (-0.432) (S a z - reset q i (linLowLF h) a z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Gap
