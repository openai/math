module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan

/-!
# Representing rough symbols

We assign a smooth symbol to a raw symbol known through only `r` derivatives. More precisely,
we use a *relation* for this assignment, guaranteeing uniqueness to sufficiently low order.
The relation supports formal computations directly with jets, including the compositions and
changes of quantization used for the calculus corresponding to V A3.2.

Smooth here is in the symbol sense (`Plan.S` to top order), not necessarily individually
smooth at each index.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Setup for regularization. Smooth symbols estimated at the rates in `Plan`.
Raw symbols have (better) rates `sharp`. Each raw derivative improvement over the
smooth calculus minimum is at least `gap`. -/
structure Bridge (d : ℕ) extends Plan d where
  sharp : Rates d
  gap : ℝ
  gap_pos : 0 < gap
  gap_le (i : Letter d) : gap ≤ toRates.cost i - sharp.cost i

namespace Bridge

variable {d : ℕ}

/-- Plan using the sharper rates. -/
def raw (B : Bridge d) : Plan d := B.toPlan.atRates B.sharp

/-- `b` is a smooth representation of `a` through depth `r`.

1. `a` itself is estimated at the sharp rates through `r`.
2. `b` smooth symbol. Each derivative through `r` is itself a smooth symbol, with
order according to the sharp rates.
3. Jets agree to low order. Accuracy `gap * r` for values; `gap * (r-j)` relative
accuracy (on the scale of the symbol bound) after `j` derivatives.

The definition is hereditary: a derivative pair is again related through depth `r-1`.
Uniqueness modulo smooth symbols of reduced order `m - gap * r` follows directly.
-/
structure Rep (B : Bridge d) (r : ℕ) (m : ℝ) (s : ℋ ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℋ (Symb d E)) : Prop where
  rough : B.raw.S m s a r
  lift (w : List (Letter d)) : w.length ≤ r →
    B.S (m + B.sharp.deg w) s (pds w b)
  close (w : List (Letter d)) (hw : w.length ≤ r) (z : ℋ (X d × X d)) :
    B.g.Dom (pds w b z - pds w a z)
      (s * B.L z.2 ^ (m + B.sharp.deg w - B.gap * (r - (w.length : ℝ))))

end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
