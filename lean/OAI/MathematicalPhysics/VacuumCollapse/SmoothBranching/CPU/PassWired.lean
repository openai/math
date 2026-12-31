module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial

/-!
# Passage coefficients as readers

Validity and reader-input estimates for the clean kernel coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param

variable [Cal.Device] [Cal.Program] [Built]

omit [Cal.Device] [Cal.Program] in
/-- Bank of a passage. -/
def Span.island [UIdx] (p : Span) : Bool :=
  (p.node circuit).bank

namespace Pass

section
variable [Scale]

/-- Focused integral-slip setting on this bank. -/
def Wired (t : Hy Trial) (b : Hy Bool) :=
  Trial.Live t ∧ Ev (t.Q b = 0)

def InkSlot (t : Hy Trial) (p : Hy Span) :=
  Ev (p.Ok circuit) ∧ Wired t p.island

variable {t : Hy Trial} {b : Hy Bool}

lemma Wired.integral (ht : Wired t b) : Ev (∃ n : ℕ, t.N b = n) := by
  filter_upwards [ht.1.off b, ht.2] with _ hor he
  exact hor.resolve_right (he ▸ not_lt.mpr (by positivity))

end

open scoped Matrix.Norms.Elementwise

class InkOK [Ink] : Prop where
  poly [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    ∀ (i : Hy ℤ) (s : Hy (Multiset Arg)), Ev (s.card ≤ inkDepth) →
      ReadPoly (fun m => Ink.jet t p i m s)
  unit [Scale] {t : Hy Trial} {p : Hy Span} : InkSlot t p →
    ∀ (i : Hy ℤ) (s : Hy (Multiset Arg)), Ev (s.card ≤ inkDepth) →
      ∀ m : Hy Fld, ReadCost 0 m → ‖Ink.jet t p i m s‖ ≲[sub] 1

namespace InkSlot
export InkOK (poly unit)
end InkSlot

end Pass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
