module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.BaseDual

/-!
# Reversing a spindle

A minimal package to pass to primal arithmetic. This does not include
any joint motion or auxiliary data; if needed, arrange for such data
at the time of choosing the spindle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-- A spindle on an emitter base together with a reversal. -/
structure DualSpindle (B : Base) where
  E : Base
  r : Arith.Reversal E.R B.R
  s : Spindle E.R

structure DualSpindle.Good {B : Base} (d : DualSpindle B) : Prop where
  primal : B.Valid
  emitter : d.E.Valid
  dual : d.E.Dual B d.r
  spindle : d.s.Valid d.E.pal Set.univ 1

/-- Spindles can be made directly on a given valid base. -/
class HaveSpindle : Prop where
  exists_spindle (E : Base) [E.Valid] :
    ∃ s : Spindle E.R, s.Valid E.pal Set.univ 1

export HaveSpindle (exists_spindle)

section
variable [HaveSpindle] [Base.HaveDual]

theorem exists_dualSpindle (B : Base) [B.Valid] : ∃ d : DualSpindle B, d.Good := by
  obtain ⟨E, hE, _, h⟩ := B.exists_dual
  obtain ⟨s, hs⟩ := exists_spindle E
  exact ⟨⟨E, _, s⟩, inferInstance, hE, h.symm, hs⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
