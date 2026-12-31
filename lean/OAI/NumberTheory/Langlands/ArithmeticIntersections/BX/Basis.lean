module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.AtlasCounts

/-! # Factorial-level bookkeeping -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

open Filter

structure Basis where
  U : UFrame ℕ
  free : U.f ≤ atTop

/-- Choices of ordinary growth. -/
abbrev Frame (u : Basis) := {o : OrdFrame // o.U = u.U}

namespace Basis
variable (u : Basis)

def ofFrame (o : OrdFrame) : Basis := ⟨o.U, o.free⟩

instance : Nonempty Basis := ⟨ofFrame (Classical.ofNonempty)⟩

def single : OrdFrame := OrdFrame.single u.U u.free

instance : Nonempty (Frame u) := ⟨⟨u.single, rfl⟩⟩

def atlas : RateAtlas u.single.kit := (OrdFrame.counts u.U u.free).atlas

theorem rate_atlas (w) (L) :
    u.single.labScale.rate (u.atlas w L) = w * Real.log (Nat.card L) :=
  (OrdFrame.counts u.U u.free).rate ..

end Basis
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
