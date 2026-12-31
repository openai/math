module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift
public import OAI.NumberTheory.Langlands.Numeric

/-! # Calibration receipt at a task -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane

open Mountain

/-- At each width, *some* swing earns the fee panel.
T width requires clearance. -/
structure Prize {M : Type} {X Y : Dial} (τ : Mountain.Task M) (high : ℚ → Prop)
    (g : Gift M X Y) (fx : X.C.Obj → ℂ) (fy : Y.C.Obj → ℂ)
    (v : X.C.Obj) (s : Score) : Prop where
  X (b : ℚ) : high (τ.label + b) →
    ∃ t ∈ g.T (τ.label + b), g.rate • fx (t.tgt.ob v) = ev s.X τ.a b
  Y (b : ℚ) :
    ∃ t ∈ g.S (τ.label + b), g.rate • fy (t.tgt.ob v) = ev s.Y τ.a b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
