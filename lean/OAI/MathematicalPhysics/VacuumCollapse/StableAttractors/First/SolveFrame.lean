module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveNorm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Basic

/-!
# Local equations

For transferring low-frequency prescriptions, it is convenient to
keep all auxiliary fields. Their equations for exact (unforced, gauge
normalized) solutions and tangents are local in the log-radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red

/-- Use a degree `-w` homogeneous gas field; Sobolev norms on its packing. -/
abbrev Gear.gasGear {d : ℕ} (w : ℕ) : Gear (X d → X 3 → ℝ) where
  scale t β x p := β (t • x) p
  Valid P β := RepGas w β ∧ P (pack β)
  size S β := S (pack β)

instance : Gear GasDir := Gear.gasGear 2
instance : Gear Br := Gear.gasGear 4

def Met.Symm (g : Met) : Prop :=
  ∀ x, (g x).Symm

structure Cmd.Allowed (vac : Bool) (c : ℝ) (u : Cmd) : Prop where
  sym : u.S.Symm
  supp : Function.support u.S ⊆ cone c
  noGas : vac = true → u.β = 0

def Cell.Allowed (vac : Bool) (c : ℝ) (u : Cell) : Prop :=
  u.g.Symm ∧ u.cmd.Allowed vac c

/-- Metric and commands, plus brightness. Here, when testing local equations,
the command stress stands for the actual auxiliary stress—as opposed to a command
to be projected by reduction—and the brightness need not be the output from
reduction either. -/
abbrev Frame := Cell × Br

namespace Frame

abbrev cell (u : Frame) := u.1
abbrev b (u : Frame) := u.2
abbrev g (u : Frame) := u.cell.g
abbrev β (u : Frame) := u.cell.β
abbrev S (u : Frame) := u.cell.S
abbrev a (u : Frame) := u.cell.a

/-- Algebraic constraints only: symmetry, cap support, no gas if vacuum flag set. -/
def Allowed (vac : Bool) (c : ℝ) (u : Frame) : Prop :=
  u.cell.Allowed vac c ∧ (vac = true → u.b = 0)

abbrev AuxError := Vec × Br × (X 6 → ℝ)
abbrev Error := Met × Vec × AuxError
abbrev Resp := Met × AuxError

/-- Local equation errors: physical, gauge, auxiliary (conservation,
transport, launch). -/
def err (u : Frame) : Error :=
  (E u.g - mom u.g u.b - u.S, C u.g - u.a,
    D u.g u.S,
    tr u.g u.b,
    pack (initial u.b - u.β * u.β))

/-- Linearization of `err` in direction `h`. -/
def derr (u h : Frame) : Error :=
  (dE u.g h.g - (dmom u.g h.g u.b + mom u.g h.b) - h.S,
    C h.g - h.a,
    dD u.g h.g u.S + D u.g h.S,
    dtr u.g h.g u.b + tr u.g h.b,
    pack (initial h.b - 2 * u.β * h.β))

/-- Main and auxiliary linearized residuals, with gauge error
folded into the main equation using Z. -/
def response (u : Frame) (g₀ : Met) (h : Frame) : Resp :=
  let z := derr u h
  (z.1 + Z g₀ z.2.1, z.2.2)

/-- Modewise density for low-frequency prescriptions on CSS profiles:
can approx. prescribe a smooth source of any frequency for the main equation in
`response`, with auxiliary errors small too (measure in L² on the zeroth strip). -/
def DenseModes (n : ℕ) (u : Frame) : Prop :=
  ∀ (ω : ℝ) (f₁ f₂ : Met),
    Gear.Mode ω f₁ f₂ →
    f₁.Symm → f₂.Symm →
    Gear.C ⊤ f₁ → Gear.C ⊤ f₂ →
    ∀ ε : ℝ, 0 < ε →
      ∃ h₁ h₂ : Frame,
        Gear.Mode ω h₁ h₂ ∧
        h₁.Allowed false lip ∧ h₂.Allowed false lip ∧
        Gear.C n h₁ ∧ Gear.C n h₂ ∧
        Gear.strip 0 0 (u.response u.g h₁ - (f₁, 0)) ≤ ε ∧
        Gear.strip 0 0 (u.response u.g h₂ - (f₂, 0)) ≤ ε

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
