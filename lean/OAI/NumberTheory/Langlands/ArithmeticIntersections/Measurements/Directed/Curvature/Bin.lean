module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Gate
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Bin realizations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

variable {ι J : Type}

abbrev Reg (d : ι → Type) (J : Type) := (i : ι) → J → d i
abbrev RatGate (d : ι → Type) := Matrix (∀ i, d i) (∀ i, d i) ℚ
abbrev CellMat (d : ι → Type) (J : Type) := Matrix (Reg d J) (Reg d J) ℚ

variable {d : ι → Type}

def powers (g : RatGate d) : CellMat d J :=
  Matrix.of fun y x => ∏ᶠ j, g (fun i => y i j) (fun i => x i j)

open Classical in
def involution (g : RatGate d) : Prop :=
  ∀ y x, ∑ᶠ z, g y z * g z x = if y = x then 1 else 0

/-- Stacked gate matrices. Input cells `x`; output cells `y`; tags `t`; position type `J`.
Each register's first agent gets the gate input string `u i` on slots `S`. He outputs
an idle index in `Q i`, carried to the second agent, who also gets the gate output `v i`.
Both know the tag `t`. The price inequality for these realizations is an input for curvature.
Only used with all types finite. -/
def Bin (g : RatGate d) (S : Type) (Q : ι → Type) (T : Type) (z : CellMat d J) : Prop :=
  ∃ (A : ∀ i, T → (S → d i) → Matrix (Q i) (J → d i) ℚ)
    (B : ∀ i, T → (S → d i) → Matrix (J → d i) (Q i) ℚ),
    ∀ y x, z y x = ∑ᶠ t, ∑ᶠ u, ∑ᶠ v,
      powers g v u * ∏ᶠ i, ∑ᶠ q, B i t (v i) (y i) q * A i t (u i) q (x i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
