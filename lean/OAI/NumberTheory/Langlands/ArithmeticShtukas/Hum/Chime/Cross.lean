module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.String

/-! Calibration predicate, allowing spectator approximation. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum

open CategoryTheory.Langlands
open FB Row Filter Topology
universe u
variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {A B : Row (FB C)} {p : ℕ} [Fact p.Prime]
open BLine Cyc Rack
variable (W : Set (BLine (K p)) → Gens (system C) (K p) → Prop)

/-- One probe across the disk. Structure only packages existential data. -/
structure Chime (A : Row (FB C)) where
  Q : Row (FB C)
  B : Row (FB C)
  h : (A * Q).Same B
  bg : K p → ℝ → system C h.sum
  floor : K p → ℝ → system C B
  level : ℝ
  bl : Lit W bg
  fl : Lit W floor

namespace Chime
variable {W}
variable (χ : Chime W A)

/-- At argument `a`, the probe reads the raw generic flag `x` to accuracy `ε`. -/
def Cross (ε : ℝ) (a : K p) (x : A.Burst) : Prop :=
  ∃ (l : χ.B.Burst) (z : χ.h.sum.Burst) (g : (A * χ.Q).Burst),
    Flaring (χ.floor a) l ∧ Flaring (χ.bg a) z ∧ Mirror χ.h l z g ∧
      z.mean / (A * χ.Q).dim = χ.level ∧
      dist (FG.tensorFlag x 0) g / √((A * χ.Q).dim) ≤ ε

end Chime
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
