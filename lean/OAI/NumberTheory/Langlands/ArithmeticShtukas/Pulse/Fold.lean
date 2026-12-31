module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal
public import OAI.NumberTheory.Langlands.FramedDefs
import OAI.NumberTheory.Langlands.Witt.Frame.FrameUnit

/-!
# The folded modification

Definition at a single prime (`pulse:list`).
Here `U` are local covectors expressible in frame coordinates, typically obtained
from Galois-permuted covectors using an unramified lift. The permutation θ
will in applications be arithmetic Frobenius on these coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticGeometry.Langlands

open LatticeModifications Digit

variable (p : ℕ) [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p

/-- Teichmüller parameter `(p-flat)^(p^n)`. -/
def bead (n : ℤ) : unitBall (Tilt p (Cp p)) :=
  ⟨Tilt.scale p ((p : ℚ)^n), by
    rw [mem_unitBall, Tilt.norm_scale]
    exact ((pRad_strictAnti p).antitone (by positivity)).trans (pRad_zero p).le⟩

lemma norm_bead (n : ℤ) : ‖bead p n‖ = pRad p ((p : ℝ)^n) := by
  have h := Tilt.norm_scale p ((p : ℚ)^n)
  rw [Rat.cast_zpow, Rat.cast_natCast] at h
  exact h

/-- Equation of the nth turn. -/
def beta (n : ℤ) : A := p - WittVector.teichmuller p (bead p n)

/-- Contact with the vertical fiber, in log depths. -/
def bite (n : ℤ) : ℝ := logP p * (p : ℝ)^n

lemma beta_contact (n : ℤ) :
    algebraMap A R (beta p n) - p ∈ Fr.ideal p (bite p n) := by
  rw [beta, map_sub, map_natCast, sub_right_comm, sub_self, zero_sub]
  apply neg_mem
  rw [Fr.ideal, Witt.Frame.algebraMap_mem_ideal, bite,
    mul_div_cancel_left₀ _ (logP_pos p).ne', Witt.teichmuller_mem_bracket]
  exact (norm_bead p n).le

lemma bite_pos (n : ℤ) : 0 < bite p n := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact mul_pos (logP_pos p) (zpow_pos this n)

lemma beta_unit (n : ℤ) : IsUnit (algebraMap A R (beta p n)) :=
  Witt.Frame.isUnit_of_sub_mem (div_pos (bite_pos p n) (logP_pos p))
    (beta_contact p n) Witt.Frame.p_isUnit

/-- Equation as a frame unit. -/
def betaU (n : ℤ) : Rˣ := (beta_unit p n).unit

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Twist `g` by factors `d` in coordinates `U`. -/
def twist {p : ℕ} [Fact p.Prime] (U : Fr p ι) (g : GL ι ℚ_[p]) (d : ι → (FrameC p)ˣ) :
    Fr p ι :=
  U⁻¹ * gdiag d * (U * Fr.rat g)

/-- Folded modification. -/
def Sheet.path (S : Sheet ι κ) (p : ℕ) [Fact p.Prime] (θ : Equiv.Perm ι)
    (U : Fr p ι) (g : GL ι ℚ_[p]) (u : ℝ) : Fr p ι :=
  twist U g (S.fold (logP p) θ (betaU p) u)

variable {p}

/-- Splitting condition on frame coordinates, allowing diagonal rescalings. -/
def FrSplit (U : Fr p ι) (g : GL ι ℚ_[p]) : Prop :=
  ∃ a, ∀ d, Fr.SubAt d (U * Fr.rat g) (gdiag a) ∧
             Fr.SubAt d (gdiag a) (U * Fr.rat g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
