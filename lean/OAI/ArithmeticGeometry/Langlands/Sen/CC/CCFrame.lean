module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois
public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.Analysis.Langlands.MNA.NA

/-!
# Cyclotomic frames and matching conditions

Work at a fixed FF annulus containing the unit circle. The coefficients
`U` are meant to be the Taylor coefficients, in χ−1, of the action on
the frame. We only ask for finite-order estimates here.

The second estimate concerns motions of ε which need not come from Galois.
After dividing by the moved frame (on the right), we expect the Taylor
series to obey Frobenius gluing when evaluated at the effective χ−1
(namely (ψt−t)/t). We state the resulting finite-order gluing estimate.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF Filter
open scoped Analysis.Langlands.MNA

abbrev Flat (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)

/-- A motion via transporting tilted coefficients. -/
structure Twist (p : ℕ) [Fact p.Prime] where
  f : Flat p →+* Flat p
  isom (x) : ‖f x‖ = ‖x‖

/-- Parameter for the closed annulus [s, sp]. -/
structure Band (p : ℕ) where
  s : ℝ
  pos : 0 < s
  lt : s < 1
  gt : 1 < s * p

variable {p : ℕ}

namespace Band

variable (b : Band p)

/-- Annulus. -/
abbrev I : Region := .Icc b.s (b.s * p) b.pos (b.lt.trans b.gt).le

/-- Lower boundary. -/
abbrev J : Region := .circle b.s b.pos

lemma unit_le : Region.unit ≤ b.I := Region.unit_le ⟨b.lt.le, b.gt.le⟩

lemma le : b.J ≤ b.I := Region.circle_le ⟨le_rfl, (b.lt.trans b.gt).le⟩

lemma fits : Region.Fits ((p : ℝ) ^ (1 : ℤ)) b.I b.J := by
  rw [zpow_one]
  refine ⟨fun s hs => ?_, False.elim⟩
  rw [Region.mem_circle.mp hs]
  exact ⟨(b.lt.trans b.gt).le, le_rfl⟩

variable [Theory] [Fact p.Prime]

abbrev R := Bt p (Cp p) b.I

abbrev S := Bt p (Cp p) b.J

/-- Restriction from annulus to lower boundary. -/
abbrev res : b.R →ₐ[ℚ_[p]] b.S := B.res p _ b.le

/-- Frobenius to lower boundary. -/
abbrev phi : b.R →ₐ[ℚ_[p]] b.S := B.phi p _ 1 b.fits

/-- Restriction to unit circle. -/
abbrev center : b.R →ₐ[ℚ_[p]] Bt p (Cp p) .unit := B.res p _ b.unit_le

end Band

variable [Theory] [Fact p.Prime]

namespace Twist

variable (ψ : Twist p)

/-- Motion precision hypothesis. -/
def Small (h : ℕ) : Prop :=
  ‖ψ.f (eps p (Cp p)) - eps p (Cp p)‖ ≤ ((p : ℝ) ^ (p ^ h : ℕ))⁻¹

/-- Motion of functions. -/
abbrev map (I : Region) : Bt p (Cp p) I →ₐ[ℚ_[p]] Bt p (Cp p) I :=
  B.map p I ψ.f (fun x => (ψ.isom x).le)

/-- Displacement of t. -/
def delta (I : Region) : Bt p (Cp p) I :=
  ψ.map I (t p (Cp p) I) - t p (Cp p) I

/-- Relative displacement at the lower boundary. -/
def z (b : Band p) : b.S :=
  ψ.delta b.J * Ring.inverse (t p (Cp p) b.J)

end Twist

/-- Scalar estimate for motions, and invertibility of t at the endpoint. -/
structure Boundary (b : Band p) : Prop where
  unit : IsUnit (t p (Cp p) b.J)
  bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ ψ : Twist p, ψ.Small h →
    ‖ψ.delta b.I‖ ≤ C * ((p : ℝ) ^ h)⁻¹ ∧ ‖ψ.z b‖ ≤ C * ((p : ℝ) ^ h)⁻¹

/-- Frame (columns in constant coordinates) together with Taylor data. -/
structure Frame (b : Band p) (d : Type) [Fintype d] [DecidableEq d] where
  B : Matrix d d b.R
  Binv : Matrix d d b.R
  B_mul : B * Binv = 1
  Binv_mul : Binv * B = 1
  U : ℕ → Matrix d d b.R
  U_zero : U 0 = B

variable {b : Band p} {d : Type} [Fintype d] [DecidableEq d]

/-- Coefficient after dividing by the moved frame. -/
def Frame.transport (F : Frame b d) (ψ : Twist p) (i : ℕ) : Matrix d d b.R :=
  F.U i * F.Binv.map (ψ.map b.I)

/-- Scalar parameter χ−1. -/
def param (g : Gp p) : ℚ_[p] := cycloQ ℚ_[p] p g - 1

structure Matching (ρ : Gp p →* Matrix d d ℚ_[p]) (F : Frame b d) : Prop where
  /-- Error estimate for truncation on Galois elements. -/
  galois (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ g : Gp p, ‖param g‖ ≤ r →
    ‖(ρ g).map (algebraMap _ b.R) * (g • F.B) -
      ∑ i ∈ Finset.range N, param g ^ i • F.U i‖ ≤ C * ‖param g‖ ^ N
  /-- Error estimate for gluing at endpoints. -/
  twist (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ ψ : Twist p, ψ.Small h →
    ‖∑ i ∈ Finset.range N, ψ.z b ^ i •
      ((F.transport ψ i).map b.phi - (F.transport ψ i).map b.res)‖ ≤
      C * (((p : ℝ) ^ h)⁻¹) ^ N

end OAI.ArithmeticGeometry.Langlands.Sen.CC
