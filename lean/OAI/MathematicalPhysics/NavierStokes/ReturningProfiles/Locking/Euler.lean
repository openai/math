module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Chronicle.Rise
public import OAI.Analysis.IncompressibleFlow.Cubature.DiffusionStretching
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Passive step balance (Paper V §14.1)

Euler algebra to difference the physical and reported vorticity
equations. `balance` is the defect in the passive equation for the
normalized difference. It has three features:

* it's exactly the normalized difference of the original defects;
* it's linear in (base vorticity, vorticity difference, next such
  difference);
* it's stable to small changes of secant (time and velocity).

The latter lets us change secant **for the reports only**, and thus
avoid dividing small fixed errors by arbitrarily short lengths.

We take differences from the second history in §14.1 (the base,
here labeled 0) to the first (the tip).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Euler

open Locking Chronicle Analysis.IncompressibleFlow.Cubature
open scoped Analysis.VectorCalculus.FastVector

local notation "Field3" => R3 → R3

/-- Balance in the differenced equation. Here `d₀` and `d` are step
sizes, `q₀` is the base field and `Q` the normalized difference. -/
def balance (ν σ d₀ d : ℝ) (u₀ u q₀ Q Q' : Field3) :=
  Q' - Q - (d • (rate ν u Q + rate 0 (rise σ u₀ u) q₀)
    + rise σ d₀ d • rate ν u₀ q₀)

/-- Source per tip time; `r` here will be (rise of step size)/(tip step size). -/
def drive (ν r : ℝ) (u₀ δu q₀ : Field3) :=
  r • rate ν u₀ q₀ + rate 0 δu q₀

variable {ν σ d₀ d : ℝ} {u₀ u q₀ q : Field3}

/-! ### Identities -/

private lemma linear (h : Safe q) (h₀ : Safe q₀) :
    rate ν u (q - q₀) = rate ν u q - rate ν u q₀ :=
  funext fun x => rate_sub_right ν u (h.two x) (h₀.two x)

private lemma rate_smul (c : ℝ) : rate ν u (c • q) = c • rate ν u q := by
  have e : coordLaplacian (c • q) = c • coordLaplacian q := funext (coordLaplacian_const_smul c q)
  rw [rate_eq, e, smul_comm, lieBracket_op.const_smul_right_pi, ← smul_sub, ← rate_eq]

private lemma rate_smul_left (c : ℝ) : rate 0 (c • u) q = c • rate 0 u q := by
  rw [rate_eq, rate_eq, zero_smul, smul_sub, smul_zero, lieBracket_op.const_smul_left_pi]

private lemma rise_rate (h₀ : Safe u₀) (h : Safe u) (k₀ : Safe q₀) (k : Safe q) :
    rise σ (rate ν u₀ q₀) (rate ν u q) =
      rate ν u (rise σ q₀ q) + rate 0 (rise σ u₀ u) q₀ := by
  unfold rise
  have e : rate ν u q - rate ν u₀ q₀ = rate ν u (q - q₀) + rate 0 (u - u₀) q₀ :=
    funext fun x => rate_sub ν (h.diff x) (h₀.diff x) (k.two x) (k₀.two x)
  rw [rate_smul, rate_smul_left, e, smul_add]

lemma balance_rise (h₀ : Safe u₀) (h : Safe u) (k₀ : Safe q₀) (k : Safe q) (q₀' q' : Field3) :
    balance ν σ d₀ d u₀ u q₀ (rise σ q₀ q) (rise σ q₀' q') =
      rise σ (defect ν d₀ u₀ q₀ q₀') (defect ν d u q q') := by
  rw [balance, defect, defect, rise_sub, rise_sub, rise_smul, rise_rate h₀ h k₀ k]

lemma balance_sub {r₀ Q R Q' R' : Field3}
    (h₀ : Safe q₀) (k₀ : Safe r₀) (h : Safe Q) (k : Safe R) :
    balance ν σ d₀ d u₀ u (q₀ - r₀) (Q - R) (Q' - R') =
      balance ν σ d₀ d u₀ u q₀ Q Q' - balance ν σ d₀ d u₀ u r₀ R R' := by
  unfold balance
  rw [linear h k, linear h₀ k₀, linear h₀ k₀,
    sub_add_sub_comm (rate _ _ _), smul_sub, smul_sub (rise σ d₀ d)]
  abel

lemma balance_drive (hd : d ≠ 0) (Q Q' : Field3) :
    balance ν σ d₀ d u₀ u q₀ Q Q' =
      defect ν d u Q Q' - d • drive ν (rise σ d₀ d / d) u₀ (rise σ u₀ u) q₀ := by
  rw [balance, defect, drive, smul_add, smul_add, smul_smul, mul_div_cancel₀ _ hd]
  abel

/-! ### Source charges -/

variable {x : R3} {k : ℕ} {B M : ℝ}

lemma drive_safe {δu : Field3} {r : ℝ}
    (h₀ : Safe u₀) (h : Safe δu) (hq : Safe q₀) :
    Safe (drive ν r u₀ δu q₀) := by
  have s {v} (hv : Safe v) (μ) : Safe (rate μ v q₀) := by
    rw [rate_eq]
    exact (hq.lap.smul _).sub (hv.lie hq)
  exact ((s h₀ _).smul _).add (s h _)

lemma drive_cost {δu : Field3} {r : ℝ}
    (hk : k ≤ 4) (hM : 16 ≤ M) (hν : ‖ν‖ ≤ M) (hr : ‖r‖ ≤ M)
    (h₀ : JetBoundAt (k + 1) 1 1 u₀ x M)
    (h : JetBoundAt (k + 1) 1 1 δu x M)
    (hq : JetBoundAt (k + 2) 1 1 q₀ x B) :
    JetBoundAt k 1 1 (drive ν r u₀ δu q₀) x (M ^ 5 * B) := by
  refine (((jet_rate ν h₀ hq).const_smul r).add (jet_rate 0 h hq)).weaken ?_
  pay [hM, hr, hν, hq.nonneg, show (k : ℝ) ≤ 4 by exact_mod_cast hk]

/-! ### Stability -/

variable {d₁ d₂ L : ℝ} {u₁ u₂ Q Q' : Field3}

local notation "δd" => (rise σ d₀ d₁)
local notation "Δd" => (rise L d₀ d₂)
local notation "δu₁" => (rise σ u₀ u₁)
local notation "Δu₂" => (rise L u₀ u₂)

lemma balance_gap {ε : ℝ} (hM : 16 ≤ M) (hν : ‖ν‖ ≤ M) (he : 0 ≤ ε)
    (hd : 0 ≤ d₁) (hd₂ : ‖d₂‖ ≤ d₁ * M)
    (h₀ : JetBoundAt 1 1 1 u₀ x M)
    (h₁ : JetBoundAt 1 1 1 u₁ x M)
    (h : JetBoundAt 1 1 1 δu₁ x M)
    (hq : JetBoundAt 2 1 1 q₀ x M)
    (hQ : JetBoundAt 2 1 1 Q x M)
    (gd : ‖d₁ - d₂‖ ≤ d₁ * ε * M)
    (gd' : ‖δd - Δd‖ ≤ d₁ * ε * M)
    (gu : JetBoundAt 1 1 1 (u₁ - u₂) x (ε * M))
    (gu' : JetBoundAt 1 1 1 (δu₁ - Δu₂) x (ε * M)) :
    ‖balance ν L d₀ d₂ u₀ u₂ q₀ Q Q' x - balance ν σ d₀ d₁ u₀ u₁ q₀ Q Q' x‖ ≤
      d₁ * ε * M ^ 8 := by
  have z (w : Field3) : JetBoundAt 2 1 1 (w - w) x 0 := by rw [sub_self]; exact JetBoundAt.zero
  simp only [balance, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  rw [sub_sub_sub_cancel_left, add_sub_add_comm, ← sub_smul,
    ← sub_add_sub_cancel (d₁ • _) (d₂ • (rate ν u₁ Q x + rate 0 δu₁ q₀ x)),
    ← sub_smul, ← smul_sub, add_sub_add_comm (rate _ _ _ _)]
  pay [hM, he, hd, hd₂, gd, gd', norm_rate_le ν h₁ hQ, norm_rate_le 0 h hq,
    rate_lip ν h₁ hQ gu (z _), rate_lip 0 h hq gu' (z _), norm_rate_le ν h₀ hq, hν]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Euler
