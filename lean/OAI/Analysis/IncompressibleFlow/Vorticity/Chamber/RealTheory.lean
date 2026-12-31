module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set
open scoped NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber

local notation "VF" => R3 → R3

section Linear
-- Same formulation for the three linear equations.
-- Name binders just for reference.

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P : (ℝ → ℝ) → (ℝ → VF) → (ℝ → R3 → E) → (ℝ → R3 → E) → Set ℝ → Prop)
  (sol : ℝ → (ℝ → ℝ) → (ℝ → VF) → (ℝ → R3 → E) → ℝ → (R3 → E) → ℝ → R3 → E)

/-- Classical solution with loss of six spatial derivatives. -/
abbrev SolvesReal : Prop :=
  ∀ ⦃k : ℕ⦄ (_ : 2 ≤ k) {a b L ν : ℝ}
    {v : ℝ → VF} {F : ℝ → R3 → E} {f : R3 → E},
    0 < L → a ≤ b → b - a ≤ 4 → 0 ≤ ν →
    CxRPer (k+6 : ℕ) L v (Icc a b) →
    CxRPer (k+6 : ℕ) L F (Icc a b) → SpatiallyPeriodic (k+6 : ℕ) L f →
  CxPer k L (sol L (fun _ => ν) v F a f) (Icc a b) ∧
  P (fun _ => ν) v F (sol L (fun _ => ν) v F a f) (Icc a b)

/-- Uniqueness among C² solutions. -/
abbrev UniqueReal : Prop :=
  ∀ ⦃a b L ν : ℝ⦄
    ⦃v : ℝ → VF⦄ ⦃F w : ℝ → R3 → E⦄ ⦃f : R3 → E⦄,
    0 < L → a ≤ b → 0 ≤ ν →
    CxRPer 2 L v (Icc a b) → CxRPer 2 L F (Icc a b) →
    CxPer 2 L w (Icc a b) →
    P (fun _ => ν) v F w (Icc a b) → w a = f →
  EqOn w (sol L (fun _ => ν) v F a f) (Icc a b)

/-- Linear high norms from just one low norm: sup of velocity gradient. -/
abbrev HighReal : Prop :=
  ∀ k : ℕ,
  ∃ c : ℕ, ∀ {a b L ν : ℝ} {B G A : ℝ}
    {v : ℝ → VF} {F w : ℝ → R3 → E},
    0 < L → a ≤ b → b - a ≤ 4 → 0 ≤ ν →
    2 ≤ B → 1 ≤ G → L ≤ B → L⁻¹ ≤ B →
    0 ≤ A →
    CxRPer (k+5 : ℕ) L v (Icc a b) →
    CxRPer (k+5 : ℕ) L F (Icc a b) →
    CxPer (k+5 : ℕ) L w (Icc a b) →
    P (fun _ => ν) v F w (Icc a b) →
    bcNorm (k+5) (w a) ≤ A →
    (∀ t ∈ Icc a b, bcNorm (k+5) (v t) ≤ B) →
    (∀ t ∈ Icc a b, bcNorm (k+5) (F t) ≤ A) →
    (∀ t ∈ Icc a b, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ G) →
  ∀ t ∈ Icc a b, bcNorm k (w t) ≤ (B * Real.exp G) ^ c * A

end Linear

/-- Wellposedness. -/
class RealExistCore : Prop where
  /-- A priori C¹ bound implies existence to the end. -/
  regular_real {k : ℕ} (hk : 2 ≤ k) {a b L ν : ℝ} {H F : ℝ → VF} {f : VF}
      (hL : 0 < L) (hab : a ≤ b) (hd : b - a ≤ 4) (hn : 0 ≤ ν)
      (hH : CxRPer (k+6 : ℕ) L H (Icc a b))
      (hF : CxRPer (k+6 : ℕ) L F (Icc a b)) (hf : SpatiallyPeriodic (k+6 : ℕ) L f)
      (G : ℝ)
      (ha : ∀ t ∈ Icc a b, Regular k L (fun _ => ν) H F a f t →
        bcNorm 1 (chamber L (fun _ => ν) H F a f t) ≤ G) :
    Regular k L (fun _ => ν) H F a f b
  /-- Uniqueness of the classical solution. -/
  eq_chamber_real {a b L ν : ℝ} {H F w : ℝ → VF} {f : VF}
      (hL : 0 < L) (hab : a ≤ b) (hn : 0 ≤ ν)
      (hH : CxRPer 2 L H (Icc a b)) (hF : CxRPer 2 L F (Icc a b))
      (hw : CxPer 2 L w (Icc a b))
      (he : VorticityEquation (fun _ => ν) (induced L H w) F w (Icc a b)) (hi : w a = f) :
    EqOn w (chamber L (fun _ => ν) H F a f) (Icc a b)
  solve_vorts_real : SolvesReal VorticityEquation vorts
  eq_vorts_real : UniqueReal VorticityEquation vorts
  solve_impulse_real : SolvesReal Impulses impulse
  eq_impulse_real : UniqueReal Impulses impulse
  solve_passive_real : SolvesReal (E := ℝ) Passive passive
  eq_passive_real : UniqueReal (E := ℝ) Passive passive

export RealExistCore (regular_real eq_chamber_real solve_vorts_real eq_vorts_real
  solve_impulse_real eq_impulse_real solve_passive_real eq_passive_real)

/-- High norms, losing five derivatives instead of working directly in Hölder spaces. -/
class RealEnergyCore : Prop where
  /-- Crude bound for a chamber. Low norms: vorticity and velocity gradient in sup. -/
  high_real (k : ℕ) :
    ∃ c : ℕ, ∀ {a b L ν : ℝ} {B G : ℝ} {H F w : ℝ → VF},
      0 < L → a ≤ b → b - a ≤ 4 → 0 ≤ ν →
      2 ≤ B → 1 ≤ G → L ≤ B → L⁻¹ ≤ B →
      CxRPer (k+5 : ℕ) L H (Icc a b) →
      CxRPer (k+5 : ℕ) L F (Icc a b) →
      CxPer (k+5 : ℕ) L w (Icc a b) →
      VorticityEquation (fun _ => ν) (induced L H w) F w (Icc a b) →
      bcNorm (k+5) (w a) ≤ B →
      (∀ t ∈ Icc a b, bcNorm (k+5) (H t) ≤ B) →
      (∀ t ∈ Icc a b, bcNorm (k+5) (F t) ≤ B) →
      (∀ t ∈ Icc a b, ∀ x, ‖w t x‖ ≤ G) →
      (∀ t ∈ Icc a b, ∀ x, ‖fderiv ℝ (induced L H w t) x‖ ≤ G) →
    ∀ t ∈ Icc a b, bcNorm k (w t) ≤ (B * Real.exp G) ^ c
  vorts_high_real : HighReal VorticityEquation
  impulse_high_real : HighReal Impulses
  passive_high_real : HighReal (E := ℝ) Passive

export RealEnergyCore (high_real vorts_high_real impulse_high_real passive_high_real)

/-- Stability. -/
class VarPairTheory : Prop where
  /-- Linearized chamber estimate: the feedback `w ↦ v` is allowed an error of size `A`,
  treated like initial data or forcing. `v₀, w₀` are written separately to allow the
  finite difference equation as well; only `w₀` needs to be solenoidal. -/
  linear (k : ℕ) :
    ∃ c : ℕ, ∀ {a b L : ℝ} {ν : ℝ → ℝ} {B G A : ℝ}
      {v₀ w₀ v F w : ℝ → VF},
      0 < L → a ≤ b → b - a ≤ 4 → (Visc ν (Icc a b) ∨ ν = 0) →
      2 ≤ B → 1 ≤ G → L ≤ B → L⁻¹ ≤ B →
      0 ≤ A →
      CxRPer (k+12 : ℕ) L v₀ (Icc a b) →
      CxRPer (k+12 : ℕ) L w₀ (Icc a b) →
      CxRPer (k+12 : ℕ) L v (Icc a b) →
      CxRPer (k+12 : ℕ) L F (Icc a b) →
      CxPer (k+12 : ℕ) L w (Icc a b) →
      VorticityEquation ν v₀ (fun t => F t - lieTwo (v t) (w₀ t)) w (Icc a b) →
      (∀ t ∈ Icc a b, coordDivergence (w₀ t) = 0) →
      (∀ t ∈ Icc a b, bcNorm (k+12) (v₀ t) ≤ B) →
      (∀ t ∈ Icc a b, bcNorm (k+12) (w₀ t) ≤ B) →
      (∀ t ∈ Icc a b, ∀ x, ‖fderiv ℝ (v₀ t) x‖ ≤ G) →
      (∀ t ∈ Icc a b, ∀ x, ‖w₀ t x‖ ≤ G) →
      bcNorm (k+12) (w a) ≤ A →
      (∀ t ∈ Icc a b, bcNorm (k+12) (F t) ≤ A) →
      (∀ t ∈ Icc a b, bcNorm (k+12) (v t - biotSavart L (w t)) ≤ A) →
    ∀ t ∈ Icc a b, bcNorm k (w t) ≤ (B * Real.exp G) ^ c * A

/-- Chambers, real case: constant viscosity (including Euler);
the linearized estimate also allows variable positive viscosity. -/
class RealTheory : Prop extends RealExistCore, RealEnergyCore, VarPairTheory

lemma visc_const {I : Set ℝ} {c : ℝ} (h : 0 ≤ c) :
    Visc (fun _ => c) I ∨ (fun _ : ℝ => c) = 0 := by
  rcases h.eq_or_lt with h | h
  · subst c; exact .inr rfl
  · exact .inl (visc_real h)

/-- Curl the impulse equation and identify a solution. -/
lemma curl_match [RealExistCore] {a b L ν : ℝ} {v F m z : ℝ → R3 → R3}
    (hL : 0 < L) (hab : a ≤ b) (hν : 0 ≤ ν)
    (hv : CxRPer 2 L v (Icc a b))
    (hF : CxRPer 3 L F (Icc a b))
    (hm : CxPer 3 L m (Icc a b))
    (hz : CxPer 2 L z (Icc a b))
    (hi : Impulses (fun _ => ν) v F m (Icc a b))
    (ho : VorticityEquation (fun _ => ν) v (fun t => curl (F t)) z (Icc a b))
    (ha : curl (m a) = z a) :
    ∀ t ∈ Icc a b, curl (m t) = z t := by
  have hc := hi.curl hL (.const ν) hv (hF.of_le (by decide)) hm
  have hcF : CxRPer 2 L (fun t => curl (F t)) (Icc a b) :=
    hF.lin hL .curl (by decide)
  intro t ht
  exact (eq_vorts_real hL hab hν hv hcF (hm.lin hL .curl (by decide)) hc ha ht).trans
    (eq_vorts_real hL hab hν hv hcF hz ho rfl ht).symm

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
