module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Service
public import Mathlib.Analysis.Meromorphic.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples

open Abelian Ports Filter MeasureTheory

set_option autoImplicit false
variable (X : Machine)

def phi (H : X.M.Primary) : Finset Nat.Primes → ℂ → ℝ :=
  X.potential H (eye _)

/-- One-step Tate displacement. -/
def Step : Prop :=
  ∀ S, Guard S → ∀ H J : X.M.Entries S,
    (X.M.systemOf H).Shift (X.M.systemOf J) 1 →
    ∀ᵐ z ∂volume, phi X J.obj S z = phi X H.obj S (z + 1)

/-- The comparison for one geometric input. -/
structure Suite (a : Atlas) (d : ℕ) (parity : ℕ → Prop) (D : EulerProduct ℚ)
    (H : X.M.Primary) (Extra : Profile → (ℕ → Profile) → Prop) : Prop where
  arithmetic : ∃ J : ℕ → X.M.Primary,
    let V := X.M.repr H.obj
    let W n := X.M.repr (J n).obj
    Formula a d parity D V W ∧ Extra V W
  entry (S) : X.M.entry S H ↔ Supports d D S
  displacement (n : ℕ) (J : X.M.Primary) (h : (X.M.repr H.obj).Shift (X.M.repr J.obj) n)
      (S : Finset Nat.Primes) :
    (X.M.entry S J ↔ Supports d D S) ∧
    (Guard S → Supports d D S →
      ∀ᵐ z ∂volume, phi X J S z = phi X H S (z + n))
  realize : ∃ f : ℂ → ℂ,
    Meromorphic f ∧
    (∀ s : ℂ, 3/2 < s.re → AnalyticAt ℂ f s ∧ f s ≠ 0 ∧ f s = D.L s) ∧
    ∀ S, Guard S → Supports d D S →
      LocallyIntegrable (phi X H S) ∧
      restore D (phi X H S) S =ᵐ[volume] fun z => Real.log ‖f (z+1)‖

/-- The joint comparison. -/
def Comparison (P : Pantry X.M) (C : Compass X.M) : Prop :=
  Step X ∧ ∃ a : Atlas, a.j = X.M.j ∧ a.c = X.M.conjugation ∧
    (∀ A (h : Curve A), EulerOk A ∧
      ∀ D, IsEuler A D →
        Suite X a 2 (fun _ => True) D (P.input A (P.av h.1)) (EllipticData a A)) ∧
    Suite X a 1 Even tateEuler (P.input _ P.gm_valid) (fun V _ => PinsBetti V a.j gm) ∧
    Suite X a 1 Odd circleEuler C.circle (fun V _ => PinsCircle a V)

theorem Comparison.arithmetic {X : Machine} {P : Pantry X.M} {C : Compass X.M}
    (h : Comparison X P C) : ArithmeticSamples := by
  obtain ⟨_, a, _, _, av, tate, circle⟩ := h
  refine ⟨a, fun A hA => ⟨(av A hA).1, fun D hD => ?_⟩, ?_, ?_⟩
  · obtain ⟨_, hf⟩ := ((av A hA).2 D hD).arithmetic
    exact ⟨_, _, hf⟩
  · obtain ⟨_, hf⟩ := tate.arithmetic
    exact ⟨_, _, hf⟩
  · obtain ⟨_, hf⟩ := circle.arithmetic
    exact ⟨_, _, hf⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples
