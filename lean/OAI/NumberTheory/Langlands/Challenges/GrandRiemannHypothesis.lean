module

public import OAI.NumberTheory.Langlands.Challenges.GeneralizedRamanujan

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Challenges

open Filter _root_.NumberField Topology Bridge

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

/-- The incomplete L-function. The Euler product away
from S converges for Re > 1, extends meromorphically to ℂ, and all zeros in
Re > 0 are on Re = 1/2 (also poles in Re > 0 are simple, on Re = 1).

We spell out the meaning using the integers `k s` (orders). Since equality
holds even at s, the assigned value at a pole is 0. -/
def IncompleteRH (S : Finset (FinPlace F)) (α : FinPlace F → Multiset ℂ) : Prop :=
  ∃ (L : ℂ → ℂ) (k : ℂ → ℤ),
    (∀ s : ℂ, 1 < s.re →
      let D := fun v => ((α v).map fun a => 1 - a * (v.q : ℂ) ^ (-s)).prod
      (∀ v ∉ S, D v ≠ 0) ∧ L s ≠ 0 ∧
        HasProd (fun v : {v // v ∉ S} => (D v.val)⁻¹) (L s)) ∧
    (∀ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, L z = (z - s) ^ k s * g z) ∧
    (∀ s : ℂ, 0 < s.re → 0 < k s → s.re = 1/2) ∧
    (∀ s : ℂ, 0 < s.re → k s < 0 → s.re = 1 ∧ k s = -1)

def Atlas.SatakeAway (A : Atlas C n) (π : Global C n) (S : Finset (FinPlace F))
    (α : FinPlace F → Multiset ℂ) : Prop :=
  ∀ v ∉ S, A.SatakeMatch π v (α v)

/-- The grand Riemann hypothesis for the standard and Rankin–Selberg L-functions
of unitary cuspidal representations of general linear groups over number fields. -/
theorem grandRiemannHypothesis (F : Type) [Field F] [NumberField F] :
    ∃ (C : Completions F) (A : ∀ n, Atlas C n),
      (∀ n, n ≠ 0 → (A n).Sound ∧ ∃ π, (A n).Cusp π) ∧
      (∀ n m, n ≠ 0 → m ≠ 0 → ∀ π τ, (A n).Cusp π → (A m).Cusp τ →
        ∃ S α β, (A n).SatakeAway π S α ∧ (A m).SatakeAway τ S β) ∧
      (∀ n, n ≠ 0 → ∀ π S α, (A n).Cusp π → (A n).SatakeAway π S α → IncompleteRH S α) ∧
      (∀ n m, n ≠ 0 → m ≠ 0 → ∀ π τ S α β, (A n).Cusp π → (A m).Cusp τ →
        (A n).SatakeAway π S α → (A m).SatakeAway τ S β →
        IncompleteRH S (fun v => (α v).bind fun a => (β v).map fun b => a * b)) := by
  obtain ⟨B, h⟩ := Carta.exists_autRH F
  refine ⟨completions F, fun n => atlas (B n), ?_, ?_, ?_, ?_⟩
  · intro n hn
    let _ : NeZero n := ⟨hn⟩
    obtain ⟨π, hp⟩ := h.exists_cusp n
    exact ⟨sound _ (h.charter n), π, (cusp _).mpr hp⟩
  · intro n m hn hm π τ hp ht
    let _ : NeZero n := ⟨hn⟩
    let _ : NeZero m := ⟨hm⟩
    obtain ⟨S, α, β, ha, hb⟩ := h.exists_data ((cusp _).mp hp) ((cusp _).mp ht)
    exact ⟨S, α, β, fun v hv => (satake _).mpr (ha v hv), fun v hv => (satake _).mpr (hb v hv)⟩
  · intro n hn π S α hp ha
    let _ : NeZero n := ⟨hn⟩
    exact h.standard (S := S) (α := α) ((cusp _).mp hp) (fun v hv => (satake _).mp (ha v hv))
  · intro n m hn hm π τ S α β hp ht ha hb
    let _ : NeZero n := ⟨hn⟩
    let _ : NeZero m := ⟨hm⟩
    exact h.pair (S := S) (α := α) (β := β) ((cusp _).mp hp) ((cusp _).mp ht)
      (fun v hv => (satake _).mp (ha v hv)) (fun v hv => (satake _).mp (hb v hv))

end OAI.NumberTheory.Langlands.Challenges
