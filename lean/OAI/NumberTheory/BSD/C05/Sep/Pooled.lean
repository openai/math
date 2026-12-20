module

public import OAI.NumberTheory.BSD.C05.Sep.Charge
public import OAI.NumberTheory.BSD.C05.Flags.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Blocks
open HeckeWeil.AR BSD.Sep
open scoped Classical BigOperators

variable {L : Type*} [RankLat L] {S P : Type*} [Fintype S] [Fintype P]
  (b : Blocks L S)

/-- Expected width from `n` independent sign charges. -/
def pooled (n : ℕ) (π : S → Equiv.Perm P) (x : F L) : ℝ :=
  𝔼 z : Fin n → P ⊕ P → Bool, b.width x (∑ t, charge π (z t))

/-- Allow specifying decidable equality when unfolding `pooled`. -/
lemma pooled_eq [DecidableEq P] (n : ℕ) (π : S → Equiv.Perm P) (x : F L) :
    b.pooled n π x = 𝔼 z : Fin n → P ⊕ P → Bool, b.width x (∑ t, charge π (z t)) := by
  unfold pooled
  exact Finset.expect_congr (by ext; simp) (fun _ _ => rfl)

end OAI.NumberTheory.ShaFiniteness.Blocks
