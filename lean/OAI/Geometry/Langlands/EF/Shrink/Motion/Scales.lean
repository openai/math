module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.MainDesk
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Provision
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-!
# EF Shrink: Scale comparisons for Motion
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

set_option autoImplicit false

open Filter Page

theorem Provision.windows : Provision.Windows := by
  intro D cap E a L hL
  evas n =>
    constructor <;> evprove => grows [hL]

variable {L : ℕ} (hL : 100 ≤ L)

private theorem rowCard (s : Scale) : Nat.card (Row s) = s.P := by
  rw [Nat.card_eq_fintype_card, s.P_eq]
  simp [Row, Face, ZMod.card]

include hL

private theorem fit (steps : ℕ) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L,n⟩
      ∃ g, Space s g ∧ g.cost steps ≤ s.tiny 80 := by
  evas n =>
    intro s
    have large : 1000 ≤ s.h^2 := by evprove => grows [hL]
    have fits : s.tiny 81 < 2^(s.h^2) := by evprove => grows [hL]
    let g : TCGrid := ⟨_, _, large, fits⟩
    refine ⟨g, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · evprove => grows [hL]
    · unfold Light; evprove => grows [hL]
    · dsimp only [g]; evprove => grows [hL]
    · dsimp only [g]; evprove => grows [hL]
    · rw [width_fun, width_zmodTwo, mul_one, Nat.card_fin]
      dsimp only [g]; evprove => grows [hL]
    · rw [rowCard]; dsimp only [g]; evprove => grows [hL]
    · rw [Nat.card_prod, rowCard]; dsimp only [g]; evprove => grows [hL]
    · rw [Nat.card_fin]; dsimp only [g]; evprove => grows unfold [pages] [hL]
    · dsimp only [TCGrid.cost, g]; evprove => grows [hL]

private theorem room (d k r : ℕ) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L,n⟩
      ∀ u ≤ s.b, Room s u k d r := by
  evas n =>
    intro s u hu
    constructor
    · constructor
      · constructor
        · rw [← Nat.card_eq_fintype_card, rowCard]; evprove => grows [hL]
        · rw [Nat.card_fin]; evprove => grows unfold [pages] [hL]
        all_goals evprove => grows [hL]
      · rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; revert u
        evprove => grows [hL]
      · rw [Nat.card_prod, Nat.card_fin]; revert u
        evprove => grows [hL]
      all_goals evprove => grows [hL]
    all_goals evprove => grows [hL]

private theorem ready (d k r d' : ℕ) (A : Type) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L,n⟩
      ∀ u ≤ s.b, Ready s u k d r d' A := by
  evas n =>
    intro s
    have R : ∀ u ≤ s.b, Room s u k d r := by evuse room hL d k r
    intro u hu
    constructor
    · exact R u hu
    all_goals unfold Light
    case walk =>
      let c (i : ℕ) := Nat.card (Walk d i)
      intro i hi
      apply le_trans (Finset.le_sup (f := c) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
      evprove => grows [hL]
    case test =>
      rw [Nat.card_fin]; revert u
      evprove => grows [hL]
    all_goals evprove => grows [hL]

omit hL in
theorem ample : Ample := by
  intro d k r d' A steps L hL
  exact (ready hL d k r d' A).and (fit hL steps)

end Motion

end OAI.Geometry.Langlands.EF.Shrink
