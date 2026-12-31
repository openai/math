module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tile interfaces in Shrink
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

/-- A tile has finite nodes and directed edges (demand and supply).
Loops and multiple edges are allowed. `false` denotes the source endpoint,
`true` the target endpoint.

The supply graph connects the nodes. The formulation of connectivity as
“edgewise constant labeling is constant” also works for label types other than
`Bool` (`Tile.constant`).

There are two placements, indexed by `Bool`; `keep` says which supply edges
will survive in each placement. Every edge must survive in at least one. -/
structure Tile where
  Node : Type
  Dem : Type
  Sup : Type
  [fintypeNode : Fintype Node]
  [fintypeDem : Fintype Dem]
  [fintypeSup : Fintype Sup]
  [nontrivialNode : Nontrivial Node]
  [nonemptyDem : Nonempty Dem]
  [nonemptySup : Nonempty Sup]
  dport : Dem → Bool → Node
  sport : Sup → Bool → Node
  keep : Bool → Sup → Bool
  ex_keep (e : Sup) : ∃ b, keep b e = true
  linked (f : Node → Bool) :
    (∀ e, f (sport e false) = f (sport e true)) → ∀ x y, f x = f y

attribute [instance]
  Tile.fintypeNode Tile.fintypeDem Tile.fintypeSup
  Tile.nontrivialNode Tile.nonemptyDem Tile.nonemptySup

/-- Family of allowed distance matrices, later instantiated from a `World`. -/
abbrev Distances := (ι : Type) → (ι → ι → ℝ) → Prop

namespace Tile
variable (t : Tile)

abbrev Kept (b : Bool) := {e : t.Sup // t.keep b e = true}

/-- Probability of edge survival under a uniform placement bit. -/
def prob (e : t.Sup) : ℝ :=
  (∑ b : Bool, if t.keep b e then (1 : ℝ) else 0) / 2

def Spectral (W : Distances) (ρ : ℝ) : Prop :=
  ∀ d, W t.Node d →
    (∑ e, d (t.dport e false) (t.dport e true) ^ 2) ≤
      ρ * ∑ e, d (t.sport e false) (t.sport e true) ^ 2 / t.prob e

/-- A bundle tile sends all demands through a single supply edge. -/
structure Bundle : Prop where
  single : Subsingleton t.Sup
  parallel (d : t.Dem) (s : t.Sup) (b : Bool) : t.dport d b = t.sport s b
  retain (b : Bool) (s : t.Sup) : t.keep b s = true

theorem constant {α : Type*} (f : t.Node → α)
    (h : ∀ e, f (t.sport e false) = f (t.sport e true)) (x y : t.Node) :
    f x = f y := by
  classical
  have := t.linked (fun z => decide (f z = f x)) (fun e => by rw [h]) y x
  symm; simpa using this

theorem prob_values (e : t.Sup) : t.prob e = 1 / 2 ∨ t.prob e = 1 := by
  rcases t.ex_keep e with ⟨_ | _, h⟩
  · cases g : t.keep true e <;> norm_num [prob, h, g]
  · cases g : t.keep false e <;> norm_num [prob, h, g]

theorem prob_pos (e : t.Sup) : 0 < t.prob e := by
  rcases t.prob_values e with h | h <;> norm_num [h]

theorem half_le_prob (e : t.Sup) : 1 / 2 ≤ t.prob e := by
  rcases t.prob_values e with h | h <;> norm_num [h]

theorem prob_le_one (e : t.Sup) : t.prob e ≤ 1 := by
  rcases t.prob_values e with h | h <;> norm_num [h]

variable {t}

theorem Bundle.bijective (h : t.Bundle) (s : t.Sup) : Function.Bijective (t.sport s) := by
  classical
  have hr (x : t.Node) : x = t.sport s false ∨ x = t.sport s true := by
    have := t.constant (fun x => x = t.sport s false ∨ x = t.sport s true) ?_ x (t.sport s false)
    · simpa using this
    · intro e
      rw [h.single.allEq e s]
      simp
  have hne : t.sport s false ≠ t.sport s true := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne t.Node
    intro he
    apply hxy
    rcases hr x with rfl | rfl <;> rcases hr y with rfl | rfl <;> simp [he]
  constructor
  · rintro (_ | _) (_ | _) <;> simp [hne, hne.symm]
  · intro x; rcases hr x with rfl | rfl <;> exact ⟨_, rfl⟩

end Tile

end OAI.Geometry.Langlands.EF.Shrink
