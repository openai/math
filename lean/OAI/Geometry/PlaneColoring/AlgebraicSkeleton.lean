module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Rat

/-!
# Algebraic skeleton

A weighted boundary operator encodes each face of the sampled skeleton. Its
coefficients balance at each vertex of the face. Summing over faces, the
contributions along each edge cancel.
-/

public section
namespace OAI.Geometry.PlaneColoring

namespace Skel

/-- Consecutive-pair test against a pentagon, undirected. -/
@[expose] def Cons (l : Fin 5 → Fin 6) (i j : Fin 6) : Prop :=
  ∃ k, (i = l k ∧ j = l (k+1)) ∨ (j = l k ∧ i = l (k+1))

end Skel

/-- Abstract algebraic skeleton for the voices/orbit argument. -/
structure Skeleton where
  V : Type
  F : Type
  color : V → Fin 6
  Adj : V → V → Prop
  Inc : F → V → Prop
  Near : V → V → Prop
  colors : F → Finset (Fin 6)
  wt : F → V → V → ℚ

  /- Local finiteness. -/
  finite_adj (v) : Set.Finite {w | Adj v w}
  finite_inc (f) : Set.Finite {v | Inc f v}
  finite_faces (v) : Set.Finite {f | Inc f v}
  finite_near (v) : Set.Finite {w | Near v w}

  /- Graph and color rules. -/
  adj_symm {v w} : Adj v w → Adj w v
  adj_color {v w} : Adj v w → color v ≠ color w
  adj_inc {v w} : Adj v w → ∃ f, Inc f v ∧ Inc f w
  card_colors (f) : (colors f).card ≤ 3
  mem_colors {f i} : i ∈ colors f ↔ ∃ v, Inc f v ∧ color v = i
  near_refl (v) : Near v v
  near_symm {v w} : Near v w → Near w v
  near_color {v w} : Near v w → color v = color w

  /- Face boundary axioms. -/
  wt_ne {f v w} : wt f v w ≠ 0 → Inc f v ∧ Inc f w ∧ Adj v w
  wt_anti (f v w) : wt f v w = -wt f w v
  wt_vertex (f v) : ∑ᶠ w, wt f v w = 0
  wt_edge (v w) : ∑ᶠ f, wt f v w = 0

  /- Centers; their neighbors ("tips") are cyclically ordered by `turn`,
     which also cycles the tip colors. -/
  Center : V → Prop
  turn : V → Equiv.Perm V
  opp : V → Equiv.Perm V
  fan : V → V → F
  center_neighbor {c} : Center c → ∃ v, Adj c v
  center_near {c v} : Center c → Near c v → c = v
  no_center {c v} : Center c → Adj c v → ¬ Center v
  turn_fixed {c v} : ¬ Adj c v → turn c v = v
  turn_adj {c v} : Adj c (turn c v) ↔ Adj c v
  turn_trans {c v w} : Center c → Adj c v → Adj c w →
    ∃ n : ℕ, (turn c)^[n] v = w
  turn_neighbor {c v} : Center c → Adj c v → Adj v (turn c v)
  turn_color {c v w} : Center c → Adj c v → Adj c w →
    (color (turn c v) = color (turn c w) ↔ color v = color w)
  turn_two {c v} : Center c → Adj c v → color v ≠ color (turn c (turn c v))
  opp_fixed {c v} : ¬ Adj c v → opp c v = v
  opp_adj {c v} : Adj c (opp c v) ↔ Adj c v
  opp_ne {c v} : Center c → Adj c v → opp c v ≠ v
  opp_invol (c v) : opp c (opp c v) = v
  opp_color (c v) : color (opp c v) = color v
  opp_turn (c v) : opp c (turn c v) = turn c (opp c v)
  fan_inc {c v w} : Center c → Adj c v →
    (Inc (fan c v) w ↔ w = c ∨ w = v ∨ w = turn c v)
  fan_wt {c v} : Center c → Adj c v →
    wt (fan c v) c v = 1 ∧ wt (fan c v) c (turn c v) = -1
  is_fan {c f} : Center c → Inc f c → ∃ v, Adj c v ∧ f = fan c v

  /-- Edge-face rule, with opposition convention. -/
  compare {v w f x y} : Adj v w → Inc f x → Inc f y →
    color v = color x → color w = color y →
    ((Near v x ∧ ¬ (Center v ∧ opp v w = y)) ↔
     (Near w y ∧ ¬ (Center w ∧ opp w v = x)))

  /-- Shield rule: relative to any pentagon compatible with the center's fan,
      vertices near its tips have no bad triples. -/
  shield {c : V} {l : Fin 5 → Fin 6} :
    Center c → Function.Injective l → (∀ i, color c ≠ l i) →
    (∀ v, Adj c v → Skel.Cons l (color v) (color (turn c v))) →
    ∀ {v w f}, Adj c v → Near v w → Inc f w → ∀ i,
      colors f ≠ {color c, l i, l (i+2)} ∧
      colors f ≠ {l i, l (i+1), l (i+2)}

  /-- Existence of a seed. -/
  seed : ∃ (c : V) (l : Fin 5 → Fin 6), Center c ∧ Function.Injective l ∧
    (∀ i, color c ≠ l i) ∧
    (∀ v, Adj c v → Skel.Cons l (color v) (color (turn c v)))

  /-- We can discard components before exporting this interface. -/
  infinite {c} : Center c → Set.Infinite {v | Relation.ReflTransGen Adj c v}

end OAI.Geometry.PlaneColoring
