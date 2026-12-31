module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Selection as a subgeometry over a replication grid

The arithmetic construction will produce selected states inside
a larger geometry of points in full flag or local spaces, centered
and parallel to the anchor line. At each positive `Time` we interpret
a selected state as an ambient state on the corresponding repeated
label. The resulting family of states obeys all standard additivity
conditions, and all but countably many of the spare-axis conditions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Lab Filter EN

variable {K L : LabelKit}

/-- Family consistency axiom: product identifications for every conventional
slice and off a countable set of spare axes. -/
def Grid.Consistent (R : Grid K L) {G : Geo L} {A : Lab K}
    (x : ∀ t, State G (R.part t A)) : Prop :=
  ∀ᶠ d in Slice.tests,
    push (R.combine d A) (x d.lhs ⊗ₑ x d.rhs) = x d.total

/-- `H` sits inside `G` as such families. -/
structure Selector (R : Grid K L) (G : Geo L) (H : Geo K) where
  rep : ∀ t {A}, State H A → State G (R.part t A)
  rep_zero : ∀ t A, rep t (0 : State H A) = 0
  dist_sq : ∀ t {A} (x y : State H A),
    dist (rep t x) (rep t y) ^ 2 = t.val * dist x y ^ 2
  rep_push : ∀ t {A B} (e : Gate A B) (x : State H A),
    rep t (push e x) = push ((R.part t).gate e) (rep t x)
  rep_tens : ∀ t {A B} (x : State H A) (y : State H B),
    rep t (x ⊗ₑ y) = push ((R.part t).mul A B) (rep t x ⊗ₑ rep t y)
  rep_warm : ∀ t {A} (x : State H A) s, rep t (warm x s) = warm (rep t x) s
  consistent : ∀ {A} (x : State H A), R.Consistent (fun t => rep t x)
  /-- Saturation among consistent families: stable under relabeling. -/
  stable : ∀ {A B} (x : State H A) (e : ∀ t, Gate (R.part t A) (R.part t B)),
    R.Consistent (fun t => push (e t) (rep t x)) →
      ∃ y : State H B, ∀ t, rep t y = push (e t) (rep t x)
  /-- Saturation among consistent families: extracting product factors. -/
  extract : ∀ {A B} (x : State H (A.prod B))
      (fst : ∀ t, State G (R.part t A)) (snd : ∀ t, State G (R.part t B)),
    R.Consistent fst → R.Consistent snd →
    (∀ t, rep t x = push ((R.part t).mul A B) (fst t ⊗ₑ snd t)) →
      (∃ y : State H A, ∀ t, rep t y = fst t) ∧
      (∃ z : State H B, ∀ t, rep t z = snd t)

namespace Selector

variable {R : Grid K L} {G : Geo L} {H : Geo K} (S : Selector R G H)

theorem injective (t : Time) {A : Lab K} :
    Function.Injective (S.rep t (A := A)) := by
  intro x y h
  have hd := (S.dist_sq t x y).symm
  rw [h, dist_self, zero_pow (by decide)] at hd
  simpa [t.property.ne'] using hd

end Selector

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
