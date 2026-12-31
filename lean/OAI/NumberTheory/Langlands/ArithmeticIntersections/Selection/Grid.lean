module

public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.PosReal
public import Mathlib.Order.Filter.Cocardinal

/-!
# Label replication grid

Bookkeeping for the selection and dilation arguments
(Paper 1 realization:sec:En). We index powers by positive real
`Time`, standing for a fraction (or multiple) of repetitions; add
times by concatenation. At each time `t` we use a repetition functor
`part t`. Slots split into two subsets according to `Slice`s; all
splittings are compatible with gates and product labels. There are
two sorts of slices:

* a conventional splitting for each equality of times `s + t = u`;
* a splitting in half at each spare axis.

The flip at a spare axis commutes with all splittings other than its
own. We don't need any associativity coherence on the splittings.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Lab Filter

noncomputable section

/-- Fraction (or multiple) of slots; squared norms scale like this. -/
abbrev Time := PosReal

def Time.half (t : Time) : Time := ⟨t.val / 2, half_pos t.property⟩

abbrev Axis := ℕ → Bool

inductive Slice where
  | plus (s t u : Time) (h : s.val + t.val = u.val)
  | half (i : Axis) (t : Time)

namespace Slice

abbrev lhs : Slice → Time
  | plus s _ _ _ => s
  | half _ t => t.half

abbrev rhs : Slice → Time
  | plus _ t _ _ => t
  | half _ t => t.half

abbrev total : Slice → Time
  | plus _ _ u _ => u
  | half _ t => t

theorem add (d : Slice) : d.lhs.val + d.rhs.val = d.total.val := by
  cases d with
  | plus _ _ _ h => exact h
  | half _ t => exact add_halves _

def axis : Slice → Option Axis
  | plus .. => none
  | half i _ => some i

/-- Test on all conventional slices and, off a countable set of axes,
on every spare slice as well. -/
def tests : Filter Slice := comap axis (pure none ⊔ map some cocountable)

instance : CountableInterFilter tests := by
  unfold tests
  have : CountableInterFilter (cocountable : Filter Axis) :=
    cardinalInterFilter_aleph_one_iff.mp inferInstance
  rw [← principal_singleton]
  infer_instance

variable {p : Slice → Prop}

theorem tests_plus (hp : ∀ᶠ d in tests, p d) (s t u : Time) (h) :
    p (plus s t u h) := by
  obtain ⟨v,hv,hp⟩ := hp
  exact hp (mem_sup.mp hv).1

theorem tests_half (hp : ∀ᶠ d in tests, p d) :
    ∀ᶠ i in cocountable, ∀ t, p (half i t) := by
  obtain ⟨v,hv,hp⟩ := hp
  exact mem_of_superset (mem_map.mp (mem_sup.mp hv).2) (fun i hi t => hp hi)

theorem tests_avoid (i : Axis) :
    ∀ᶠ d in tests, d.axis ≠ some i := by
  refine ⟨{x | x ≠ some i}, mem_sup.mpr ⟨?_, ?_⟩, fun _ h => h⟩
  · simp
  · exact mem_map.mpr (mem_of_superset (eventually_cocardinal_ne i)
      fun _ h e => h (Option.some.inj e))

end Slice

/-- Gridded repetition. A spare `flip` flips **all** slots along one spare axis.
The identities are given on letters since these are internal label gates. -/
structure Grid (K L : LabelKit) where
  part : Time → KitFun K L
  combine : ∀ (d : Slice) A,
    Gate ((part d.lhs A).prod (part d.rhs A)) (part d.total A)
  combine_gate : ∀ (d : Slice) {A B} (e : Gate A B) (x : part d.lhs A) (y : part d.rhs A),
    (part d.total).gate e (combine d A (x, y)) =
    combine d B ((part d.lhs).gate e x, (part d.rhs).gate e y)
  combine_pair : ∀ (d : Slice) {A B} (x : part d.lhs A) (y : part d.lhs B)
      (z : part d.rhs A) (w : part d.rhs B),
    combine d (A.prod B) ((part d.lhs).mul A B (x, y), (part d.rhs).mul A B (z, w)) =
    (part d.total).mul A B (combine d A (x, z), combine d B (y, w))
  flip : Axis → ∀ t A, Gate (part t A) (part t A)
  flip_spec : ∀ i t A (x y : part t.half A),
    flip i t A (combine (.half i t) A (x, y)) = combine (.half i t) A (y, x)
  flip_combine : ∀ i (d : Slice), d.axis ≠ some i →
    ∀ A (x : part d.lhs A) (y : part d.rhs A),
    flip i d.total A (combine d A (x, y)) =
      combine d A (flip i d.lhs A x, flip i d.rhs A y)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
