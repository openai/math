module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Cabs

/-!
# Single block specification

This interface for the Tanner lock gadgets uses a fixed graph
wholly at standard scale, reusable throughout a fabric. It only
concerns one copy of the graph. The larger fabric is formed by
attaching boundary occurrences at vertices.

See ADS on the fabrication lemma, in particular:

* vertex expansion,
* clearance,
* restricted swap matrices.

Here:

* A `Deck` is what's visible from outside (cf. `Code.Cabs`).
* A `Brace` includes additional engineering data: cuts, tuning
  legs, sites for boundary attachments.
* The guarantees include invertibility of a restricted swap
  matrix on just this one graph, and small-set expansion in a form
  to use directly for lock words.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Code

open Det ZoomCalc
variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

abbrev Deck.V (d : Deck s) := Fin d.v

namespace Deck

variable (d : Deck s)

/-- The internal lock word at a vertex, coefficient view. -/
def pulse (x : d.V) (i : d.Patch) : ℤ :=
  let j := d.hue i.1
  if d.lamp x j = i then (d.sign x j).val else 0

/-- Pairing an internal bond. -/
def flip (i : d.Patch) : d.Patch := (i.1,!i.2)

/-- Internal coefficients of a lock combination. -/
def flow (z : d.V → ℤ) (i : d.Patch) : ℤ :=
  ∑ x, z x * d.pulse x i

/-- Internal length of a lock combination. -/
def cost (z : d.V → ℤ) : ℕ :=
  ∑ i, (d.flow z i).natAbs

end Deck

/-- Landing pads for boundary occurrences. -/
abbrev Dock (s : Stage) := Lane s × Fin 4 × Panel s

/-- Choices of knob on a circuit. -/
abbrev Dial (s : Stage) := Fin (knobs s + 1)

/-- Additional structure on one lock block.
Cuts are represented by signed integer vertex indicators. -/
structure Brace (d : Deck s) where
  park : Dock s ↪ d.V
  n : ℕ
  exists_cut : NeZero n
  cut : Fin n → d.V → ℤ
  tune : Fin n → Dial s → d.Patch

attribute [instance] Brace.exists_cut

namespace Brace

variable {d : Deck s} (r : Brace d)

/-- On one graph, the cut coefficient vectors produce a small swap
matrix for given amplitudes on the bonds. -/
def gram (m : d.Patch → K) (p q : Fin r.n) : K :=
  ∑ i, (d.flow (r.cut p) i : K) * (m i * (d.flow (r.cut q) (d.flip i) : K))

/-- The matrix has a controlled inverse on any family with the
appropriate symmetry, sign and size. Asked with parameters in
order to produce a lifted choice across checks. -/
def Inversion : Prop :=
  ∀ (I : Tablet) (m : I → d.Patch → K) (b : ℝ), Lifts m →
    (∀ a i, m a (d.flip i) = m a i) →
    (∀ a i j, 0 < m a i * m a j) →
    (∀ a i, Low b (m a i)) →
    ∃ R : I → Fin r.n → Fin r.n → K, Lifts R ∧
      (∀ a p q, R a p q = R a q p) ∧ (∀ a p q, Price (-b) (R a p q)) ∧
      ∀ a p q, ∑ j, r.gram (m a) p j * R a j q = if p = q then 1 else 0

/-- Maximum boundary cost from the lock coefficients: use every pad. -/
def surface (z : d.V → ℤ) : ℕ :=
  ∑ b, (z (r.park b)).natAbs

def bulk (z : d.V → ℤ) : ℕ :=
  ∑ x, (z x).natAbs

structure Valid : Prop where
  /-- Summing over all vertices clears the internal letters. -/
  cancel (i) : ∑ x, d.pulse x i = 0

  /-- Together with the full sum, cut tests suffice to test a
  vertex signal. -/
  detect {A : Type} [AddCommGroup A] (u : d.V → A) :
    (∑ x, u x = 0) → (∀ p, ∑ x, r.cut p x • u x = 0) →
    ∀ x, u x = 0

  small (p x) : (r.cut p x).natAbs ≤ 1
  entry (p i) : (d.flow (r.cut p) i).natAbs ≤ 1

  /-- Tuners private to their cuts. They can all be found at one
  vertex, and the pivot is a principal leg. -/
  own (p q k) : d.flow (r.cut p) (r.tune q k) = if p = q then 1 else 0
  tune_inj (p) : Function.Injective (r.tune p)
  tuned (p) : ∃ x i, r.tune p 0 = d.lamp x (.inl i) ∧
    ∀ k, r.tune p k ∈ Set.range (d.lamp x)
  first (p k) : (r.tune p k).2 = false
  vacant (p k x) : d.pulse x (d.flip (r.tune p k)) = 0

  /-- If the internal length is short, one can normalize by a
  constant to make the lock combination itself short, with small
  boundary cost. -/
  trim (z : d.V → ℤ) : d.cost z ≤ horizon s →
    ∃ a : ℤ, bulk (d := d) (fun x => z x - a) ≤ 10 * d.cost z ^ 3 ∧
      10 * r.surface (fun x => z x - a) ≤ d.cost z

  /-- If the lock combination is already short, there's no need to
  normalize. And two or more lock instances force internal length
  at least six fifths of the single-lock length. -/
  expansion (z : d.V → ℤ) : bulk z ≤ 2 * Book.limit s.storeCap →
    10 * r.surface z ≤ d.cost z ∧
    (1 ≤ bulk z → s.H ≤ d.cost z) ∧
    (2 ≤ bulk z → 6 * s.H ≤ 5 * d.cost z)

  invert : r.Inversion

end Brace
end Code
end

open ZoomCalc Code

variable [Request] [Design] [Forecast]

class BlockTheory : Prop where
  brace [Zoom] (s : Stage) : ∃ (d : Deck s) (r : Brace d), r.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
