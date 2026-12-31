module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Source

/-!
# Spectral extension engine: interface
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    {b : T → Plain ι} {eqs : Set (Word T)}

/-- A way to read pole budgets in preliminary (plain) output.
These only have to work in the positive bands.
In particular actors need not satisfy their pole budgets themselves;
they need only shift them correctly. -/
structure Upgrade (F : Frame ι C) (charge : T → C) (O : Output (Frame.plain ι) b eqs False)
    where
  wide : C → AddSubgroup O.X
  mono : Monotone wide
  inf_mem : ∀ {p q x}, x ∈ wide p → x ∈ wide q → x ∈ wide (p ⊓ q)
  mul_mem : ∀ {p q x y}, x ∈ wide p → y ∈ wide q → x*y ∈ wide (p+q)
  cut_mem : ∀ {p x} r, x ∈ wide p → O.M.B.cut r x ∈ wide p
  kill : ∀ i p, F.width i p < 0 → ∀ x ∈ wide p, x=0
  plain : ∀ I : Band, I.Pos → ∀ x ∈ O.M.B.part I, ∀ p,
    x ∈ wide (F.j p) ↔ x ∈ O.M.B.box p
  shift : ∀ {p x} t, x ∈ wide p → O.M.actor t * x ∈ wide (charge t + p)

/-- Spectral extension and packet algebra for a given price hypothesis.
Input:
* letters with plain charges, equations; a realizability property
* pole frame; pole charges; upgrade capability

Output:
* unital spectral packet algebra, with bit properties

Axes are finite nonempty. -/
@[expose] def Engine (Good : (A : Type) → [Ring A] → Prop) : Prop :=
  ∀ {ι C T : Type} [AddCommGroup C] [Lattice C] [IsOrderedAddMonoid C] [Module ℝ C]
    [Fintype ι] [Nonempty ι]
    {b : T → Plain ι} {eqs : Set (Word T)}
    (F : Frame ι C) (charge : T → C),
    Realizable Good b eqs →
      (∀ O : Output (Frame.plain ι) b eqs False, Nonempty (Upgrade F charge O)) →
      Nonempty (Output F charge eqs True)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
