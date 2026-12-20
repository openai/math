module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Splits
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Units
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Pic

/-!
# Compact-support duality over the Laurent line

Interface for the duality ingredient in the arithmetic argument.

* `Trace`: hom on degree-three compact cohomology of Gm.
  `Calibrated` fixes its values on the constant-field cup
  operations on the classes coming from local points.
* `Compatible`: the given pairing for an abelian scheme and
  its dual is the one via extension classes and trace.
* `Duality`: that pairing on degree-two compact cohomology is
  perfect against global points in the sense specified by
  `Splits` (surjective onto all additive characters, up to a
  divisible kernel); also higher compact cohomology vanishes.

`Theory` assumes only the property `Frame.Good` for Gm in order
to choose a calibrated trace satisfying duality. The abelian
variety assertions additionally assume finite generation for
the dual.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime]

abbrev Trace (p : ℕ) [Fact p.Prime] :=
  (GM p).pocket.C.H 3 →+ Circ

def Calibrated (h : (GM p).compactFrame.Good) (tr : Trace p) : Prop :=
  ∀ (n : ℕ) [NeZero n] (u : ∀ v, (GM p).pt (tip p v)),
    tr (Frame.cup h n rfl ((GM p).endPair u)) =
      Circ.frac n (↑(∑ v, ord p v (u v)))

abbrev Pair (A D : AGp (Sp (G p))) :=
  A.pocket.C.H 2 →+ D.ratPt →+ Circ

def Compatible (tr : Trace p) {A D : AGp (Sp (G p))}
    (B : Biext A D) (d : Pair A D) : Prop :=
  ∀ y (E : Depot.Skein B.flip y) x,
    d x y = tr (E.seq.pocket.C.δ rfl x)

def Duality (tr : Trace p) : Prop :=
  ∀ {A D : AGp (Sp (G p))} (B : Biext A D),
    DualPair A D B.pic → Module.Finite ℤ D.ratPt →
      (∀ i : ℤ, 3 ≤ i → Subsingleton (A.pocket.C.H i)) ∧
        ∃ d, Splits d ∧ Compatible tr B d

class Theory : Prop where
  dual (p : ℕ) [Fact p.Prime] (h : (GM p).compactFrame.Good) :
    ∃ tr : Trace p, Calibrated h tr ∧ Duality tr

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
