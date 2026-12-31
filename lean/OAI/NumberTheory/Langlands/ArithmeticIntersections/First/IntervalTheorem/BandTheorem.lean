module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PP
public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.EN.Replication

/-!
# Arithmetic of a short interval

Paper 1 `intro:interval`, `price:band` (including the multiplicity $ρ$).

Here is the short standalone statement. There is also a form of this with
the given ambient system and a common Gaussian lift; we specify the ordinary
factorial entropy geometries aspect here. Determination of the two field
constants from any two distinct lengths is given separately.

A single field $F$ (arbitrary finite Galois extension in the fixed algebraic
closure) suffices, with ordinary factorial frame $o$ and prescribed choices
of embeddings at the finite places. As in the paper use the ultrafilter
version; hence e.g. this applies given an ordinary limit of
$\log L_n/n$ (follow along factorials). Axioms such as simultaneous
replication use the formats of `GoodWorld` and `Replicates`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open EN

def IntervalTheorem : Prop :=
  ∀ (o : OrdFrame) (F : GField) (ι : Views F), ι.OK →
    ∃ (W : World o.kit (FinPlace F)) (M : Cameras W),
      GoodWorld W ∧ Replicates W ∧ (∀ p v, ShowsPP (M p v)) ∧ Band.Intervals ι M

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
