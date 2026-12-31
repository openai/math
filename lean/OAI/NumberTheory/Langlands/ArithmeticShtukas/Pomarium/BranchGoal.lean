module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Polar

/-!
# Stationary interchange, hypotheses and conclusion

For the visibility argument we want to cross an edge past a contact:

    T'SX ≃ ST'X
     ↓ ↓
    T'TX ≃ TT'X

Here S is the ordinary **source functor** (not the MS's other partial operation S),
T the contact, and the vertical arrows use the same member of the family β indexed
by masks. S', T' likewise, with family γ.
This file isolates this step on admissible roots (the X i). We want to
deduce interchange from the tree theorem and single-edge data. This is the
arrows argument in Corollary vert:star, adapted to **two
operations on the same root**. Not the general tree statement or the volume formula.
Also outside this step are the actual single-edge data, design of the width ranges,
and continuation from admissible roots to more inputs.

The hypotheses on X include that its β row SX ⟶ TX be regular: both ends pure,
the family jointly generating, at all tests above -1. We are given a symmetry b of the two
source positions (S'SX ≃ SS'X), and at a range of high tests:

* The one-edge hypotheses of the tree theorem (price bounds and single-edge
  generation; here the latter input is simply goodness of the β row on positive seeds).
* A splitting of evaluated S from a finite power of ordinary evaluation.
* **Single-edge compatibility**: on sources, one can swap and then split off
  the redundant ordinary position, transporting the γ edge quotient row in the
  process (`Travels`). This too is only required after evaluation.

We assume the same for the other order with inverse symmetry.

Proof: `Branch/Flip`, using an extra test construction of `Branch/Extra`. Use
the P4 tree theorem for a two-edge star. At a test, it gives purity and generation
for the whole row S'SX ⟶ T'TX of product masks, and the universal property for
the constraints of factoring on each axis. These facts lift to the active category
(against bright targets) by one-grid (`Polar`). Now compare the two orders.
By single-edge compatibility the axes correspond crosswise under the symmetry of the
source; again this comparison lifts by one-grid. Thus either order represents the
same families (just swap mask coordinates), so we get interchange. The construction
compares entire rows at once. We get the square and naturality on braid-preserving
maps by checking on generators.

This reorganizes the corollary's last paragraph: we lift the universal property
for the whole mask family, then use it for the comparison; there's no separate
step refining to compare kernels. For consumption it
suffices to state the conclusion about one mask at a time.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open CategoryTheory LatticeModifications.Tree

/-- Compatibility of the rows γ at X and at SX with the splitting. The source
maps are (braid then up), respectively (down then inverse braid); require they
extend to maps of targets working for all masks simultaneously. -/
structure Travels {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive D]
    {S S' T' : C ⥤ C} {M : Type} (γ : M → (S' ⟶ T')) {E : C ⥤ D} {n : ℕ}
    (sp : Split n (S ⋙ E) E) (X : C) (b : S'.obj (S.obj X) ≅ S.obj (S'.obj X)) : Prop where
  up (k : Fin n) : ∃ g, ∀ m, E.map ((γ m).app (S.obj X)) ≫ g =
    E.map b.hom ≫ (sp.up k).app (S'.obj X) ≫ E.map ((γ m).app X)
  down (k : Fin n) : ∃ g, ∀ m, E.map ((γ m).app X) ≫ g =
    (sp.down k).app (S'.obj X) ≫ E.map b.inv ≫ E.map ((γ m).app (S.obj X))

structure BranchHyp {V : Ac.{0}} (N : Node ((↑) : ℚ → ℝ) V)
    (Seed : ℝ → N.Act → Prop) {S T S' T' : N.Act ⥤ N.Act} {M I : Type}
    (β : M → (S ⟶ T)) (γ : M → (S' ⟶ T')) (X : I → N.Act)
    (b : (i : I) → S'.obj (S.obj (X i)) ≅ S.obj (S'.obj (X i))) (L : ℚ) : Prop where
  source : TriCat.Exact S
  target : TriCat.Exact T
  regular (i : I) : N.Regular (fun m => (β m).app (X i)) (-1)
  high (r : ℚ) (hr : L - 1 ≤ r) :
    (∀ a A, Seed a A → 0 < a → N.Good (fun m => (β m).app A) r) ∧
    Edge.Prices N N T r 0 ∧
    ∃ (n : ℕ) (sp : Split n (S ⋙ N.Γ r) (N.Γ r)), ∀ i, Travels γ sp (X i) (b i)

class BranchLaw : Prop where
  flip {V : Ac.{0}} [Abel V] [Measured V] [LengthComplete V]
    (N : Node ((↑) : ℚ → ℝ) V) {S T S' T' : N.Act ⥤ N.Act}
    {M I : Type} (β : M → (S ⟶ T)) (γ : M → (S' ⟶ T')) (X : I → N.Act)
    (b : (i : I) → S'.obj (S.obj (X i)) ≅ S.obj (S'.obj (X i)))
    {Seed : ℝ → N.Act → Prop} {d : ℕ} {L : ℚ} :
    1 ≤ L → Polar L N → N.Basis Seed d →
    BranchHyp N Seed β γ X b L → BranchHyp N Seed γ β X (fun i => (b i).symm) L →
    (∀ m, ∃ c : (i : I) → Adder S T (β m) T' (X i),
      ∀ i j (f : X i ⟶ X j),
        S'.map (S.map f) ≫ (b j).hom = (b i).hom ≫ S.map (S'.map f) →
        Adder.Motion f (c i) (c j)) ∧
    (∀ i, Bright L N (T'.obj (S.obj (X i))) ∧ Bright L N (S.obj (T'.obj (X i))) ∧
      Bright L N (T'.obj (T.obj (X i))) ∧ Bright L N (T.obj (T'.obj (X i))))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
