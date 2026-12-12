module

public import OAI.NumberTheory.EffectiveVojta.AffinePatch
public import OAI.NumberTheory.EffectiveVojta.HeightPresentation

/-!
# Height convention: code and meaning

See the paper, lines 113–158.

Say a line bundle has been presented as a difference of generated ones.
The relevant fragments of the finite presentation are two recipes, one
for each generating list: a multi-valued specification of homogeneous
coordinates for the image. E.g., on a patch, finitely many principal opens
and the local tuples defining the morphism to projective space there.
One must supply actual presentation data as in the paper, not an oracle
for height values.

For proper input, `f : Y ⟶ X` is the supplied projective lift (more precisely
the morphism from the modification); `P` presents a pullback on `Y`.
Recipe clauses may for instance consist of

* the graph equations for the lift between patches (auxiliary variables
  = coordinates on a patch of `Y`), and
* on that patch, a local law as above.

Existential recipes also accommodate chaining such maps.
For projective input take `f` the identity. Then one may use the local tuples
directly; graphs of transitions accommodate differing patches.

`Realizes` below is purely the geometric meaning of this finite input,
flexible about syntax. For every field point of the portal, lifted (uniquely)
to `Y`, the recipe emits something, and everything it emits is a tuple of
homogeneous coordinates of the image.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

/-- Height code on one patch of the input. -/
abbrev HeightCode := Recipe × Recipe

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}

/-- Geometric meaning of a recipe on a patch of X. -/
def Generator.Realizes (G : Generator Y)
    (f : Y ⟶ X) (a : Patch π) (α : K) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] [Algebra K F] (y : Y.pt F),
    π.pt (f.pt y) = Sp.pt (algebraMap K F) → (f.pt y).support ∈ a.U →
      let vs := r.eval (algebraMap K F α) (a.coord (f.pt y))
      vs.Nonempty ∧ vs ⊆ G.valueLists y

/-- Geometric meaning of the height presentation data. -/
def Presentation.Realizes {L : Y.Modules} (P : Presentation L)
    (f : Y ⟶ X) (a : Patch π) (α : K) (c : HeightCode) : Prop :=
  P.pos.Realizes f a α c.1 ∧ P.neg.Realizes f a α c.2

end OAI.NumberTheory.EffectiveVojta
