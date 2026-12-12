module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost

/-!
# Birth errors

We formalize t:birth for use in constructing the clock and pulse.
Contexts with all-classical legs, a finite nonempty label set, and
a full label at the center are packaged as `State`s.

When we extend a context by a fresh-label gadget with small birth error,
we want old comparison arguments to still work after paying this error.
In particular an old read whose price was almost full (saturated)
should still be expensive. This requires the birth-error estimate
to hold *also in the presence of the read*.

Accordingly we define birth error in a way that composes and can be
applied even in the presence of other legs. Extending states along
a morphism with birth error ε means paying, in every pushout, a fixed
nominal price plus an amount in [0, ε]. The pushout notion here is
very concrete: all compatible pairs of labels, inheriting both sets of
legs.

`Can S ε P` describes what we can build on top of state `S` by
a sequence of births with total error at most ε. It is like a
specification in a program logic. For example to split an integer signal
`x`, we may aim for

    Can S ε fun T f y => y + (...) = x ∘ f ∧ ...

asking that, in the end, we get a signal `y` with a certain property
in our final state. Intermediate specifications compose by
`Can.bind`, since they are guaranteed in every later extension.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

/-- A centered label tensor, as a finite nonempty label space with a
`View`. We always read prices and preservation after centering. -/
structure State where
  /-- Labels. -/
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  /-- View (to be centered). -/
  view : View Plane E

attribute [instance] State.finite State.nonempty

/-- Centered view: the leg(s) at the origin include the full label. -/
noncomputable abbrev State.center (S : State) := S.view.center

/-- An extension of states: pulls back constants of the local classical
indices to constants of the new local classical indices. -/
structure Hom (S T : State) where
  /-- Projection of labels. -/
  proj : T.E → S.E
  /-- Old local information is available. -/
  map : S.center.comap proj ≤ T.center

variable {S T U V : State}

instance : CoeFun (Hom S T) (fun _ => T.E → S.E) := ⟨Hom.proj⟩

/-- Identity map. -/
def Hom.id (S : State) : Hom S S :=
  ⟨fun x => x, fun _ _ _ h => h⟩

/-- Composition of extensions, in diagram order. -/
def Hom.trans (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f ∘ g, fun _ _ _ h => f.map (g.map h)⟩

/-- Free amalgamation/pushout. Requiring the pointwise description
avoids going through categorical universal properties.

```
    S --f--> T
    |        |
    g        h
    ↓        ↓
    U --i--> V
```
-/
structure Square (f : Hom S T) (g : Hom S U) (h : Hom T V) (i : Hom U V) : Prop where
  /-- The projections commute. -/
  comm (x : V.E) : f (h x) = g (i x)
  /-- All compatible pairs occur. -/
  pair (x : T.E) (y : U.E) (hxy : f x = g y) : ∃ z : V.E, h z = x ∧ i z = y
  /-- No extra information is available in `V`. -/
  rel {s : Plane} {x y : V.E} :
    T.center.rel s (h x) (h y) → U.center.rel s (i x) (i y) → V.center.rel s x y

/-- Nominal price increment `b`, with birth error at most `ε`:
the bounds on the price increment hold also after any other extension.
For the square in the order above the increment is `price V - price U`. -/
def Nominal (f : Hom S T) (b ε : ℝ) : Prop :=
  ∀ ⦃U V : State⦄ ⦃g : Hom S U⦄ ⦃h : Hom T V⦄ ⦃i : Hom U V⦄, Square f g h i →
    ∀ ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center V.view - p.center U.view ∈ Set.Icc b (b + ε)

/-- Extension with birth error at most `ε`. We also require surjectivity,
so that the relevant amalgamations exist (nonempty label sets). -/
structure Born (f : Hom S T) (ε : ℝ) : Prop where
  /-- The projection is surjective. -/
  surj : Function.Surjective f
  /-- There is a nominal price increment. -/
  nominal : ∃ b : ℝ, Nominal f b ε

/-- `Can S ε P`: we can extend, paying birth error at most ε, to get
a signal with property `P` forever (property can use the data of `S`
pulled back to the later world). -/
def Can (S : State) (ε : ℝ) {A : Type} (P : (T : State) → Hom S T → (T.E → A) → Prop) :
    Prop :=
  ∃ (T : State) (f : Hom S T), Born f ε ∧ ∃ x : T.E → A,
    ∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
