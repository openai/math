module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IRes
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs

/-!
# Layout completion of a view

The tensor determined by a view V on X and coefficients T : X → K
is the sum over X of the coefficients times the basis vectors indexed at
each site by the local information there. Here we give the precise
construction. This yields a tensor on the free combination of the data
at each site. It is typically sparse when V carries redundant shares;
if V doesn't separate then some X terms can contribute to the same entry.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S X Y K : Type}

/-- Push an array of coefficients along a map by summing along fibers.
Intended for finite types. -/
def push [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x

variable (V : View S X)

/-- Each local coordinate is indexed by what can be observed at its site. -/
def setoid (s : S) : Setoid X := ⟨V.rel s, V.equivalence s⟩

/-- The product space of independently possible observations. -/
def Space : Type := ∀ s, Quotient (V.setoid s)

instance [Finite X] : Finite V.Space := by
  let g : V.Space → (∀ s : V.supp, Quotient (V.setoid s)) :=
    fun x s => x s
  have := V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  · exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (V.rel_of_notMem hs _ _)

/-- Sitewise observation of a label. -/
def encode (x : X) : V.Space := fun s => Quotient.mk (V.setoid s) x

/-- Completion to a layout, the product layout on the tuple of observations. -/
def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩

@[simp]
theorem rel_layout_encode (s : S) (x y : X) :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩

/-- The tensor: sum of weighted basis vectors indexed by observations. -/
def expand [AddCommMonoid K] (T : X → K) : V.Space → K :=
  push V.encode T

variable {V}

/-- Restriction over a subring on tensors given by views. -/
def IRes [CommRing K] (R : Subring K) (V : View S X) (T : X → K)
    (W : View S Y) (U : Y → K) : Prop :=
  V.layout.IRes R (V.expand T) W.layout (W.expand U)

/-- Restriction on tensors given by views. -/
abbrev Res [CommRing K] (V : View S X) (T : X → K) (W : View S Y) (U : Y → K) : Prop :=
  V.IRes ⊤ T W U

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
