module

public import OAI.NumberTheory.Langlands.GM.Coordinates
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs

/-! # A matrix reading in normalized local tensor coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

open GM Module LocalWD WeilDegree

set_option autoImplicit false

variable {k Γ W S : Type} [Field k] [Group Γ] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Gl n k)}

variable [CharZero k]

def Reads (C : Comparison k Γ W S) (l : Γ →* G) (φ : W)
    (t : ∀ X : FRep k G, X.Algebraic → End k X) : Prop :=
  ∃ c : Coordinates C l, ∀ (X : FRep k G) (hx : X.Algebraic)
    (D : WD k W) (F : C.Frame (X.comp l) D), D.Unramified ∧
    ∀ x, c.iso hx F (D.r.ρ φ x) = t X hx (c.iso hx F x)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
