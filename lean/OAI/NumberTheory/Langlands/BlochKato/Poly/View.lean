module

public import OAI.ArithmeticGeometry.Langlands.PClosure
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Coefficient-field descent: embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

open ArithmeticGeometry.Langlands

/-- Perfect alternating pairing equivariant with multiplier χ. -/
def HasAlt {k G : Type} [Field k] [Group G] (X : FRep k G) (χ : G →* k) : Prop :=
  ∃ B : X →ₗ[k] X →ₗ[k] k, (∀ x, B x x = 0) ∧
    (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    ∀ g x y, B (X.ρ g x) (X.ρ g y) = χ g * B x y

variable (E : Type) [Field E] [NumberField E]

/-- A leg along which we can observe complex multiplicity.
First a p-adic embedding (isometric), then an abstract isomorphism. -/
structure View where
  v : FinPlace E
  τ : PEmbedding v.p.val v.Comp
  ι : QpBar v.p.val ≃+* ℂ

variable {E}

def View.cast (x : View E) := x.ι.toRingHom.comp x.τ.val
def View.foot (x : View E) := x.cast.comp (algebraMap E x.v.Comp)

end OAI.NumberTheory.Langlands.BlochKato.Poly
