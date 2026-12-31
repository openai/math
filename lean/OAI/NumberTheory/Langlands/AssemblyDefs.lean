module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.Mask.Basic

/-!
# Assembly on regular masks in one window

Paper 04. We work in section orientation. For each mask `a` consider a
subobject `K a` of an ambient object `V`, the kernel of restriction to `a` (possibly
smaller than the kernel after subdivision). Suppose the quotients have mass (length)
bounded above by a finitely additive measure. Refinements of masks give a system of
direct sums of these quotients.

Instead of *defining* the assembly via a colimit, we use a simpler characterization:
it's a system of arrows `b a` from V supported in the mask variable on Ω, additive in
it, killing `K a`, jointly epic, and attaining the target mass on Ω. The `β` on Ω
is `b Ω`.

This characterization directly implies the universal property (in a length-complete
category). Indeed for any second such family (not necessarily generating or attaining
mass), take the join of the joint images in the product. Its mass is still at most
target mass; so it's a graph. The criterion persists after exact functors that scale
lengths, and even lets us recognize maps of assemblies using inequalities on the K's
alone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac} [Abel C] {M : Type*} [GeneralizedBooleanAlgebra M] {V X Y : C}

/-- A contribution from the mask Ω. -/
structure Contrib (Ω : M) (K : M → Sb V) (b : M → Mor V X) : Prop where
  add : Mask.Add b
  supp : ∀ a, b (Ω ⊓ a) = b a
  kill : ∀ a, K a ≤ (b a).ker

variable [Measured C]

/-- Before pressure information, just the colength bound. -/
structure MaskBound (K : M → Sb V) (μ : M → ℝ) : Prop where
  anti : Antitone K
  mass : Mask.Add μ
  bound : ∀ a, len C (K a).quot ≤ μ a

/-- An assembly of the contributions on Ω. -/
structure Assembly (Ω : M) (K : M → Sb V) (μ : M → ℝ) (b : M → Mor V X) : Prop
    extends Contrib Ω K b, MaskBound K μ where
  attains : len C X = μ Ω
  generates (S : Sb X) : (∀ a, (b a).range ≤ S) → S = ⊤

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {V X Y : C} {ι : Type*}

/-- Extend a family of arrows through another if possible. Used with a second argument
compatible with the contributions of an assembly, so existence and uniqueness. -/
def Mor.extendFamily (b : ι → Mor V X) (g : ι → Mor V Y) : Mor X Y :=
  Classical.epsilon fun f ↦ ∀ a, b a ≫ₐ f = g a

end OAI.NumberTheory.Langlands
