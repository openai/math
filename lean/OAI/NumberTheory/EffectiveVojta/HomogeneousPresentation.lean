module

public import OAI.NumberTheory.EffectiveVojta.ProjectiveEmbedding
public import OAI.NumberTheory.EffectiveVojta.ReductionModel

/-!
# Coding the homogeneous contact input

The contact embedding need *not* have been used to present the
variety itself or either height. The codes use ordinary projective
coordinate laws for the contact embedding (in the same affine
patches on which the algorithm takes other data). For instance, when
using the standard coordinate patches for a presentation in the very
same embedding by homogeneous equations, take the **identity**
coordinate laws. Also give the homogeneous contact equations themselves
and guards as for the model format.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

/-- The contact embedding is given on a patch by coordinate laws,
i.e., a recipe returning representatives. This permits any ordinary
local laws: e.g. tuples of polynomials each for use on a principal
open, covering the patch. Tested on field-valued points. -/
def ProjectiveEmbedding.Presented (e : ProjectiveEmbedding π)
    (α : K) (P : Patch π) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ P.U →
    let outputs := r.eval ((π.pt x).toRingHom α) (P.coord x)
    outputs.Nonempty ∧ ∀ ys ∈ outputs, ∃ u, e.Rep x u ∧ List.ofFn u = ys

variable [NumberField K] {D : Set X}

/-- The code records guards for the excluded places, the coordinate
laws and the equations. -/
def HomogContact.Presented (c : HomogContact π D)
    (α : K) (P : Patch π) (C : ContactCode) : Prop :=
  C.Omits α c.S ∧ C.projective = true ∧
  ∃ (r : Recipe) (B : List Poly),
    C.charts = [(r, B)] ∧
    c.embedding.Presented α P r ∧
    B.map (fun p => p.val α c.embedding.n) = c.equations

end OAI.NumberTheory.EffectiveVojta
