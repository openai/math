module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Data

/-!
# Seal argument: outputs

`Z.Output f F G` packages consequences of the diagonal argument for
a comparison map f (in our application, de Rham to Betti). It includes
a second application to compare any other theory mapping to the target
(nonzero in top on the projective line), under the axioms in `Ticket`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {T B : HTheory ℂ ℂ}

/-- Ticket to apply comparison, e.g. base-changed étale. -/
structure Ticket (T : HTheory ℂ ℂ) : Prop where
  basic : T.Basic
  bundles : T.Bundles
  excises {X : Over (spec ℂ)} {d} (S : Square X d) (hd : 0 < d) (ρ : Resolution d S.diag) :
    T.Excises ρ

def NaturalClass (c : Classes B) : Prop :=
  ∀ ⦃X Y : Over (spec ℂ)⦄ (hx : SP X) (hy : SP Y) (g : X ⟶ Y) (l : Pic Y.left),
    B.pull g 2 (c hy l) = c hx (Pic.pull g.left l)

/-- Normalization factor b; `−I` in our application. -/
def scaled (b : ℂ) (c : Classes B) : Classes B :=
  fun {_} hx => b • c hx

lemma scaled_apply (b : ℂ) (c : Classes B) {X} (hx : SP X) (l : Pic X.left) :
    scaled b c hx l = b • c hx l := rfl

def Matches (c c' : Classes B) (t : ℂ) : Prop :=
  ∀ ⦃X : Over (spec ℂ)⦄ (hx : SP X) (l : Pic X.left), c hx l = t • c' hx l

/-- Classification of line classes. -/
structure Measure (c : Classes B) : Prop where
  sp : SP (proj ℂ 2)
  basis : Function.Bijective fun a : ℂ => a • c sp (projO ℂ 2)
  natural : NaturalClass c
  unique (c' : Classes B) (hc' : NaturalClass c')
    (e : c' sp (projO ℂ 2) = c sp (projO ℂ 2)) :
    ∀ ⦃X : Over (spec ℂ)⦄ (hx : SP X) (l : Pic X.left), c' hx l = c hx l

structure ScaleComparison (c : Classes B) (η : Map T B) : Prop where
  bijective : Bijective η
  scale : ∃ t : ℂ, t ≠ 0 ∧ Matches c (via η) t

abbrev normalized (f : Map T B) : Classes B := scaled (-Complex.I) (via f)

structure Output (f : Map T B) (F : T.Filtration) (G : B.Filtration) : Prop where
  bijective : Bijective f
  strict : Strict f F G
  duality : Duality G
  sharp : Sharp (normalized f)
  measure : Measure (normalized f)
  etale {E : HTheory ℂ ℂ} (hE : Ticket E) (η : Map E B) (hn : Natural η)
    (hne : η measure.sp 2 ≠ 0) :
    ScaleComparison (normalized f) η

end OAI.AlgebraicGeometry.Langlands.Betti.Z
