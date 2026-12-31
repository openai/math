module

public import OAI.NumberTheory.Langlands.AR.Defs

/-!
# Arithmetic structure extending fixed data

A re-packaging of the fields of `AR`. Useful for stating existence with
the categories, rows and windows fixed in advance. We keep those fields
definitionally determined rather than rely on transport through equalities
of categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

/-- Arithmetic structure over fixed rows and windows. -/
structure Overlay {I : Type} (n : I → ℝ)
    {C G : Ac.{0}} {L : I → Ac.{0}}
    [Abel G] [Measured G] [∀ v, Abel (L v)] [∀ v, Measured (L v)]
    (gen : AF C G) (win : ∀ v, AF C (Win (L v))) where
  n_pos : ∀ v, 0 < n v
  win_law : ∀ v X, Win.Law (win v X) (len G (gen X))
  sp : ∀ v {X}, Sb (gen X) → ∀ a b, Sb (win v X a b)
  sp_strict : ∀ v {X} (U : Sb (gen X)), Win.Strict (win v X) (sp v U) ((len G).sb U)
  sp_natural : ∀ v {X Y} (f : Mor X Y) {U : Sb (gen X)} {V : Sb (gen Y)},
    (gen.map f).push U ≤ V → ∀ a b, (((win v).map f).seg a b).push (sp v U a b) ≤ sp v V a b
  d : ∀ X, Sb (gen X) → EReal
  d_bdd : ∀ X, ∃ r : ℝ, ∀ U, d X U ≤ r
  d_usc : ∀ X U (r : ℝ), d X U < r → ∃ ε > 0, ∀ V, (len G).sbDist U V < ε → d X V < r
  d_bot : ∀ X, d X ⊥ = 0
  d_top_ne_bot : ∀ X, d X ⊤ ≠ ⊥
  d_bip : ∀ X Y (U : Sb (gen X)) V,
    d (bip X Y) ((gen.bipIso X Y).inv.push (U.prod V)) = d X U + d Y V
  d_iso : ∀ {X Y} (e : IsoA X Y) U, d Y ((gen.map e.hom).push U) = d X U
  angle : ∀ X U V (s : Finset I) (a b : I → ℝ),
    d X U + d X V + ((∑ v ∈ s, n v *
      ((len (L v)).sb (sp v U (a v) (b v) ⊓ sp v V (a v) (b v)) -
        (len (L v)).sb (sp v (U ⊓ V) (a v) (b v)))) : ℝ)
    ≤ d X (U ⊔ V) + d X (U ⊓ V)

variable {I : Type} {n : I → ℝ}
  {C G : Ac.{0}} {L : I → Ac.{0}}
  [Abel G] [Measured G] [LengthComplete G]
  [∀ v, Abel (L v)] [∀ v, Measured (L v)] [∀ v, LengthComplete (L v)]
  {gen : AF C G} {win : ∀ v, AF C (Win (L v))}

@[instance_reducible]
def Overlay.ar (O : Overlay n gen win) : AR n :=
  { O with C := C, G := G, L := L, gen := gen, win := win }

def overlay (R : AR n) : Overlay n R.gen R.win := { R with }

end OAI.NumberTheory.Langlands.AR
