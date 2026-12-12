module

public import OAI.AlgebraicGeometry.ZilberPink.PinkDatum

/-!
# Rational matrix groups: notation and basic compositions.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable (G : QGrp) {H L : QGrp}

abbrev V := G.n → ℂ
abbrev lie := lieOf G.sub
abbrev Centerless : Prop := Subgroup.center G = ⊥
abbrev Red : Prop := Reductive G.sub

/-- Has no proper nontrivial rational connected normal subgroup. -/
def Minimal : Prop :=
  ∀ S ≤ G.sub, ZClosed (S : Set (GL G.n ℂ)) →
    DefinedOver ℚ (S : Set (GL G.n ℂ)) →
    ZConnected (S : Set (GL G.n ℂ)) →
    G.sub ≤ Subgroup.normalizer (S : Set (GL G.n ℂ)) →
    S = ⊥ ∨ S = G.sub

/-- Defining representation. -/
abbrev std := G.sub.subtype

/-- Defining matrix. -/
abbrev mat (g : G) := (G.std g).val

def id : G.Hom G where
  hom := .id _
  regular := regular_id
  gal _ _ := rfl

variable {G}

abbrev Hom.d (f : G.Hom H) := lieMap f.hom f.regular

def Hom.comp (f : H.Hom L) (g : G.Hom H) : G.Hom L where
  hom := f.hom.comp g.hom
  regular := f.regular.comp g.regular
  gal _ _ := by simp only [MonoidHom.comp_apply, g.gal, f.gal]

/-- GL on an index type. -/
abbrev gl (n : Type) [Fintype n] [DecidableEq n] : QGrp where
  n := n
  sub := ⊤
  closed := zClosed_univ
  rational := definedOver_univ

abbrev Rep (G : QGrp) (n : Type) [Fintype n] [DecidableEq n] := G.Hom (gl n)
abbrev Hom.rep (f : G.Hom H) := H.std.comp f.hom

end QGrp

namespace Hodge
variable {G H : QGrp}

/-- Compose (post-) by rational group hom. -/
def map (f : G.Hom H) (h : Hodge G) : Hodge H where
  hom := f.hom.comp h.hom
  regular := f.regular.comp h.regular

abbrev rep (h : Hodge G) := G.std.comp h.hom

/-- g sends flag to flag. -/
def Align (g : G) (h h' : Hodge G) : Prop :=
  ∀ j v, v ∈ h.F j ↔ G.mat g *ᵥ v ∈ h'.F j

abbrev mt (h : Hodge G) := zSubgroupClosureOver ℚ (range h.rep)

abbrev Toric (h : Hodge G) : Prop := IsTorus h.mt

end Hodge
