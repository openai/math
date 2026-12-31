module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette

/-!
# Signed coefficient system

Abstract from which rectangle, binding etc. produced it.
Only `X` on null twists matters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (K) in
structure Fixed where
  P : Packets K
  b : ℕ → ℝ
  pos : ∀ i, 0 < b i
  E : Point
  M : Coef → Ob E.R
  X : ∀ U, Paint K → Submodule E.R (M U)
  map : ∀ {U V : Coef}, (U →+ V) → (M U →ₗ[E.R] M V)
  map_id : ∀ U : Coef, map (AddMonoidHom.id U) = .id
  map_comp : ∀ {U V W : Coef} (g : V →+ W) (f : U →+ V), map (g.comp f) = (map g).comp (map f)
  map_add : ∀ {U V : Coef} (f g : U →+ V), map (f + g) = map f + map g
  goes : ∀ {U V : Coef} (f : U →+ V) (d), P.Null d → X U d ≤ (X V d).comap (map f)

namespace Fixed

variable (S : Fixed K)

abbrev bed := S.P.bed S.b
abbrev weight := coefWeight S.b S.pos

attribute [simp] map_id map_comp map_add

def xmap {U V : Coef} (f : U →+ V) (d) (h : S.P.Null d) : S.X U d →ₗ[S.E.R] S.X V d :=
  (S.map f).restrict (fun _ hx => S.goes f d h hx)

/-- Exactness in the coefficient. -/
def Vertical : Prop :=
  ∀ {U V W : Coef} (f : U →+ V) (g : V →+ W), Injective f → Exact f g → Surjective g →
    ∀ d h, SES (S.xmap f d h) (S.xmap g d h)

end Fixed
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
