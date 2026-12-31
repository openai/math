module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Yard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Grain
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Criteria

/-! Aim at one geometry, tying the Stamp to FIN Criteria. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]


/-- Mill criterion descends along surjective vertex maps to
the given edge relations, compatibly with release at each vertex. -/
def CutsThrough {R V E : Type} [Ring R] {x y : E → V}
    (M : Mill R x y) (n : ℕ) (X : V → Ob R)
    (release : ∀ i, X i →ₗ[R] (M.T i).X n)
    (edge : ∀ e, Submodule R (X (x e) × X (y e))) : Prop :=
  ∃ f : ∀ i, (M.A i).X n →ₗ[R] X i, (∀ i, Function.Surjective (f i)) ∧
    (∀ g i a, (M.cut g i).f n a = release i (f i a)) ∧
    (∀ e a b, (f _ a, f _ b) ∈ edge e ↔
      (M.evy e).f n b - (M.evx e).f n a ∈ LinearMap.range ((M.sum e).f n))

namespace Yard

variable (Y : Yard A p I)

abbrev Judgments (n D) :=
  ∀ e : Edge Y.J, Submodule A.E.R ((Y.seat n D).root e.x × (Y.seat n D).root e.y)

def stamp (D) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n) (edge : Y.Judgments n D) :
    Stamp (Y.seat n D) where
  edge := edge
  result := (Y.q D).band w t t' le n


def Descends (D) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n) (edge : Y.Judgments n D) : Prop :=
  CutsThrough ((Y.q D).mill w t t' le) n (Y.seat n D).root (Y.seat n D).restore edge

variable (T : Tablet K A.E.R)

def Work (w : VPlace) (V : ∀ n, Veneer K I (T.M n)) : Prop :=
  ∃ f : ∀ n, Tags (V n) Y.toTrunk w (Y.shelf n),
    (∀ n, (f n).Valid) ∧
    (∀ D, ∀ᶠ t in atTop, ∀ n, (f n).Full D t) ∧
    ∀ᶠ D in atTop, ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
      ∀ n, ∃ edge : Y.Judgments n D,
        (f n).Verified (T.j n) D t t' (Y.stamp D w t t' le n edge) ∧
        Y.Descends D w t t' le n edge ∧
        ∀ e x y a b α β, (Y.q D).rawTest.Match n e x y a b α β → (x,y) ∈ edge e

end Yard


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
