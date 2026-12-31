module

public import OAI.NumberTheory.Langlands.AG.Eval

/-!
# Valuative bound by equations through a locus
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace VDivR

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}

/-- Through any affine test, the reading is bounded above by a multiple
of the valuation of any equation through the specified locus. -/
def BoundedBy (v : VDivR t) (s : Set X.Pt) : Prop :=
  ∀ {R} (x : X R) (f : R), (∀ p, point x p ∈ s → f ∈ p.asIdeal) →
    ∃ N : ℝ, 0 < N ∧ ∀ (A : ValEnv k) (g : R ⟶ A.R) (y : X A.R),
      g f ≠ 0 → X.map g x = y → ∀ h : t.val y ≠ 0,
      eval A y h v ≤ N * A.val (A.ι (g f))

end VDivR
end OAI.NumberTheory.Langlands.AG
