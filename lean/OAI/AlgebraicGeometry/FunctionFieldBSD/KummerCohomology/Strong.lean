module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Tate
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Strong Tate

We prove the surface theorem in the stronger form that the geometric Brauer
Tate module has no fixed vectors for high Frobenius. This form passes
through pullbacks injective on the module, used for both birational
invariance and hyperplane sections.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces Filter

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- Germ of semilinear p^n-action, pullback by which realizes arithmetic
Frobenius for high n (over an algebraic extension of a finite field). -/
abbrev motion (X : SchFT k) (n : ℕ) : X.X ⟶ X.X :=
  nudge X.π (iterateFrobenius k p n)

local instance (X : SchFT k) : IsFP X.π := {}

lemma motion_over [FFAlg k] (X : SchFT k) : ∀ᶠ n in highly,
    motion p X n ≫ X.π = X.π ≫ Sp.map (iterateFrobenius k p n) :=
  (tendsto_iterateFrobenius k p).eventually (MotivicAction.over X.π)

lemma motion_comm [FFAlg k] {X Y : SchFT k} (f : X ⟶ Y) :
    ∀ᶠ n in highly, motion p X n ≫ f.hom = f.hom ≫ motion p Y n :=
  (tendsto_iterateFrobenius k p).eventually (MotivicAction.comm _ _ _ f.over)

variable (ℓ : ℕ) [Fact ℓ.Prime]

def StrongTate (X : SchFT k) : Prop :=
  ∀ᶠ n in highly, ∀ x : brZ ℓ X.X, brPullZ ℓ (motion p X n) x = x → x = 0

variable {p ℓ} {X Y : SchFT k}

lemma StrongTate.zero (h : ∀ x : brZ ℓ X.X, x = 0) : StrongTate p ℓ X :=
  Eventually.of_forall fun _ x _ => h x

lemma StrongTate.restrict [FFAlg k] (f : X ⟶ Y) (h : StrongTate p ℓ X) :
    ∀ᶠ n in highly, ∀ x : brZ ℓ Y.X, brPullZ ℓ (motion p Y n) x = x →
      brPullZ ℓ f.hom x = 0 := by
  filter_upwards [motion_comm p f, h] with n e g x hx
  exact g _ (by rw [← brPullZ_comp_apply, e, brPullZ_comp_apply, hx])

lemma StrongTate.detect [FFAlg k] {ι : Type*} [Finite ι] {U : ι → SchFT k}
    (f : ∀ i, U i ⟶ Y)
    (inj : ∀ x : brZ ℓ Y.X, (∀ i, brPullZ ℓ (f i).hom x = 0) → x = 0)
    (h : ∀ i, StrongTate p ℓ (U i)) : StrongTate p ℓ Y := by
  filter_upwards [eventually_all.mpr (fun i => restrict (f i) (h i))]
    with n g x hx using inj x fun i => g i x hx

lemma StrongTate.of_injective [FFAlg k] (f : X ⟶ Y)
    (inj : Injective (brPullZ ℓ f.hom)) (h : StrongTate p ℓ X) :
    StrongTate p ℓ Y := by
  filter_upwards [restrict f h] with n g x hx
  exact inj (by rw [map_zero, g x hx])

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
