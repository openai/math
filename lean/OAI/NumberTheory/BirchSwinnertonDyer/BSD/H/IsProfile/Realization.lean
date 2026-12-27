module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Detector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Blot.Construction

/-!
# Realization of digit-depth tests by observation factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory

namespace BSD.H

theorem IsProfile.exists_blot {p : Nat.Primes} {D : Type} {f : Plane → ℝ}
    (hf : IsProfile f) (x : D → Ink p) (k : ℕ) :
    ∃ B : Reel Temp (CPlus p) D,
      (∃ s : Set Base, s.Finite ∧ ∀ t, (B t).On (Base.place '' s)) ∧
      ∀ (R : Base ≃ₗᵢ[ℝ] Base) (P : Page),
        Detector (fun A m => ∀ᵐ q ∂Lam,
          A.GDepth P q k (f (Span.map R.symm.toLinearIsometry q)) (m.font x))
          (Reel.map (fun _ => Space.map R) B) := by
  exact Blot.realize hf x k

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
