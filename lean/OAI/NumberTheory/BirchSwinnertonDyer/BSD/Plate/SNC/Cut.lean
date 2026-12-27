module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Silent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CutImpl

/-!
# Cut criterion
-/

@[expose] public section


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC

open Common CategoryTheory Set
open scoped Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) {d : ℕ} (s : R →+* ℂ)

local notation "A" => K.X.scene s
local notation "B" => K.U.scene s
local notation "j" => K.j.pt s
local notation "β" => Sing.Betti (K.U.pt s) ℂ

/-- Represent a functional annihilating a Hodge filtration step by integration
against a high form. Vanishing on smooth plots into the boundary. To integrate,
pull back along any homotopy as indicated that achieves support off the boundary;
this lemma doesn't assert existence of such a homotopy. -/
theorem cut (h : K.X.Dim d) (n p : ℤ) (L : β →ₗ[ℂ] ℂ)
    (deg : ∀ x, L ((β).part n x) = L x)
    (van : ∀ x ∈ (K.U.MH s).F p, L x = 0) :
    ∃ a : (A).Form, (A).Holds a ∧ (A).Deg (2*d - n : ℤ) a ∧ (A).High (d+1-p : ℤ) a ∧
      (A).Silent (range j)ᶜ a ∧
      ∀ {f : ℝ × K.X.pt s → K.X.pt s},
        (A).tube.Smooth A f → (∀ x, f (0,x) = x) →
        (∀ t, MapsTo (fun x => f (t,x)) (range j)ᶜ (range j)ᶜ) →
        let b := (A).pull A (fun x => f (1,x)) a
        (A).supp b ⊆ range j → ∀ c, (B).Holds c →
        L ((B).period c) = (B).integral ((B).pull A j b * c) :=
  K.cutImpl s h n p L deg van

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
