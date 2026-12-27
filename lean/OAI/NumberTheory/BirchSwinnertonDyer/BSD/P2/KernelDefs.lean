module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory
open scoped Classical

namespace BSD.P2
open H SharedCat
variable {A : Arith} {X Y : A.C}

namespace H

abbrev face (s : Cut X) : A.C := (sat s).quot
abbrev faceπ (s : Cut X) : X ⟶ face s := (sat s).proj

/-- Induced map when `f` respects the cuts. -/
def faceMap (f : X ⟶ Y) (s : Cut X) (t : Cut Y) : face s ⟶ face t :=
  Classical.epsilon fun g => faceπ s ≫ g = f ≫ faceπ t

theorem faceMap_eq (f : X ⟶ Y) {s : Cut X} {t : Cut Y} {g : face s ⟶ face t}
    (h : faceπ s ≫ g = f ≫ faceπ t) :
    faceMap f s t = g := by
  rw [← cancel_epi (faceπ s), h]
  exact Classical.epsilon_spec (p := fun g => faceπ s ≫ g = f ≫ faceπ t) ⟨_, h⟩

end H

namespace Tape
open MonoidalCategory
variable (T : Tape A)

/-- Lipschitz extension of the step cuts, for nonnegative profiles. -/
def kernel (w : ℝ) (p : Profile) : Cut (T.obj w) :=
  Classical.epsilon fun s => ∀ P : Pole, 0 ≤ P → P.IsAnchor →
    dist s (T.cut w P) ≤ ∫ z, |p z - P (.inr z)|

/-- Sum of the cylinders of the two kernel cuts. -/
def rect (a b : ℝ) (f g : Profile) : Cut (T.obj a ⊗ T.obj b) :=
  cylL (T.kernel a f) _ ⊔ cylR _ (T.kernel b g)

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
