module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Upgrade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.Weave

/-!
# Tensor formulae
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box
open Show

variable {X Y Z W : Land} {p : Nat.Primes} {f : X ⟶ Y}

noncomputable def K_projection (v : Y.Inv p) (hf : Compact f) :
    Upgrade₂ (Primary p) (Primary p)
      (fun A B => K! f (A ⊙[p] pull f B)) (fun A B => K! f A ⊙[p] B)
      (fun s t => km f (tensorHom p s (pb f t)))
      (fun s t => tensorHom p (km f s) t) := by
  exact Classical.choice (upgrade₂ (without_expected_type projection v hf good₁ (duet₂ p X Y)))

noncomputable def K_projection' (v : Y.Inv p) (hf : Compact f) :
    Upgrade₂ (Primary p) (Primary p)
      (fun A B => K! f (pull f A ⊙[p] B)) (fun A B => A ⊙[p] K! f B)
      (fun s t => km f (tensorHom p (pb f s) t))
      (fun s t => tensorHom p s (km f t)) := by
  exact Classical.choice (upgrade₂ (without_expected_type projection' v hf (duet₁ p Y X) good₂))

noncomputable def K_ext {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (v : Y.Inv p) (hf : Compact f) (hg : Compact g) (sq : PB a b f g) :
    Upgrade₂ (Primary p) (Primary p)
      (fun A B => K! (a ≫ f) (pull a A ⊙[p] pull b B))
      (fun A B => K! f A ⊙[p] K! g B)
      (fun s t => km (a ≫ f) (tensorHom p (pb a s) (pb b t)))
      (fun s t => tensorHom p (km f s) (km g t)) := by
  exact Classical.choice (upgrade₂ (without_expected_type external v hf hg sq good₁ good₂))

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
