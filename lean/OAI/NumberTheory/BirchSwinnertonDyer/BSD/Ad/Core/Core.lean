module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.DCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
# Dance tactic instance for Core
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core
open BSD.H.Row Dance

/-- Symmetric monoidal structure on the Core registers, for `dance`. -/
def danceSystem (e : Env) : System registers where
  Pt a := Core e a.X
  unit := 0
  ten := ten
  put := perm
  put_id := perm_refl
  put_put _ _ _ := (perm_trans ..).symm
  natural := perm_mul
  assoc := ten_assoc
  swap := ten_swap
  left := ten_unitL

instance (e : Env) (A : Slot) [Live A] : Chart (Core e A) (danceSystem e) ⟨A⟩ where
  check := rfl

variable {e : Env} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

example (x : Core e A) (y : Core e B)
    (r : Reindex (A*B) C) :
    r.symm ◂ₛ r ◂ₛ (x ⊗ₛ y) = Reindex.swap B A ◂ₛ (y ⊗ₛ x) := by
  dance
  intros i a b
  -- goal: r.symm i (r i (a,b)) = Reindex.swap B A i (b,a)
  exact (r i).symm_apply_apply _

example (x : Core e A) (y : Core e B) (z : Core e C)
    (f : Reindex (A*B*(A*C)) D) (g : Reindex (A*A*(B*C)) D)
    (h : ∀ i a b c d, f i ((a,b),d,c) = g i ((d,a),b,c)) :
    f ◂ₛ (x ⊗ₛ y ⊗ₛ (x ⊗ₛ z)) = g ◂ₛ (x ⊗ₛ x ⊗ₛ (y ⊗ₛ z)) := by
  dance [2,3,1,4]
  exact fun i a b d c => h i a b c d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core
