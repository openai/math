module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
# Dance tactic instance for Cloud
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
open BSD.H.Row Dance

/-- Symmetric monoidal structure on the Cloud registers, for `dance`. -/
def danceSystem (e : Env) : System registers where
  Pt a := Cloud e a.X
  unit := 0
  ten := ten
  put := perm
  put_id := perm_refl
  put_put _ _ _ := (perm_trans ..).symm
  natural := perm_mul
  assoc := ten_assoc
  swap := ten_swap
  left := ten_unitL

instance (e : Env) (A : Slot) [Live A] : Chart (Cloud e A) (danceSystem e) ⟨A⟩ where
  check := rfl

variable {e : Env} {A B : Slot} [Live A] [Live B]

example (x : Cloud e A) (y : Cloud e B) :
    x.ten y = perm (Reindex.unitL _) ((0 : Cloud e 1).ten (x.ten y)) := by
  dance
  intros; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
