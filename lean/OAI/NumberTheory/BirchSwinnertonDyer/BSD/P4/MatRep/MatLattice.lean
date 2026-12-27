module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Lattice

/-!
# Matrix representation as lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
open Common
open scoped Matrix

variable {p : Nat.Primes} {G ι : Type} [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι] (X : MatRep ℤ_[p] G ι)

local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

def zInc : CRep.SHom toK X.toCRep X.V where
  hom :=
    { toFun := fun x i => toK (x i)
      map_add' := fun _ _ => funext fun _ => map_add toK _ _
      map_smul' := fun _ _ => funext fun _ => map_mul toK _ _ }
  comm g x := funext ((toK).map_mulVec (X.act g) x)
  cont := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

/-- The canonical lattice in the rationalization. -/
abbrev zLattice : X.V.ZLattice p where
  T := X.toCRep
  inc := X.zInc
  injective _ _ h := funext fun i => Subtype.ext (congrFun h i)
  span := by
    let b := Pi.basisFun K ι
    refine top_unique ?_
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩
    funext j
    change toK _ = _
    simp [b,Pi.single_apply]

lemma zInc_apply (x : X.toCRep) (i : ι) :
    X.zInc x i = (x i : K) := rfl

lemma zLattice_res {G' : Type} [Group G'] [TopologicalSpace G'] (φ : G' →ₜ* G) :
    (X.res φ).zLattice = X.zLattice.res φ := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
