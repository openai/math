module

public import OAI.NumberTheory.Langlands.AG.QC.Sec

/-!
# More on linearity of sections
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Sec

variable {k : Type} [CommRing k] {X Y : Space k} {M N : QC X}

@[simp] lemma map_inv_hom (e : M ≅ N) (s : M.Sec) :
    map e.inv (map e.hom s) = s := by rw [← map_comp, e.hom_inv_id, map_id]

@[simp] lemma map_hom_inv (e : M ≅ N) (s : N.Sec) :
    map e.hom (map e.inv s) = s := by rw [← map_comp, e.inv_hom_id, map_id]

/-- Sections of isomorphic modules. -/
def equivOfIso (e : M ≅ N) : M.Sec ≃ₗ[k] N.Sec where
  __ := mapL e.hom
  invFun := map e.inv
  left_inv := map_inv_hom e
  right_inv := map_hom_inv e

@[simp] lemma equivOfIso_apply (e : M ≅ N) (s : M.Sec) :
    equivOfIso e s = map e.hom s := rfl

@[simp] lemma equivOfIso_symm_apply (e : M ≅ N) (s : N.Sec) :
    (equivOfIso e).symm s = map e.inv s := rfl

lemma bijective_map (f : M ⟶ N) [IsIso f] : Function.Bijective (map f) :=
  (equivOfIso (asIso f)).bijective

section

variable (f : M ⟶ N)

@[simp] lemma map_zero_sec :
    map f (0 : M.Sec) = 0 :=
  map_zero (mapL f)

lemma map_add_sec (s t : M.Sec) :
    map f (s + t) = map f s + map f t :=
  map_add (mapL f) s t

lemma map_smul_sec (r : k) (s : M.Sec) :
    map f (r • s) = r • map f s :=
  map_smul (mapL f) r s

lemma map_sum_sec {ι : Type*} (t : Finset ι) (s : ι → M.Sec) :
    map f (∑ i ∈ t, s i) = ∑ i ∈ t, map f (s i) :=
  map_sum (mapL f) _ _

end

variable (g : Y ⟶ X)

@[simp] lemma pull_zero :
    pull g (0 : M.Sec) = 0 :=
  map_zero (pullL g M)

lemma pull_add (s t : M.Sec) :
    pull g (s + t) = pull g s + pull g t :=
  map_add (pullL g M) s t

lemma pull_smul (r : k) (s : M.Sec) :
    pull g (r • s) = r • pull g s :=
  map_smul (pullL g M) r s

lemma pull_sum {ι : Type*} (t : Finset ι) (s : ι → M.Sec) :
    pull g (∑ i ∈ t, s i) = ∑ i ∈ t, pull g (s i) :=
  map_sum (pullL g M) _ _

end QC.Sec
end OAI.NumberTheory.Langlands.AG
