module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CochainAb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Functor

/-!
# Comparing compact cochains when forgetting coefficients to ℤ
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

open _root_.CategoryTheory CategoryTheory SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {R K : Type} [CommRing R] [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes} (M : CRep R (GalS K S)) (r : Ref K)

/-- Comparing the local product. -/
def localAb :
    M.ab.localCochains r ⟶ (forgetComplex R).obj (M.localCochains r) :=
  piComplex.map (fun v : SPlace K S => (M.loc r v).cochainsAb)

instance : IsIso (M.localAb r) :=
  iso_forget_of_nonneg _ localCochains_isZero_neg localCochains_isZero_neg
    (fun _ => inferInstanceAs (IsIso (𝟙 _)))

lemma localAb_naturality {M N : CRep R (GalS K S)} (f : M ⟶ N) :
    f.ab.localCochains r ≫ N.localAb r =
      M.localAb r ≫ (forgetComplex R).map (f.localCochains r) :=
  Nonneg.hom_ext localCochains_isZero_neg fun _ => rfl

lemma loc_ab :
    M.cochainsAb ≫ (forgetComplex R).map (M.locMap r) =
      M.ab.locMap r ≫ M.localAb r :=
  Nonneg.hom_ext cochains_isZero_neg fun _ => rfl

/-- Comparing compact cochains. -/
def compactAb :
    M.ab.compact r ⟶ (forgetComplex R).obj (M.compact r) :=
  mappingFiber.map _ _ _ _ (loc_ab M r) ≫ inv (mappingFiber.comm (forgetAb R) _)

instance : IsIso (M.compactAb r) := by unfold compactAb; infer_instance

lemma compactAb_naturality {M N : CRep R (GalS K S)} (f : M ⟶ N) :
    f.ab.compact r ≫ N.compactAb r =
      M.compactAb r ≫ (forgetComplex R).map (f.compact r) := by
  unfold compactAb Hom.compact forgetComplex
  rw [← cancel_mono (mappingFiber.comm (forgetAb R) (N.locMap r))]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, mappingFiber.comm_natural,
    IsIso.inv_hom_id_assoc, ← mappingFiber.map_comp]
  congr 1
  · exact cochainsAb_naturality f
  · exact localAb_naturality r f

/-- Compact cohomology after forgetting. -/
def HcAb (i : ℤ) : M.ab.Hc r i ≅ (forgetAb R).obj (M.Hc r i) :=
  forgetHIso (M.compactAb r) i

lemma HcAb_naturality {M N : CRep R (GalS K S)} (f : M ⟶ N) (i : ℤ) :
    f.ab.Hc r i ≫ (N.HcAb r i).hom =
      (M.HcAb r i).hom ≫ (forgetAb R).map (f.Hc r i) :=
  forgetHIso_naturality _ _ i _ _ (compactAb_naturality r f)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
