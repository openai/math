module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.AmbientMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Basic

/-!
# The arithmetic compact cochains

The indexing set includes all archimedean places. Local terms are
ordinary Galois cochains, including there (no Tate modification).

We give both an ordinary and a right-homogeneous model; in the latter,
the local cochains use the global absolute group for tuples. There is a
canonical map to the ordinary model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory _root_.CochainComplex CochainComplex

variable {R : Type} [CommRing R]

section Aux
variable {C : Type*} [Category* C] {I : Type}

lemma piComplex.isZero_term {X : I → CochainComplex (ModuleCat R) ℤ} {i : ℤ}
    (h : ∀ v, Limits.IsZero ((X v).X i)) : Limits.IsZero ((piComplex X).X i) := by
  simp only [ModuleCat.isZero_iff_subsingleton] at *
  constructor
  intro x y
  ext v
  exact Subsingleton.elim _ _

variable {D : Type*} [Category* D] [Preadditive D] [Limits.HasBinaryBiproducts D]
    {F G : C ⥤ CochainComplex D ℤ} (τ : F ⟶ G)

abbrev fiberComplexFunctor : C ⥤ CochainComplex D ℤ where
  obj M := mappingFiber (τ.app M)
  map f := mappingFiber.map _ _ _ _ (τ.naturality f)
  map_id _ := by simp
  map_comp _ _ := by rw [← mappingFiber.map_comp]; simp

variable [Preadditive C]

instance [F.Additive] [G.Additive] : (fiberComplexFunctor τ).Additive where
  map_add := by
    intros; dsimp [fiberComplexFunctor]
    ext i
    apply mappingFiber.hom_ext _ (i-1) (by omega) <;> simp

instance [Linear R C] [Linear R D] [F.Linear R] [G.Linear R] :
    (fiberComplexFunctor τ).Linear R where
  map_smul := by
    intros; dsimp [fiberComplexFunctor]
    ext i
    apply mappingFiber.hom_ext _ (i-1) (by omega) <;> simp

end Aux

namespace CRep
variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} {M N : CRep R (GalS K S)}

section Ordinary

abbrev localCochains (M : CRep R (GalS K S)) (r : Ref K) :=
  piComplex (fun v : SPlace K S => (M.loc r v).cochains)

abbrev Hom.localCochains (f : M ⟶ N) (r : Ref K) :
    M.localCochains r ⟶ N.localCochains r :=
  piComplex.map (fun v : SPlace K S => (f.loc r v).cochains)

lemma localCochains_isZero_neg {r : Ref K} {i : ℤ} (h : i < 0) :
    Limits.IsZero ((M.localCochains r).X i) :=
  piComplex.isZero_term (fun _ => cochains_isZero_neg h)

variable (R S) in
abbrev localCochainsFunctor (r : Ref K) :
    CRep R (GalS K S) ⥤ CochainComplex (ModuleCat R) ℤ where
  obj M := M.localCochains r
  map f := f.localCochains r
  map_id _ := Nonneg.hom_ext localCochains_isZero_neg (fun _ => rfl)
  map_comp _ _ := Nonneg.hom_ext localCochains_isZero_neg (fun _ => rfl)

instance (r : Ref K) : (localCochainsFunctor R S r).Additive where
  map_add := by
    intros; exact Nonneg.hom_ext localCochains_isZero_neg (fun _ => rfl)

instance (r : Ref K) : (localCochainsFunctor R S r).Linear R where
  map_smul := by
    intros; exact Nonneg.hom_ext localCochains_isZero_neg (fun _ => rfl)

abbrev locAt (M : CRep R (GalS K S)) (r : Ref K) (v : Place K) :
    M.cochains ⟶ (M.loc r v).cochains :=
  M.rest (GalS.loc S r v)

abbrev locMap (M : CRep R (GalS K S)) (r : Ref K) :
    M.cochains ⟶ M.localCochains r :=
  piComplex.lift (fun v : SPlace K S => M.locAt r v)

lemma locMap_naturality (r : Ref K) (f : M ⟶ N) :
    f.cochains ≫ N.locMap r = M.locMap r ≫ f.localCochains r := by
  apply Nonneg.hom_ext cochains_isZero_neg
  intro; rfl

variable (R S) in
abbrev locNat (r : Ref K) :
    cochainsFunctor R _ ⟶ localCochainsFunctor R S r where
  app M := M.locMap r
  naturality _ _ f := locMap_naturality r f

/-- Arithmetic compact cochains. -/
abbrev compact (M : CRep R (GalS K S)) (r : Ref K) :=
  mappingFiber (M.locMap r)

abbrev Hom.compact (f : M ⟶ N) (r : Ref K) : M.compact r ⟶ N.compact r :=
  mappingFiber.map _ _ _ _ (locMap_naturality r f)

abbrev Hc (M : CRep R (GalS K S)) (r : Ref K) (n : ℤ) :=
  (M.compact r).homology n

abbrev Hom.Hc (f : M ⟶ N) (r : Ref K) (n : ℤ) : M.Hc r n ⟶ N.Hc r n :=
  HomologicalComplex.homologyMap (f.compact r) n

variable (R S) in
abbrev compactFunctor (r : Ref K) : CRep R (GalS K S) ⥤ CochainComplex (ModuleCat R) ℤ :=
  fiberComplexFunctor (locNat R S r)

variable (R S) in
abbrev HcFunctor (r : Ref K) (n : ℤ) : CRep R (GalS K S) ⥤ ModuleCat R :=
  compactFunctor R S r ⋙ HomologicalComplex.homologyFunctor _ _ n

end Ordinary

section Ambient

abbrev ambientLocal (M : CRep R (GalS K S)) (r : Ref K) :=
  piComplex (fun v : SPlace K S => (M.loc r v).ambient (r.loc v))

abbrev Hom.ambientLocal (f : M ⟶ N) (r : Ref K) :
    M.ambientLocal r ⟶ N.ambientLocal r :=
  piComplex.map (fun v : SPlace K S => (f.loc r v).ambient (r.loc v))

lemma ambientLocal_isZero_neg {r : Ref K} {i : ℤ} (h : i < 0) :
    Limits.IsZero ((M.ambientLocal r).X i) :=
  piComplex.isZero_term (fun _ => ambient_isZero_neg h)

variable (R S) in
abbrev ambientLocalFunctor (r : Ref K) :
    CRep R (GalS K S) ⥤ CochainComplex (ModuleCat R) ℤ where
  obj M := M.ambientLocal r
  map f := f.ambientLocal r
  map_id _ := Nonneg.hom_ext ambientLocal_isZero_neg (fun _ => rfl)
  map_comp _ _ := Nonneg.hom_ext ambientLocal_isZero_neg (fun _ => rfl)

instance (r : Ref K) : (ambientLocalFunctor R S r).Additive where
  map_add := by
    intros; exact Nonneg.hom_ext ambientLocal_isZero_neg (fun _ => rfl)

instance (r : Ref K) : (ambientLocalFunctor R S r).Linear R where
  map_smul := by
    intros; exact Nonneg.hom_ext ambientLocal_isZero_neg (fun _ => rfl)

abbrev ambientLocAt (M : CRep R (GalS K S)) (r : Ref K) (v : Place K) :
    M.homogeneous ⟶ (M.loc r v).ambient (r.loc v) :=
  ambientMap (GalS.loc S r v) (𝟙 _) ⟨GalS.proj K S, (GalS.proj K S).continuous⟩
    (fun x h => (GalS.proj K S).map_mul x (r.loc v h))

abbrev ambientLocMap (M : CRep R (GalS K S)) (r : Ref K) :
    M.homogeneous ⟶ M.ambientLocal r :=
  piComplex.lift (fun v : SPlace K S => M.ambientLocAt r v)

lemma ambientLocMap_naturality (r : Ref K) (f : M ⟶ N) :
    f.homogeneous ≫ N.ambientLocMap r = M.ambientLocMap r ≫ f.ambientLocal r := by
  apply Nonneg.hom_ext ambient_isZero_neg
  intro; rfl

variable (R S) in
abbrev ambientLocNat (r : Ref K) :
    homogeneousFunctor R _ ⟶ ambientLocalFunctor R S r where
  app M := M.ambientLocMap r
  naturality _ _ f := ambientLocMap_naturality r f

/-- Right-homogeneous arithmetic compact cochains. -/
abbrev ambientCompact (M : CRep R (GalS K S)) (r : Ref K) :=
  mappingFiber (M.ambientLocMap r)

abbrev Hom.ambientCompact (f : M ⟶ N) (r : Ref K) : M.ambientCompact r ⟶ N.ambientCompact r :=
  mappingFiber.map _ _ _ _ (ambientLocMap_naturality r f)

variable (R S) in
abbrev ambientCompactFunctor (r : Ref K) : CRep R (GalS K S) ⥤ CochainComplex (ModuleCat R) ℤ :=
  fiberComplexFunctor (ambientLocNat R S r)

abbrev ambientLocalRes (M : CRep R (GalS K S)) (r : Ref K) :
    M.ambientLocal r ⟶ M.localCochains r :=
  piComplex.map (fun v : SPlace K S => (M.loc r v).ambientRes _)

lemma ambientRes_locAt (r : Ref K) (v : Place K) :
    M.ambientRes _ ≫ M.locAt r v = M.ambientLocAt r v ≫ (M.loc r v).ambientRes (r.loc v) :=
  (ambientMap_ambientRes _ _ _ _ (fun _ => rfl)).symm

lemma ambientRes_locMap (r : Ref K) :
    M.ambientRes _ ≫ M.locMap r = M.ambientLocMap r ≫ M.ambientLocalRes r := by
  apply piComplex.hom_ext
  intro v
  exact ambientRes_locAt r v

abbrev ambientCompactRes (M : CRep R (GalS K S)) (r : Ref K) :
    M.ambientCompact r ⟶ M.compact r :=
  mappingFiber.map _ _ _ _ (ambientRes_locMap r)

lemma ambientLocalRes_naturality (r : Ref K) (f : M ⟶ N) :
    f.ambientLocal r ≫ N.ambientLocalRes r = M.ambientLocalRes r ≫ f.localCochains r := by
  apply piComplex.hom_ext
  intro v
  unfold Hom.ambientLocal ambientLocalRes Hom.localCochains
  simp only [Category.assoc, piComplex.map_π, piComplex.map_π_assoc, ambientRes_naturality]

lemma ambientCompactRes_naturality (r : Ref K) (f : M ⟶ N) :
    f.ambientCompact r ≫ N.ambientCompactRes r = M.ambientCompactRes r ≫ f.compact r := by
  unfold Hom.ambientCompact ambientCompactRes Hom.compact
  rw [← mappingFiber.map_comp, ← mappingFiber.map_comp]
  congr 1
  · exact ambientRes_naturality f
  · exact ambientLocalRes_naturality r f

variable (R S) in
abbrev ambientLocalResNat (r : Ref K) :
    ambientLocalFunctor R S r ⟶ localCochainsFunctor R S r where
  app M := M.ambientLocalRes r
  naturality _ _ f := ambientLocalRes_naturality r f

variable (R S) in
abbrev ambientCompactResNat (r : Ref K) :
    ambientCompactFunctor R S r ⟶ compactFunctor R S r where
  app M := M.ambientCompactRes r
  naturality _ _ f := ambientCompactRes_naturality r f

end Ambient

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
