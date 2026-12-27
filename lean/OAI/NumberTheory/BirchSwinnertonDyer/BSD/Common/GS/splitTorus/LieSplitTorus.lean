module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC

/-!
# Lie basis of a split torus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common.GS.splitTorus

variable (R S : Type) [CommRing R] [CommRing S]
  (ι : Type) [_root_.Finite ι]

/-- Logarithmic coordinates on the Lie algebra. -/
@[instance_reducible]
def lieEquiv : (splitTorus R ι).Lie ≃ₗ[R] (ι → R) :=
  (liePi (fun _ : ι => Gm R)).trans (.piCongrRight (fun _ => Gm.dlog R))

/-- Basis of the Lie algebra in logarithmic coordinates. -/
def lieBasis : Basis ι R (splitTorus R ι).Lie :=
  letI := Fintype.ofFinite ι
  Basis.ofEquivFun (lieEquiv R ι)

variable {R S ι}

lemma lieEquiv_apply (x : (splitTorus R ι).Lie) (i : ι) :
    lieEquiv R ι x i = Gm.dlog R ((piπ _ i).lie x) := rfl

@[simp] lemma lieBasis_repr (x : (splitTorus R ι).Lie) (i : ι) :
    (lieBasis R ι).repr x i = lieEquiv R ι x i := by
  let := Fintype.ofFinite ι
  simp [lieBasis]

@[simp] lemma lieBasis_equivFun [Fintype ι] :
    (lieBasis R ι).equivFun = lieEquiv R ι := by
  ext x i
  exact lieBasis_repr x i

@[simp] lemma lieEquiv_lieBasis [DecidableEq ι] (i : ι) :
    lieEquiv R ι (lieBasis R ι i) = Pi.single i 1 := by
  ext j
  rw [← lieBasis_repr]
  by_cases h : j = i <;> simp [h]

lemma lieEquiv_lieBaseChange (f : R →+* S) (x : (splitTorus R ι).Lie) (i : ι) :
    lieEquiv S ι ((splitTorus R ι).lieBaseChange f x) i = f (lieEquiv R ι x i) := by
  let u := piπ (fun _ => Gm R) i
  change Gm.dlog S ((u.bc f).lie _) = _
  rw [u.lie_baseChange]
  exact Gm.dlog_lieBaseChange _ _

@[simp] lemma lieBaseChange_lieBasis (f : R →+* S) (i : ι) :
    (splitTorus R ι).lieBaseChange f (lieBasis R ι i) = lieBasis S ι i := by
  classical
  apply (lieEquiv S ι).injective
  ext j
  rw [lieEquiv_lieBaseChange, lieEquiv_lieBasis, lieEquiv_lieBasis]
  by_cases h : j = i <;> simp [h]

@[simp] lemma lieBasisBC (f : R →+* S) :
    (splitTorus R ι).lieBasisBC f (lieBasis R ι) = lieBasis S ι := by
  ext1 i
  rw [lieBasisBC_apply]
  exact lieBaseChange_lieBasis f i

@[simp] lemma lieExtend_lieBasis [Algebra R S] (i : ι) :
    (splitTorus R ι).lieExtend S (lieBasis R ι i) = lieBasis S ι i :=
  lieBaseChange_lieBasis (algebraMap R S) i

@[simp] lemma lieBasisOver [Algebra R S] :
    (splitTorus R ι).lieBasisOver S (lieBasis R ι) = lieBasis S ι :=
  lieBasisBC (algebraMap R S)

lemma lieBasis_eq (i : ι) :
    lieBasis R ι i = (piι _ i).lie ((Gm.dlog R).symm 1) := by
  classical
  apply (lieEquiv R ι).injective
  ext j
  rw [lieEquiv_lieBasis, lieEquiv_apply, ← LinearMap.comp_apply, ← comp_lie]
  by_cases h : i = j
  · subst h
    simp
  · simp [Ne.symm h, piι_π_ne _ h]

end BSD.Common.GS.splitTorus

end OAI.NumberTheory.BirchSwinnertonDyer
