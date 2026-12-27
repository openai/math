module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Lie algebra of a product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {R : Type} [CommRing R]
  {ι : Type} [Finite ι]
  (G H : GS R) (J : ι → GS R)

instance : Subsingleton (trivial R).Lie :=
  ⟨fun _ _ => Lie.ext rfl⟩

/-- Lie algebra of a binary product. -/
@[instance_reducible]
def lieProd : (G.prod H).Lie ≃ₗ[R] G.Lie × H.Lie where
  __ := (prodFst G H).lie.prod (prodSnd G H).lie
  invFun x := ⟨(x.1.val, x.2.val),
    Prod.ext x.1.reduce_eq_zero x.2.reduce_eq_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma lieProd_fst (x : (G.prod H).Lie) :
    (G.lieProd H x).1 = (prodFst G H).lie x := rfl

@[simp] lemma lieProd_snd (x : (G.prod H).Lie) :
    (G.lieProd H x).2 = (prodSnd G H).lie x := rfl

/-- Lie algebra of a finite product. -/
@[instance_reducible]
def liePi : (pi J).Lie ≃ₗ[R] Π i, (J i).Lie where
  __ := LinearMap.pi fun i => (piπ J i).lie
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).reduce_eq_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma liePi_apply (x : (pi J).Lie) (i : ι) :
    liePi J x i = (piπ J i).lie x := rfl

variable {G H J}

@[simp] lemma prodFst_lie_symm (x : G.Lie × H.Lie) :
    (prodFst G H).lie ((G.lieProd H).symm x) = x.1 := rfl

@[simp] lemma prodSnd_lie_symm (x : G.Lie × H.Lie) :
    (prodSnd G H).lie ((G.lieProd H).symm x) = x.2 := rfl

@[simp] lemma piπ_lie_symm (x : Π i, (J i).Lie) (i : ι) :
    (piπ J i).lie ((liePi J).symm x) = x i := rfl

variable (G H J) (S : Type) [CommRing S] [Algebra R S]

instance : Subsingleton ((trivial R).LieOver S) :=
  inferInstanceAs (Subsingleton (trivial S).Lie)

@[instance_reducible]
def lieOverProd : (G.prod H).LieOver S ≃ₗ[S] G.LieOver S × H.LieOver S :=
  lieProd (G.bc (algebraMap R S)) (H.bc (algebraMap R S))

@[instance_reducible]
def lieOverPi : (pi J).LieOver S ≃ₗ[S] Π i, (J i).LieOver S :=
  liePi (fun i => (J i).bc (algebraMap R S))

@[simp] lemma lieOverProd_fst (x : (G.prod H).LieOver S) :
    (G.lieOverProd H S x).1 = (prodFst G H).lieOver S x := rfl

@[simp] lemma lieOverProd_snd (x : (G.prod H).LieOver S) :
    (G.lieOverProd H S x).2 = (prodSnd G H).lieOver S x := rfl

@[simp] lemma lieOverPi_apply (x : (pi J).LieOver S) (i : ι) :
    lieOverPi J S x i = (piπ J i).lieOver S x := rfl

variable {G H J S}

@[simp] lemma prodFst_lieOver_symm (x : G.LieOver S × H.LieOver S) :
    (prodFst G H).lieOver S ((G.lieOverProd H S).symm x) = x.1 := rfl

@[simp] lemma prodSnd_lieOver_symm (x : G.LieOver S × H.LieOver S) :
    (prodSnd G H).lieOver S ((G.lieOverProd H S).symm x) = x.2 := rfl

@[simp] lemma piπ_lieOver_symm (x : Π i, (J i).LieOver S) (i : ι) :
    (piπ J i).lieOver S ((lieOverPi J S).symm x) = x i := rfl

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
