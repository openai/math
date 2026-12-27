module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable

/-!
# Lattices and components of products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [RCLike K] {ι : Type}

lemma numComponents_eq_one (G : GS K) :
    G.numComponents = 1 ↔ Function.Surjective G.exp := by
  rw [numComponents, AddSubgroup.index_eq_one, AddMonoidHom.range_eq_top]

@[simp] lemma numComponents_trivial : (trivial K).numComponents = 1 :=
  (numComponents_eq_one _).mpr (fun _ => ⟨0,rfl⟩)

variable {G H : GS K} [G.IsSmooth] [H.IsSmooth]

lemma numComponents_iso (e : G ≅ H) :
    G.numComponents = H.numComponents :=
  index_range_eq_of_equiv _ _ (lieEquiv e).toAddEquiv (isoPt e (.id K)) (e.hom.app_exp)

variable (G H)

lemma exp_prod (x : (G.prod H).Lie) :
    (G.prod H).exp x = (G.exp (G.lieProd H x).1, H.exp (G.lieProd H x).2) :=
  Prod.ext ((prodFst G H).app_exp x) ((prodSnd G H).app_exp x)

lemma mem_lattice_prod (x : (G.prod H).Lie) :
    x ∈ (G.prod H).lattice ↔
      (G.lieProd H x).1 ∈ G.lattice ∧ (G.lieProd H x).2 ∈ H.lattice := by
  rw [mem_lattice, exp_prod]
  exact Prod.ext_iff

/-- Period lattice of a product. -/
@[instance_reducible]
def latticeProd : (G.prod H).lattice ≃ₗ[ℤ] G.lattice × H.lattice where
  __ := (prodFst G H).onLattice.prod (prodSnd G H).onLattice
  invFun x := ⟨(G.lieProd H).symm (x.1,x.2),
    (mem_lattice_prod G H _).mpr ⟨x.1.property, x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma latticeProd_fst (x : (G.prod H).lattice) :
    (G.latticeProd H x).1 = (prodFst G H).onLattice x := rfl

@[simp] lemma latticeProd_snd (x : (G.prod H).lattice) :
    (G.latticeProd H x).2 = (prodSnd G H).onLattice x := rfl

lemma exp_range_prod :
    (G.prod H).exp.range = G.exp.range.prod H.exp.range := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨x,hx⟩
    rw [exp_prod] at hx
    cases hx
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · change (∃ x, G.exp x = a) ∧ (∃ y, H.exp y = b) → _
    rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact ⟨(G.lieProd H).symm (x,y), exp_prod _ _ _⟩

@[simp] lemma numComponents_prod :
    (G.prod H).numComponents = G.numComponents * H.numComponents := by
  rw [numComponents, exp_range_prod]
  exact AddSubgroup.index_prod _ _

variable (J : ι → GS K) [∀ i, (J i).IsSmooth]

section
variable [Finite ι]

lemma exp_pi (x : (pi J).Lie) (i : ι) :
    (pi J).exp x i = (J i).exp (liePi J x i) :=
  (piπ J i).app_exp x

lemma mem_lattice_pi (x : (pi J).Lie) :
    x ∈ (pi J).lattice ↔ ∀ i, liePi J x i ∈ (J i).lattice := by
  rw [mem_lattice, funext_iff]
  exact forall_congr' fun i => by rw [exp_pi]; rfl

/-- Period lattice of a product. -/
@[instance_reducible]
def latticePi : (pi J).lattice ≃ₗ[ℤ] Π i, (J i).lattice where
  __ := LinearMap.pi fun i => (piπ J i).onLattice
  invFun x := ⟨(liePi J).symm (fun i => x i),
    (mem_lattice_pi J _).mpr fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma latticePi_apply (x : (pi J).lattice) (i : ι) :
    latticePi J x i = (piπ J i).onLattice x := rfl

lemma exp_range_pi :
    (pi J).exp.range = AddSubgroup.pi Set.univ (fun i => (J i).exp.range) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩ i -
    exact ⟨_,(exp_pi J x i).symm⟩
  · intro h
    choose x hx using (fun i => h i (Set.mem_univ i))
    refine ⟨(liePi J).symm x, funext fun i => ?_⟩
    rw [exp_pi, LinearEquiv.apply_symm_apply, hx]

end

@[simp] lemma numComponents_pi [Fintype ι] :
    (pi J).numComponents = ∏ i, (J i).numComponents := by
  rw [numComponents, exp_range_pi]
  exact index_pi _

variable {R : Type} [CommRing R] (X Y : GS R) [X.IsSmooth] [Y.IsSmooth]
  (A : ι → GS R) [∀ i, (A i).IsSmooth]

section
variable [Algebra R ℝ]

@[simp] lemma realComponents_trivial : (trivial R).realComponents = 1 :=
  numComponents_trivial (K := ℝ)

lemma realComponents_iso {X Y : GS R} [X.IsSmooth] [Y.IsSmooth] (e : X ≅ Y) :
    X.realComponents = Y.realComponents :=
  numComponents_iso ((baseChange (algebraMap R ℝ)).mapIso e)

@[simp] lemma realComponents_prod :
    (X.prod Y).realComponents = X.realComponents * Y.realComponents :=
  numComponents_prod (X.bc (algebraMap R ℝ)) (Y.bc (algebraMap R ℝ))

@[simp] lemma realComponents_pi [Fintype ι] :
    (pi A).realComponents = ∏ i, (A i).realComponents :=
  numComponents_pi (fun i => (A i).bc (algebraMap R ℝ))

end

lemma expOver_prod [Algebra R K] (x : (X.prod Y).LieOver K) :
    (X.prod Y).expOver K x =
      (X.expOver K (X.lieOverProd Y K x).1, Y.expOver K (X.lieOverProd Y K x).2) :=
  exp_prod (X.bc (algebraMap R K)) (Y.bc (algebraMap R K)) x

lemma expOver_pi [Algebra R K] [Finite ι] (x : (pi A).LieOver K) (i : ι) :
    (pi A).expOver K x i = (A i).expOver K (lieOverPi A K x i) :=
  exp_pi (fun i => (A i).bc (algebraMap R K)) x i

section
variable [Algebra R ℂ]

@[instance_reducible]
def bettiProd : (X.prod Y).betti ≃ₗ[ℤ] X.betti × Y.betti :=
  latticeProd (X.bc (algebraMap R ℂ)) (Y.bc (algebraMap R ℂ))

lemma mem_betti_prod (x : (X.prod Y).LieOver ℂ) :
    x ∈ (X.prod Y).betti ↔
      (X.lieOverProd Y ℂ x).1 ∈ X.betti ∧ (X.lieOverProd Y ℂ x).2 ∈ Y.betti :=
  mem_lattice_prod (X.bc (algebraMap R ℂ)) (Y.bc (algebraMap R ℂ)) x

@[instance_reducible]
def bettiPi [Finite ι] : (pi A).betti ≃ₗ[ℤ] Π i, (A i).betti :=
  latticePi fun i => (A i).bc (algebraMap R ℂ)

lemma mem_betti_pi [Finite ι] (x : (pi A).LieOver ℂ) :
    x ∈ (pi A).betti ↔ ∀ i, lieOverPi A ℂ x i ∈ (A i).betti :=
  mem_lattice_pi (fun i => (A i).bc (algebraMap R ℂ)) x

end

section
variable [Algebra R ℝ]

@[instance_reducible]
def realLatticeProd : (X.prod Y).realLattice ≃ₗ[ℤ] X.realLattice × Y.realLattice :=
  latticeProd (X.bc (algebraMap R ℝ)) (Y.bc (algebraMap R ℝ))

lemma mem_realLattice_prod (x : (X.prod Y).LieOver ℝ) :
    x ∈ (X.prod Y).realLattice ↔
      (X.lieOverProd Y ℝ x).1 ∈ X.realLattice ∧ (X.lieOverProd Y ℝ x).2 ∈ Y.realLattice :=
  mem_lattice_prod (X.bc (algebraMap R ℝ)) (Y.bc (algebraMap R ℝ)) x

@[instance_reducible]
def realLatticePi [Finite ι] : (pi A).realLattice ≃ₗ[ℤ] Π i, (A i).realLattice :=
  latticePi fun i => (A i).bc (algebraMap R ℝ)

lemma mem_realLattice_pi [Finite ι] (x : (pi A).LieOver ℝ) :
    x ∈ (pi A).realLattice ↔ ∀ i, lieOverPi A ℝ x i ∈ (A i).realLattice :=
  mem_lattice_pi (fun i => (A i).bc (algebraMap R ℝ)) x

end

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
