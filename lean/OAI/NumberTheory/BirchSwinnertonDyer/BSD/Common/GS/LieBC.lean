module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBase
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Scalar extension API for Lie algebras
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T} (G : GS R) [G.IsSmooth]

theorem isBaseChange_lieMapExtend [Algebra S T]
    (h : (algebraMap S T).comp f = g) :
    IsBaseChange T (G.lieMapExtend h) := by
  subst g
  exact (G.bc f).isBaseChange_lieExtend T

theorem isBaseChange_lieExtendOver [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] : IsBaseChange T (G.lieExtendOver S T) :=
  G.isBaseChange_lieMapExtend _

theorem lieExtend_injective (S : Type) [CommRing S] [Algebra R S] [FaithfulSMul R S] :
    Function.Injective (G.lieExtend S) := by
  intro x y h
  have h' := congrArg (G.isBaseChange_lieExtend S).equiv.symm h
  rw [IsBaseChange.equiv_symm_apply, IsBaseChange.equiv_symm_apply] at h'
  exact Module.Flat.tensorProduct_mk_injective R G.Lie S h'

theorem lieBaseChange_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (G.lieBaseChange f) := by
  let := f.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hf
  exact G.lieExtend_injective S

theorem lieMap_injective (i : S →+* T) (h : i.comp f = g) (hi : Function.Injective i) :
    Function.Injective (G.lieMap i h) := by
  subst g
  exact (G.bc f).lieBaseChange_injective i hi

theorem lieMapOver_injective [Algebra R S] [Algebra R T] (i : S →ₐ[R] T)
    (hi : Function.Injective i) :
    Function.Injective (G.lieMapOver i) :=
  G.lieMap_injective _ i.comp_algebraMap hi

theorem lieExtendOver_injective (S T : Type) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [FaithfulSMul S T] :
    Function.Injective (G.lieExtendOver S T) :=
  G.lieMapOver_injective (IsScalarTower.toAlgHom R S T)
    ((faithfulSMul_iff_algebraMap_injective S T).mp inferInstance)

variable {ι : Type*} {M : Type*} [AddCommMonoid M]

section
variable [Algebra R S]

variable {G} in
@[elab_as_elim]
theorem lie_induction {motive : G.LieOver S → Prop} (x : G.LieOver S)
    (extend : ∀ v, motive (G.lieExtend S v))
    (smul : ∀ (s : S) v, motive v → motive (s • v))
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive x :=
  (G.isBaseChange_lieExtend S).inductionOn x (motive := motive) extend smul add

theorem lie_ext [Module S M] {u v : G.LieOver S →ₗ[S] M}
    (h : ∀ x, u (G.lieExtend S x) = v (G.lieExtend S x)) : u = v :=
  (G.isBaseChange_lieExtend S).algHom_ext _ _ h

theorem lieExtend_surjective (h : Function.Surjective (algebraMap R S)) :
    Function.Surjective (G.lieExtend S) := by
  intro x
  induction x using lie_induction with
  | extend v => exact ⟨v, rfl⟩
  | smul s v ih =>
    obtain ⟨r, rfl⟩ := h s
    obtain ⟨v, rfl⟩ := ih
    exact ⟨r • v, by simp⟩
  | add v w vi wi =>
    obtain ⟨v, rfl⟩ := vi
    obtain ⟨w, rfl⟩ := wi
    exact ⟨v + w, map_add _ _ _⟩

end

theorem lieMap_surjective (i : S →+* T) (h : i.comp f = g)
    (hi : Function.Surjective i) : Function.Surjective (G.lieMap i h) := by
  subst g
  let := i.toAlgebra
  exact (G.bc f).lieExtend_surjective (S := T) hi

@[elab_as_elim]
theorem lie_bc_induction {motive : (G.bc f).Lie → Prop} (x : (G.bc f).Lie)
    (bc : ∀ v, motive (G.lieBaseChange f v))
    (smul : ∀ (s : S) v, motive v → motive (s • v))
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive x := by
  let := f.toAlgebra
  exact lie_induction (G := G) (S := S) x bc smul add

/-- Scalar extension of maps out of Lie. -/
def lieLift (S : Type) [CommRing S] [Algebra R S] [Module R M] [Module S M]
    [IsScalarTower R S M] (u : G.Lie →ₗ[R] M) :
    G.LieOver S →ₗ[S] M :=
  (G.isBaseChange_lieExtend S).lift u

@[simp] lemma lieLift_lieExtend [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]
    (u : G.Lie →ₗ[R] M) (x : G.Lie) :
    G.lieLift S u (G.lieExtend S x) = u x :=
  (G.isBaseChange_lieExtend S).lift_eq u x

/-- Scalar extension of a linear form. -/
def lieDualBC (f : R →+* S) (u : G.Lie →ₗ[R] R) : (G.bc f).Lie →ₗ[S] S :=
  letI := f.toAlgebra
  G.lieLift S ((Algebra.linearMap R S).comp u)

@[simp] lemma lieDualBC_baseChange (f : R →+* S) (u : G.Lie →ₗ[R] R) (x : G.Lie) :
    G.lieDualBC f u (G.lieBaseChange f x) = f (u x) := by
  let := f.toAlgebra
  exact G.lieLift_lieExtend (S := S) ((Algebra.linearMap R S).comp u) x

lemma lieDualBC_lieMap (u : G.Lie →ₗ[R] R) (i : S →+* T) (h : i.comp f = g)
    (x : (G.bc f).Lie) :
    G.lieDualBC g u (G.lieMap i h x) = i (G.lieDualBC f u x) := by
  induction x using lie_bc_induction with
  | bc v =>
    rw [lieMap_lieBaseChange, lieDualBC_baseChange, lieDualBC_baseChange]
    exact DFunLike.congr_fun h.symm _
  | smul s v ih => rw [LinearMap.map_smulₛₗ, map_smul, map_smul, ih]; simp
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Base-changed basis. -/
def lieBasisBC (f : R →+* S) (b : Basis ι R G.Lie) : Basis ι S (G.bc f).Lie :=
  letI := f.toAlgebra
  (G.isBaseChange_lieExtend S).basis b

lemma lieBasisBC_apply (f : R →+* S) (b : Basis ι R G.Lie) (j : ι) :
    G.lieBasisBC f b j = G.lieBaseChange f (b j) := by
  let := f.toAlgebra
  exact (G.isBaseChange_lieExtend S).basis_apply b j

@[simp] lemma lieBasisBC_repr (f : R →+* S) (b : Basis ι R G.Lie) (x : G.Lie) (j : ι) :
    (G.lieBasisBC f b).repr (G.lieBaseChange f x) j = f (b.repr x j) := by
  let := f.toAlgebra
  exact (G.isBaseChange_lieExtend S).basis_repr_comp_apply b x j

lemma lieBasisBC_coord (f : R →+* S) (b : Basis ι R G.Lie) (j : ι) :
    (G.lieBasisBC f b).coord j = G.lieDualBC f (b.coord j) := by
  let := f.toAlgebra
  refine G.lie_ext (S := S) (fun x => ?_)
  change (G.lieBasisBC f b).repr (G.lieBaseChange f x) j =
    G.lieDualBC f (b.coord j) (G.lieBaseChange f x)
  rw [lieBasisBC_repr, lieDualBC_baseChange]
  rfl

lemma lieBasisBC_repr_lieMap (b : Basis ι R G.Lie) (i : S →+* T) (h : i.comp f = g)
    (x : (G.bc f).Lie) (j : ι) :
    (G.lieBasisBC g b).repr (G.lieMap i h x) j = i ((G.lieBasisBC f b).repr x j) := by
  change (G.lieBasisBC g b).coord j _ = i ((G.lieBasisBC f b).coord j x)
  rw [lieBasisBC_coord, lieBasisBC_coord, lieDualBC_lieMap]

abbrev lieDualOver (S : Type) [CommRing S] [Algebra R S] (u : G.Lie →ₗ[R] R) :
    G.LieOver S →ₗ[S] S := G.lieDualBC (algebraMap R S) u

abbrev lieBasisOver (S : Type) [CommRing S] [Algebra R S] (b : Basis ι R G.Lie) :
    Basis ι S (G.LieOver S) := G.lieBasisBC (algebraMap R S) b

variable [Algebra R S] [Algebra R T]

@[simp] lemma lieDualOver_lieExtend (u : G.Lie →ₗ[R] R) (x : G.Lie) :
    G.lieDualOver S u (G.lieExtend S x) = algebraMap R S (u x) :=
  G.lieDualBC_baseChange _ u x

lemma lieDualOver_lieMapOver (u : G.Lie →ₗ[R] R) (i : S →ₐ[R] T) (x : G.LieOver S) :
    G.lieDualOver T u (G.lieMapOver i x) = i (G.lieDualOver S u x) :=
  G.lieDualBC_lieMap u _ i.comp_algebraMap x

lemma lieBasisOver_apply (b : Basis ι R G.Lie) (j : ι) :
    G.lieBasisOver S b j = G.lieExtend S (b j) :=
  G.lieBasisBC_apply _ b j

lemma lieBasisOver_eq (b : Basis ι R G.Lie) :
    G.lieBasisOver S b = (G.isBaseChange_lieExtend S).basis b := by
  ext1 j
  rw [lieBasisOver_apply, IsBaseChange.basis_apply]

@[simp] lemma lieBasisOver_repr (b : Basis ι R G.Lie) (x : G.Lie) (j : ι) :
    (G.lieBasisOver S b).repr (G.lieExtend S x) j = algebraMap R S (b.repr x j) :=
  G.lieBasisBC_repr _ b x j

lemma lieBasisOver_repr_lieMapOver (b : Basis ι R G.Lie) (i : S →ₐ[R] T)
    (x : G.LieOver S) (j : ι) :
    (G.lieBasisOver T b).repr (G.lieMapOver i x) j = i ((G.lieBasisOver S b).repr x j) :=
  G.lieBasisBC_repr_lieMap b _ i.comp_algebraMap x j

lemma lieBasisOver_repr_lieExtendOver [Algebra S T] [IsScalarTower R S T]
    (b : Basis ι R G.Lie) (x : G.LieOver S) (j : ι) :
    (G.lieBasisOver T b).repr (G.lieExtendOver S T x) j =
      algebraMap S T ((G.lieBasisOver S b).repr x j) :=
  G.lieBasisOver_repr_lieMapOver b (IsScalarTower.toAlgHom R S T) x j

lemma lieBasisOver_repr_smul (b : Basis ι R G.Lie) (e : S ≃ₐ[R] S)
    (x : G.LieOver S) (j : ι) :
    (G.lieBasisOver S b).repr (e • x) j = e ((G.lieBasisOver S b).repr x j) :=
  G.lieBasisOver_repr_lieMapOver b e.toAlgHom x j

variable {G} {H : GS R} [H.IsSmooth]
  {κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]

omit [Algebra R S] in
lemma NatHom.toMatrix_lie_bc (u : G ⟶ H) (f : R →+* S)
    (b : Basis ι R G.Lie) (c : Basis κ R H.Lie) :
    LinearMap.toMatrix (G.lieBasisBC f b) (H.lieBasisBC f c) (u.bc f).lie =
      (LinearMap.toMatrix b c u.lie).map f := by
  ext
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    lieBasisBC_apply, u.lie_baseChange, lieBasisBC_repr]

lemma NatHom.toMatrix_lieOver (u : G ⟶ H) (b : Basis ι R G.Lie) (c : Basis κ R H.Lie) :
    LinearMap.toMatrix (G.lieBasisOver S b) (H.lieBasisOver S c) (u.lieOver S) =
      (LinearMap.toMatrix b c u.lie).map (algebraMap R S) :=
  u.toMatrix_lie_bc _ b c

end BSD.Common.GS

namespace BSD.Common.GS

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {f : R →+* S} {g : R →+* T} (G : GS R) [G.IsSmooth]

lemma finrank_lie_bc [Nontrivial R] [Nontrivial S] [Free R G.Lie] (f : R →+* S) :
    finrank S (G.bc f).Lie = finrank R G.Lie := by
  rw [finrank_eq_card_basis (G.lieBasisBC f (Module.finBasis R G.Lie)),
    Fintype.card_fin]

lemma finrank_lieOver [Nontrivial R] [Nontrivial S] [Free R G.Lie] [Algebra R S] :
    finrank S (G.LieOver S) = finrank R G.Lie :=
  G.finrank_lie_bc _

lemma exists_frame (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (v : Fin n → M) (u : Fin n → M →ₗ[R] R),
      ∀ x : M, ∑ i, u i x • v i = x := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨j, hj⟩ := Module.projective_lifting_property p LinearMap.id hp
  let b := Pi.basisFun R (Fin n)
  refine ⟨n, fun i => p (b i), fun i => (b.coord i).comp j, fun x => ?_⟩
  change ∑ i, (b.repr (j x)) i • p (b i) = x
  simp only [← map_smul, ← map_sum, b.sum_repr]
  exact LinearMap.congr_fun hj x

lemma lie_frame_bc {ι : Type*} [Fintype ι]
    (v : ι → G.Lie) (u : ι → G.Lie →ₗ[R] R)
    (h : ∀ x : G.Lie, ∑ i, u i x • v i = x)
    (y : (G.bc f).Lie) :
    ∑ i, G.lieDualBC f (u i) y • G.lieBaseChange f (v i) = y := by
  induction y using lie_bc_induction with
  | bc x =>
    simp only [lieDualBC_baseChange, ← LinearMap.map_smulₛₗ, ← map_sum, h]
  | smul s y ih => simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ih]
  | add y z hy hz => simp only [map_add, add_smul, Finset.sum_add_distrib, hy, hz]

lemma lie_eq_of_dual (y z : (G.bc f).Lie)
    (h : ∀ u, G.lieDualBC f u y = G.lieDualBC f u z) :
    y = z := by
  obtain ⟨_, v, u, huv⟩ := exists_frame R G.Lie
  rw [← G.lie_frame_bc v u huv y, ← G.lie_frame_bc v u huv z]
  simp_rw [h]

lemma mem_range_lieMap (i : S →+* T) (h : i.comp f = g) (y : (G.bc g).Lie) :
    y ∈ Set.range (G.lieMap i h) ↔ ∀ u, G.lieDualBC g u y ∈ Set.range i := by
  constructor
  · rintro ⟨x, rfl⟩ u
    exact ⟨_, (G.lieDualBC_lieMap u i h x).symm⟩
  intro hy
  obtain ⟨_, v, u, huv⟩ := exists_frame R G.Lie
  choose c hc using fun j => hy (u j)
  refine ⟨∑ j, c j • G.lieBaseChange f (v j), ?_⟩
  simp only [map_sum, LinearMap.map_smulₛₗ, hc, lieMap_lieBaseChange]
  exact G.lie_frame_bc v u huv y

lemma mem_range_lieExtend [Algebra R S] (y : G.LieOver S) :
    y ∈ Set.range (G.lieExtend S) ↔
      ∀ u, G.lieDualOver S u y ∈ Set.range (algebraMap R S) :=
  G.mem_range_lieMap (f := .id R) _ rfl y

lemma mem_range_lieExtendOver [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (y : G.LieOver T) :
    y ∈ Set.range (G.lieExtendOver S T) ↔
      ∀ u, G.lieDualOver T u y ∈ Set.range (algebraMap S T) :=
  G.mem_range_lieMap _ (IsScalarTower.algebraMap_eq R S T).symm y

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
