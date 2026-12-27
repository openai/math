module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FlatChange
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Base change: operations and criteria

Decompositions, tensors, bases, finiteness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function
open scoped TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {M M' : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {N N' : Type}
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
  {P P' : Type}
  [AddCommGroup P] [Module T P] [AddCommGroup P'] [Module T P']
  {f : M → N} {f' : M' → N'} {g : N → P}

section Sum

open Filter

variable {I : Type} {A B : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module S (B i)]
  {u : ∀ i, A i → B i}

theorem Extend.sum_decomp (σ : R →+* S)
    (p : ∀ i, M →ₗ[R] A i) (j : ∀ i, A i →ₗ[R] M)
    (h : ∀ x, ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, j i (p i x) = x)
    (x : Extend σ M) :
    ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, map σ (j i) (map σ (p i) x) = x := by
  induction x using (bc σ M).induction with
  | smul s x =>
    apply (h x).mono
    intro t ht
    simp only [map_smul, map_unit, ← Finset.smul_sum, ← map_sum, ht]
  | add _ _ hx hy =>
    apply (hx.and hy).mono
    rintro t ⟨a,b⟩
    simp [Finset.sum_add_distrib,a,b]

theorem IsBC.of_sum
    (p : ∀ i, M →ₗ[R] A i) (j : ∀ i, A i →ₗ[R] M)
    (q : ∀ i, N →ₗ[S] B i) (k : ∀ i, B i →ₗ[S] N)
    (hm : ∀ x, ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, j i (p i x) = x)
    (hn : ∀ y, ∀ᶠ s : Finset I in atTop, ∑ i ∈ s, k i (q i y) = y)
    (hu : ∀ i, IsBC σ (u i))
    (hp : ∀ i x, q i (f x) = u i (p i x)) (hj : ∀ i x, k i (u i x) = f (j i x)) :
    IsBC σ f := by
  have ext {x y} (e : ∀ i, q i x = q i y) : x = y := by
    obtain ⟨s,hx,hy⟩ := ((hn x).and (hn y)).exists
    rw [← hx]
    simp_rw [e]
    exact hy
  have hf : IsSL σ f :=
    ⟨fun _ _ => ext fun i => by simp [hp,(hu i).map_add],
     fun _ _ => ext fun i => by simp [hp,(hu i).map_smul]⟩
  rw [iff_extend hf]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hz (i) : Extend.map σ (p i) x = 0 := by
      apply (hu i).extend_bijective.1
      rw [← hf.extend_naturality (hu i).sl (p i) (q i) (hp i), hx, map_zero,map_zero]
    obtain ⟨s,hs⟩ := (Extend.sum_decomp σ p j hm x).exists
    simpa [hz] using hs.symm
  · intro y
    obtain ⟨s,hs⟩ := (hn y).exists
    rw [← hs]
    change _ ∈ hf.extend.range
    apply Submodule.sum_mem
    intro i _
    obtain ⟨x,hx⟩ := (hu i).extend_bijective.2 (q i y)
    rw [← hx, (hu i).extend_naturality hf (j i) (k i) (hj i)]
    exact LinearMap.mem_range_self ..

private theorem pi_sum [Fintype I] [DecidableEq I] (x : ∀ i, A i) :
    ∀ᶠ s : Finset I in atTop,
      ∑ i ∈ s, (LinearMap.single R A i) (LinearMap.proj (R := R) i x) = x := by
  apply (eventually_ge_atTop Finset.univ).mono
  intro s hs
  obtain rfl : s = Finset.univ := le_antisymm (Finset.subset_univ _) hs
  funext i
  simp [Finset.sum_apply]

theorem IsBC.pi [Finite I] (hu : ∀ i, IsBC σ (u i)) :
    IsBC σ (fun x : ∀ i, A i => fun i => u i (x i)) := by
  classical
  let := Fintype.ofFinite I
  refine of_sum LinearMap.proj (LinearMap.single R A)
    LinearMap.proj (LinearMap.single S B) (pi_sum (R := R)) (pi_sum (R := S)) hu (fun _ _ => rfl) ?_
  intro i x
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h,(hu j).map_zero]

end Sum

namespace IsBC

theorem prod (hf : IsBC σ f) (hf' : IsBC σ f') :
    IsBC σ (fun x : M × M' => (f x.1, f' x.2)) :=
  middle_exact (LinearMap.inl R M M') (LinearMap.snd R M M')
    (LinearMap.inl S N N') (LinearMap.snd S N N')
    (by rintro ⟨x,y⟩; simp [Set.mem_range,eq_comm])
    (by rintro ⟨x,y⟩; simp [Set.mem_range,eq_comm])
    (fun x => ⟨(0,x),rfl⟩) (fun _ _ h => congrArg Prod.fst h)
    hf ⟨fun _ _ => Prod.ext (hf.map_add ..) (hf'.map_add ..),
        fun _ _ => Prod.ext (hf.map_smul ..) (hf'.map_smul ..)⟩
    hf' (fun x => Prod.ext rfl hf'.map_zero.symm) (fun _ => rfl)

open TensorProduct

private theorem tensor_aux [Algebra R S]
    (hf : IsBC (algebraMap R S) f) (hf' : IsBC (algebraMap R S) f')
    (g : (M ⊗[R] M') →+ (N ⊗[S] N')) (h : ∀ x y, g (x ⊗ₜ y) = f x ⊗ₜ f' y) :
    IsBC (algebraMap R S) g := by
  apply of_tensorEquiv (AlgebraTensorModule.distribBaseChange R S M M' ≪≫ₗ
    TensorProduct.congr hf.tensorEquiv hf'.tensorEquiv)
  intro x
  induction x with
  | add _ _ hx hy => rw [tmul_add,map_add,hx,hy,map_add]
  | tmul => simp [h]

theorem tensor (hf : IsBC σ f) (hf' : IsBC σ f')
    (g : (M ⊗[R] M') →+ (N ⊗[S] N')) (h : ∀ x y, g (x ⊗ₜ y) = f x ⊗ₜ f' y) :
    IsBC σ g :=
  letI := σ.toAlgebra
  tensor_aux hf hf' g h

theorem tensor_map (hf : IsBC σ f) (hf' : IsBC σ f') :
    IsBC σ (TensorProduct.map hf.map hf'.map) :=
  hf.tensor hf' (TensorProduct.map hf.map hf'.map).toAddMonoidHom
    (TensorProduct.map_tmul hf.map hf'.map)

variable {Q : Type} [AddCommGroup Q] [Module S Q]

def lift₂ (hf : IsBC σ f) (hf' : IsBC σ f')
    (g : M →ₛₗ[σ] M' →ₛₗ[σ] Q) : N →ₗ[S] N' →ₗ[S] Q :=
  TensorProduct.curry ((hf.tensor_map hf').lift (TensorProduct.lift g))

@[simp] theorem lift₂_apply (hf : IsBC σ f) (hf' : IsBC σ f')
    (g : M →ₛₗ[σ] M' →ₛₗ[σ] Q) (x y) :
    hf.lift₂ hf' g (f x) (f' y) = g x y := by
  rw [lift₂, TensorProduct.curry_apply,
    ← show TensorProduct.map hf.map hf'.map (x ⊗ₜ y) = f x ⊗ₜ f' y from map_tmul ..,
    lift_apply, TensorProduct.lift.tmul]

section Finite

private theorem finite_aux [Algebra R S] (hf : IsBC (algebraMap R S) f)
    [Module.Finite R M] : Module.Finite S N :=
  Module.Finite.equiv hf.tensorEquiv

theorem finite (hf : IsBC σ f) [Module.Finite R M] : Module.Finite S N :=
  letI := σ.toAlgebra
  finite_aux hf

private theorem descend_aux [Algebra R S] (hf : IsBC (algebraMap R S) f)
    [Module.FaithfullyFlat R S] [Module.Finite S N] : Module.Finite R M :=
  have := Module.Finite.equiv hf.tensorEquiv.symm
  Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

theorem finite_iff (hf : IsBC σ f) (hσ : σ.FaithfullyFlat) :
    Module.Finite S N ↔ Module.Finite R M :=
  letI := σ.toAlgebra
  have : Module.FaithfullyFlat R S := hσ
  ⟨fun _ => descend_aux hf, fun _ => hf.finite⟩

end Finite

open Module

variable {I : Type}

def unitBasis (σ : R →+* S) (b : Basis I R M) : Basis I S (Extend σ M) :=
  letI := σ.toAlgebra
  b.baseChange S

@[simp] theorem unitBasis_apply (σ : R →+* S) (b : Basis I R M) (i) :
    unitBasis σ b i = Extend.unit σ (b i) :=
  letI := σ.toAlgebra
  b.baseChange_apply S i

@[simp] theorem unitBasis_repr (σ : R →+* S) (b : Basis I R M) (x i) :
    (unitBasis σ b).repr (Extend.unit σ x) i = σ (b.repr x i) := by
  let := σ.toAlgebra
  change (b.baseChange S).repr (1 ⊗ₜ x) i = algebraMap R S _
  simp [Algebra.smul_def]

def basis (hf : IsBC σ f) (b : Basis I R M) : Basis I S N :=
  (unitBasis σ b).map ((Extend.bc σ M).equiv hf)

@[simp] theorem basis_apply (hf : IsBC σ f) (b : Basis I R M) (i) :
    hf.basis b i = f (b i) := by simp [basis]

@[simp] theorem basis_repr (hf : IsBC σ f) (b : Basis I R M) (x i) :
    (hf.basis b).repr (f x) i = σ (b.repr x i) := by simp [basis]

theorem of_basis (hf : IsSL σ f) (b : Basis I R M) (c : Basis I S N)
    (e : ∀ i, f (b i) = c i) : IsBC σ f := by
  rw [iff_extend hf]
  suffices hf.extend = ((unitBasis σ b).equiv c (Equiv.refl _)).toLinearMap by
    rw [this]
    exact ((unitBasis σ b).equiv c (Equiv.refl _)).bijective
  apply (unitBasis σ b).ext
  intro i
  rw [LinearEquiv.coe_coe, Basis.equiv_apply, unitBasis_apply, hf.extend_unit, e]
  rfl

theorem free (hf : IsBC σ f) [Module.Free R M] : Module.Free S N :=
  Module.Free.of_basis (hf.basis (Module.Free.chooseBasis R M))

theorem rank_eq (hf : IsBC σ f) [Module.Free R M] [Nontrivial S] :
    Module.rank S N = Module.rank R M := by
  have : Nontrivial R := σ.domain_nontrivial
  let b := Module.Free.chooseBasis R M
  simpa using (hf.basis b).mk_eq_rank.symm.trans b.mk_eq_rank

theorem finrank_eq (hf : IsBC σ f) [Module.Free R M] [Nontrivial S] :
    Module.finrank S N = Module.finrank R M :=
  congrArg Cardinal.toNat hf.rank_eq

section Finsupp

open Filter

variable (R) in
private theorem sum_finsupp (x : I →₀ M) :
    ∀ᶠ s : Finset I in atTop,
      ∑ i ∈ s, Finsupp.lsingle (R := R) i (Finsupp.lapply (R := R) i x) = x := by
  apply (eventually_ge_atTop x.support).mono
  intro s hs
  exact (x.sum_of_support_subset hs Finsupp.single (by simp)).symm.trans (Finsupp.sum_single x)

theorem finsupp (hf : IsBC σ f) (I : Type) :
    IsBC σ (Finsupp.mapRange (α := I) f hf.map_zero) :=
  of_sum Finsupp.lapply Finsupp.lsingle Finsupp.lapply Finsupp.lsingle
    (sum_finsupp R) (sum_finsupp S) (fun _ => hf)
    (fun _ _ => rfl) (fun _ _ => Finsupp.mapRange_single.symm)

theorem linearCombination (hf : IsBC σ f) (v : I → M) (x : I →₀ R) :
    Finsupp.linearCombination S (f ∘ v) (Finsupp.mapRange σ (map_zero σ) x) =
    f (Finsupp.linearCombination R v x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [hf.map_zero]
  | add _ _ h k => rw [Finsupp.mapRange_add (map_add σ),map_add,map_add,hf.map_add,h,k]
  | single => simp [hf.map_smul]

theorem linearIndependent (hf : IsBC σ f) (hσ : σ.Flat) {v : I → M}
    (h : LinearIndependent R v) : LinearIndependent S (f ∘ v) := by
  rw [linearIndependent_iff_injective_finsuppLinearCombination] at h ⊢
  exact ((ring σ).finsupp I).transfer_injective hf _ _ (hf.linearCombination v) hσ h

theorem linearIndependent_iff (hf : IsBC σ f) (hσ : σ.FaithfullyFlat) (v : I → M) :
    LinearIndependent S (f ∘ v) ↔ LinearIndependent R v := by
  simp only [linearIndependent_iff_injective_finsuppLinearCombination]
  exact ((ring σ).finsupp I).injective_iff hf _ _ (hf.linearCombination v) hσ

theorem span_image_top (hf : IsBC σ f) {v : I → M}
    (h : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span S (Set.range (f ∘ v)) = ⊤ := by
  rw [span_range_eq_top_iff_surjective_finsuppLinearCombination] at h ⊢
  exact ((ring σ).finsupp I).transfer_surjective hf _ _ (hf.linearCombination v) h

theorem span_image_top_iff (hf : IsBC σ f) (hσ : σ.FaithfullyFlat) (v : I → M) :
    Submodule.span S (Set.range (f ∘ v)) = ⊤ ↔ Submodule.span R (Set.range v) = ⊤ := by
  simp only [span_range_eq_top_iff_surjective_finsuppLinearCombination]
  exact ((ring σ).finsupp I).surjective_iff hf _ _ (hf.linearCombination v) hσ

end Finsupp

def linearMap (hf : IsBC σ f) (hf' : IsSL σ f') :
    (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N') where
  toFun u := hf.lift (hf'.map.comp u)
  map_add' _ _ := hf.ext _ _ (by simp [hf'.map_add])
  map_smul' _ _ := hf.ext _ _ (by simp)

@[simp] theorem linearMap_apply (hf : IsBC σ f) (hf' : IsSL σ f') (u) (x) :
    hf.linearMap hf' u (f x) = f' (u x) := hf.lift_apply _ x

theorem bc_linearMap (hf : IsBC σ f) (hf' : IsBC σ f')
    [Module.Free R M] [Module.Finite R M] : IsBC σ (hf.linearMap hf'.sl) := by
  let b := Module.Free.chooseBasis R M
  let c := hf.basis b
  let u := b.constr (M' := M') R
  let v := c.constr (M' := N') S
  refine (pi (fun _ : Free.ChooseBasisIndex R M => hf')).transport
    (.of_linear u.toLinearMap) (.of_linear v.toLinearMap) u.bijective v.bijective ?_
  intro y
  apply c.ext
  intro i
  change c.constr S _ (c i) = hf.linearMap hf'.sl (b.constr R y) (hf.basis b i)
  rw [Basis.constr_basis, hf.basis_apply, linearMap_apply, Basis.constr_basis]

end IsBC

instance [Module.Finite R M] : Module.Finite S (Extend σ M) := (Extend.bc σ M).finite

instance [Module.Free R M] : Module.Free S (Extend σ M) := (Extend.bc σ M).free

namespace IsBC

variable [Module.Free R M] [Module.Finite R M] {L : Type} [Field L]
  {W : Type}
  [AddCommGroup W] [Module L W]
  {σ : R →+* L} {f : M → W}

theorem of_finrank (hf : IsSL σ f) (h : Submodule.span L (Set.range f) = ⊤)
    (e : Module.finrank R M = Module.finrank L W) :
    IsBC σ f := by
  have hs := hf.extend_surjective_iff.mpr h
  have := Module.Finite.of_surjective hf.extend hs
  have eq := (Extend.bc σ M).finrank_eq.trans e
  exact (iff_extend hf).mpr
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hs,hs⟩

theorem iff_finrank (hf : IsSL σ f) :
    IsBC σ f ↔ Submodule.span L (Set.range f) = ⊤ ∧
      Module.finrank R M = Module.finrank L W :=
  ⟨fun h => ⟨h.span,h.finrank_eq.symm⟩, fun h => of_finrank hf h.1 h.2⟩

end IsBC
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
