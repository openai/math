module
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.LocalRing.Module

/-! Base change of kernels. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open TensorProduct Function

namespace BSD.Common.Loom

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]
variable {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  [Module S A'] [Module S B'] [Module S C']

def extend (u : A →ₛₗ[algebraMap R S] A') : S ⊗[R] A →ₗ[S] A' := by
  letI := Module.compHom A' (algebraMap R S)
  letI : IsScalarTower R S A' := ⟨fun r s x => by
    change _ = algebraMap R S r • s • x
    rw [Algebra.smul_def, mul_smul]⟩
  exact LinearMap.liftBaseChange S { u with map_smul' := u.map_smul' }

@[simp] lemma extend_tmul (u : A →ₛₗ[algebraMap R S] A') (s : S) (x : A) :
    extend u (s ⊗ₜ x) = s • u x := rfl

/-- Base change (a version avoiding a module structure over R on the target). -/
def Transfer (u : A →ₛₗ[algebraMap R S] A') : Prop := Bijective (extend u)

variable {u : A →ₛₗ[algebraMap R S] A'} {v : B →ₛₗ[algebraMap R S] B'}

lemma extend_sq (f : A →ₗ[R] B) (f' : A' →ₗ[S] B')
    (h : ∀ x, v (f x) = f' (u x)) (x : S ⊗[R] A) :
    extend v (f.baseChange S x) = f' (extend u x) := by
  induction x with
  | add x y hx hy => simp [hx,hy]
  | tmul => simp [h]

lemma Transfer.retract (hv : Transfer v) {ι : Type*} [Fintype ι]
    (f : ι → A →ₗ[R] B) (g : ι → B →ₗ[R] A)
    (f' : ι → A' →ₗ[S] B') (g' : ι → B' →ₗ[S] A')
    (hf : ∀ i x, v (f i x) = f' i (u x))
    (hg : ∀ i x, u (g i x) = g' i (v x))
    (e : ∀ x, ∑ i, g i (f i x) = x)
    (e' : ∀ x, ∑ i, g' i (f' i x) = x) :
    Transfer u := by
  constructor
  · have E (x : S ⊗[R] A) : ∑ i, (g i).baseChange S ((f i).baseChange S x) = x := by
      induction x with
      | add x y hx hy => simp [Finset.sum_add_distrib,hx,hy]
      | tmul => simp [← tmul_sum,e]
    intro x y h
    rw [← E x, ← E y]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hv.1 (by
      rw [extend_sq _ _ (hf i), extend_sq _ _ (hf i), h]))
  · intro x
    choose a ha using fun i => hv.2 (f' i x)

    refine ⟨∑ i, (g i).baseChange S (a i), ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e' x)
    rw [extend_sq _ _ (hg i), ha]

lemma Transfer.of_equiv (e : S ⊗[R] A ≃ₗ[S] A') (h : ∀ s x, e (s ⊗ₜ x) = s • u x) :
    Transfer u := by
  have : extend u = e.toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x with
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul => simp [h]
  rw [Transfer,this]
  exact e.bijective

lemma Transfer.transport (hv : Transfer v)
    (e : A ≃ₗ[R] B) (e' : A' ≃ₗ[S] B') (h : ∀ x, v (e x) = e' (u x)) :
    Transfer u :=
  hv.retract (fun _ : Unit => e.toLinearMap) (fun _ => e.symm.toLinearMap)
    (fun _ => e'.toLinearMap) (fun _ => e'.symm.toLinearMap)
    (fun _ => h) (fun _ x => e'.injective (by simp [← h])) (by simp) (by simp)

def twin (u : A →ₛₗ[algebraMap R S] A') (v : B →ₛₗ[algebraMap R S] B') :
    A × B →ₛₗ[algebraMap R S] A' × B' where
  toFun x := (u x.1, v x.2)
  map_add' _ _ := Prod.ext (u.map_add _ _) (v.map_add _ _)
  map_smul' _ _ := Prod.ext (u.map_smulₛₗ _ _) (v.map_smulₛₗ _ _)

lemma Transfer.twin (hu : Transfer u) (hv : Transfer v) : Transfer (twin u v) := by
  refine of_equiv ((prodRight ..).trans (LinearEquiv.prodCongr
    (LinearEquiv.ofBijective _ hu) (LinearEquiv.ofBijective _ hv))) ?_
  intro s x
  rw [LinearEquiv.trans_apply, prodRight_tmul]
  rfl

/-- Suitable criterion for transferring a kernel presentation. -/
lemma Transfer.kernel {w : C →ₛₗ[algebraMap R S] C'}
    (hv : Transfer v) (hw : Transfer w)
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[S] B') (g' : B' →ₗ[S] C')
    (hf : ∀ x, v (f x) = f' (u x)) (hg : ∀ x, w (g x) = g' (v x))
    (i' : Injective f') (e' : Exact f' g')
    (i : Injective (f.baseChange S))
    (e : Exact (f.baseChange S) (g.baseChange S)) : Transfer u := by
  constructor
  · intro x y h
    exact i (hv.1 (by rw [extend_sq _ _ hf, extend_sq _ _ hf, h]))
  · intro x
    obtain ⟨y,hy⟩ := hv.2 (f' x)

    obtain ⟨a,rfl⟩ := (e y).mp (hw.1 (by rw [extend_sq _ _ hg, hy, map_zero]; exact e'.apply_apply_eq_zero x))
    exact ⟨a,i' (by rwa [← extend_sq _ _ hf])⟩

variable {ι : Type*} [Fintype ι]

lemma smul_expr (r : ι → R) (x : A) :
    x ∈ (Ideal.span (Set.range r)) • (⊤ : Submodule R A) ↔ ∃ a : ι → A, ∑ i, r i • a i = x := by
  constructor
  · intro h
    refine Submodule.smul_induction_on (p := fun x => ∃ a : ι → A, ∑ i, r i • a i = x) h ?_ ?_
    · intro t ht y _
      obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ht
      refine ⟨fun i => c i • y, ?_⟩
      simp [Finset.sum_smul, mul_comm, ← mul_smul]
    · intro x y hx hy
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨fun i => a i + b i, by simp [smul_add, Finset.sum_add_distrib]⟩
  · rintro ⟨a,rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (Ideal.subset_span ⟨i,rfl⟩) trivial

/-- Lifts preserving one fixed relation. -/
def Lifts (r : ι → R) (g : B →ₗ[R] C) : Prop :=
  ∀ z : ι → C, ∑ i, r i • z i = 0 → ∃ y : ι → B, (∀ i, g (y i) = z i) ∧ ∑ i, r i • y i = 0

lemma smul_reflect (r : ι → R) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (inj : Injective f) (e : Exact f g) (hg : Lifts r g)
    (I : Ideal R) (hI : Ideal.span (Set.range r) = I) (x : A)
    (h : f x ∈ I • (⊤ : Submodule R B)) : x ∈ I • (⊤ : Submodule R A) := by
  rw [← hI, smul_expr] at h ⊢
  obtain ⟨b,hb⟩ := h
  obtain ⟨y,hy,ey⟩ := hg (g <| b ·) (by simpa [← hb] using (e.apply_apply_eq_zero x))
  choose a ha using fun i => (e (b i - y i)).mp (by rw [map_sub, hy, sub_self])
  refine ⟨a, inj ?_⟩
  simp [smul_sub, ha, Finset.sum_sub_distrib, ey, hb]

lemma mod_inj (I : Ideal R) (f : A →ₗ[R] B)
    (h : ∀ x, f x ∈ I • (⊤ : Submodule R B) → x ∈ I • (⊤ : Submodule R A)) :
    Injective (f.baseChange (R ⧸ I)) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := (quotTensorEquivQuotSMul _ _).symm.surjective x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotTensorEquivQuotSMul_symm_mk, LinearMap.baseChange_tmul,
      ← quotTensorEquivQuotSMul_symm_mk, ← quotTensorEquivQuotSMul_symm_mk,
      EmbeddingLike.map_eq_zero_iff, EmbeddingLike.map_eq_zero_iff,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  exact h _

variable {k : Type*} [Field k] [Algebra R k]

lemma flat_field [IsDomain R] (h : Injective (algebraMap R k)) : Module.Flat R k := by
  let := (IsFractionRing.lift h : FractionRing R →+* k).toAlgebra
  have : IsScalarTower R (FractionRing R) k :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap h x).symm
  have : Module.Flat R (FractionRing R) := IsLocalization.flat _ (nonZeroDivisors R)
  exact .trans _ (FractionRing R) _

open TensorProduct.AlgebraTensorModule

lemma Lifts.field_inj (r : ι → R) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (inj : Injective f) (e : Exact f g) (hg : Lifts r g)
    (hr : Ideal.span (Set.range r) = RingHom.ker (algebraMap R k)) :
    Injective (f.baseChange k) := by
  let P := R ⧸ RingHom.ker (algebraMap R k)
  let := (algebraMap R k).kerLift.toAlgebra
  have : IsScalarTower R P k := .of_algebraMap_eq fun _ => rfl
  have : (RingHom.ker (algebraMap R k)).IsPrime := RingHom.ker_isPrime _
  have : Module.Flat P k := flat_field (algebraMap R k).kerLift_injective
  have i : Injective ((f.baseChange P).baseChange k) :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (mod_inj _ f (smul_reflect r f g inj e hg _ hr))
  rw [LinearMap.baseChange_baseChange] at i
  intro x y
  obtain ⟨x,rfl⟩ := (cancelBaseChange R P k _ _).surjective x
  obtain ⟨y,rfl⟩ := (cancelBaseChange R P k _ _).surjective y
  intro h
  exact congrArg _ (i (congrArg (cancelBaseChange R P k _ _).symm h))

lemma Transfer.span (h : Transfer u) : Submodule.span S (Set.range u) = ⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨x,rfl⟩ := h.2 y
  induction x with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | tmul => rw [extend_tmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

lemma tensor_zero_kill [Module.Finite R A] (h : Subsingleton (k ⊗[R] A)) :
    ∃ d : R, algebraMap R k d ≠ 0 ∧ ∀ x : A, d • x = 0 := by
  let p : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R k), RingHom.ker_isPrime _⟩
  have := p.isPrime
  let := (Ideal.ResidueField.lift p.asIdeal (algebraMap R k) le_rfl
    (fun _ h => isUnit_iff_ne_zero.mpr h)).toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField k :=
    .of_algebraMap_eq fun x => (Ideal.ResidueField.lift_algebraMap ..).symm
  have hp : p ∉ Module.support R A := by
    intro e
    have := (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp e
    have := (cancelBaseChange R p.asIdeal.ResidueField k k A).injective.subsingleton
    exact (not_nontrivial_iff_subsingleton.mpr this)
      (nontrivial_of_linearMap_injective_of_flat_right _ _ _ (Algebra.linearMap _ k)
        (algebraMap p.asIdeal.ResidueField k).injective)
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hp
  obtain ⟨d,hd,ne⟩ := hp
  exact ⟨d,ne,Module.mem_annihilator.mp hd⟩

variable {V : Type*} [AddCommGroup V] [Module k V]
variable {a : A →ₛₗ[algebraMap R k] V}

/-- The spanning test in the fiber. -/
lemma Transfer.denominator [Module.Finite R A] (ha : Transfer a)
    {J : Type*} (v : J → A)
    (hv : Submodule.span k (Set.range (a ∘ v)) = ⊤) :
    ∃ d : R, algebraMap R k d ≠ 0 ∧ ∀ x : A, d • x ∈ Submodule.span R (Set.range v) := by
  let N := Submodule.span R (Set.range v)
  let q := N.mkQ.baseChange k
  let e := LinearEquiv.ofBijective _ ha
  have eq (x : k ⊗[R] A) : q x = 0 := by
    suffices ⊤ ≤ LinearMap.ker (q ∘ₗ e.symm.toLinearMap) by
      have : q (e.symm (e x)) = 0 := this (Submodule.mem_top)
      simpa using this
    rw [← hv, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change q (e.symm (a (v i))) = 0
    have h : a (v i) = e (1 ⊗ₜ v i) := (one_smul k _).symm
    have h' : N.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨i,rfl⟩)
    rw [h, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, h', tmul_zero]

  have sq : Surjective q := LinearMap.baseChange_surjective _ N.mkQ_surjective
  have s0 : Subsingleton (k ⊗[R] (A ⧸ N)) := ⟨by
    intro x y
    obtain ⟨_,rfl⟩ := sq x
    obtain ⟨_,rfl⟩ := sq y
    rw [eq,eq]⟩
  obtain ⟨d,hd,h⟩ := tensor_zero_kill s0
  exact ⟨d,hd,fun x => (Submodule.Quotient.mk_eq_zero N).mp (h (N.mkQ x))⟩

lemma Transfer.lift_basis [Module.Finite k V] (ha : Transfer a) :
    ∃ (n : ℕ) (v : Fin n → A) (b : Module.Basis (Fin n) k V), ∀ i, a (v i) = b i := by
  obtain ⟨t,ht,e,li⟩ := exists_linearIndependent k (Set.range a)
  rw [ha.span] at e
  let b := Module.Basis.mk li (by rw [Subtype.range_val, e])
  have := Module.Finite.finite_basis b
  obtain ⟨n,⟨f⟩⟩ := Finite.exists_equiv_fin t
  choose v hv using fun x : t => ht x.2
  exact ⟨n,v ∘ f.symm,b.reindex f,fun i => by simpa [b] using hv (f.symm i)⟩

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
