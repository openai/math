module

public import OAI.NumberTheory.Langlands.FRep.BaseChange

/-!
# Extracting coefficients in an algebraic tensor product
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open Filter Module
open scoped TensorProduct

variable {E V W : Type} [Field E]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

/-- Contract a tensor against a linear functional on the first factor. -/
def contract (r : V →ₗ[E] E) : V ⊗[E] W →ₗ[E] W :=
  (TensorProduct.lid E W).toLinearMap ∘ₗ r.rTensor W

@[simp] lemma contract_tmul (r : V →ₗ[E] E) (x : V) (y : W) :
    contract r (x ⊗ₜ[E] y) = r x • y := rfl

variable {ι : Type} (b : Basis ι E V)

/-- Reconstruction in any sufficiently large finite window. -/
lemma eventually_sum_coord (x : V) :
    ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, b.coord i x • b i = x := by
  filter_upwards [eventually_ge_atTop (b.repr x).support] with s hs
  refine Eq.trans (Finset.sum_subset hs ?_).symm (b.linearCombination_repr x)
  intro i _ hi
  have : b.coord i x = 0 := Finsupp.notMem_support_iff.mp hi
  rw [this, zero_smul]

lemma eventually_contract_repr (z : V ⊗[E] W) :
    ∀ᶠ s : Finset ι in atTop, ∑ i ∈ s, b i ⊗ₜ[E] contract (b.coord i) z = z := by
  induction z using TensorProduct.inductionOn with
  | add z z' ih ih' =>
    filter_upwards [ih, ih'] with s hs hs'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, hs']
  | tmul x y =>
    filter_upwards [eventually_sum_coord b x] with s hs
    simp_rw [contract_tmul, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, hs]

lemma eq_zero_of_contract {z : V ⊗[E] W} (h : ∀ r, contract r z = 0) : z = 0 := by
  obtain ⟨s,hs⟩ := (eventually_contract_repr (Basis.ofVectorSpace E V) z).exists
  simpa [h] using hs.symm

lemma eventually_contract_repr_on (S : Submodule E (V ⊗[E] W)) [FiniteDimensional E S] :
    ∀ᶠ s : Finset ι in atTop, ∀ z ∈ S, ∑ i ∈ s, b i ⊗ₜ[E] contract (b.coord i) z = z := by
  let e := finBasis E S
  filter_upwards [eventually_all.mpr (fun j => eventually_contract_repr b (e j).val)] with s hs
  have eq : (∑ i ∈ s, TensorProduct.mk E V W (b i) ∘ₗ contract (b.coord i)) ∘ₗ S.subtype =
      S.subtype := e.ext (fun j => by simpa [LinearMap.sum_apply] using hs j)
  intro z hz
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun eq ⟨z,hz⟩

lemma mem_baseChange_iff_contract {L : Type} [Field L] [Algebra E L]
    (z : L ⊗[E] W) (m : Submodule E W) :
    z ∈ m.baseChange L ↔ ∀ r, contract r z ∈ m := by
  constructor
  · rintro ⟨w,rfl⟩ r
    induction w using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [map_add, map_add]; exact m.add_mem ih ih'
    | tmul a x => exact m.smul_mem (r a) x.property
  · intro h
    let e := Basis.ofVectorSpace E L
    obtain ⟨s,hs⟩ := (eventually_contract_repr e z).exists
    rw [← hs]
    exact Submodule.sum_mem _ fun i _ =>
      ⟨e i ⊗ₜ[E] (⟨_,h (e.coord i)⟩ : m), rfl⟩

lemma one_tmul_mem_baseChange_iff (L : Type) [Field L] [Algebra E L]
    (x : W) (m : Submodule E W) :
    (1 : L) ⊗ₜ[E] x ∈ m.baseChange L ↔ x ∈ m := by
  rw [mem_baseChange_iff_contract]
  obtain ⟨r, hr⟩ := (Algebra.linearMap E L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E L).injective)
  have h1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  exact ⟨fun h => by simpa [h1] using h r, fun h s => m.smul_mem (s 1) h⟩

section

variable {L G : Type} [Field L] [Algebra E L] [Group G] (X : FRep E G)

/-- Extend a linear functional. -/
def baseChangeCoeff (f : X →ₗ[E] E) : X.baseChange L →ₗ[L] L :=
  ((Algebra.linearMap E L).comp f).liftBaseChange L

@[simp] lemma baseChangeCoeff_tmul (f : X →ₗ[E] E) (a : L) (x : X) :
    X.baseChangeCoeff f (a ⊗ₜ[E] x) = f x • a := by
  rw [baseChangeCoeff, LinearMap.liftBaseChange_tmul]
  rw [Algebra.smul_def (f x) a]
  exact mul_comm _ _

lemma contract_coeff (f : X →ₗ[E] E) (r : L →ₗ[E] E) (z : L ⊗[E] X) :
    f (contract r z) = r (X.baseChangeCoeff f z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ih ih' => simp only [map_add, ih, ih']
  | tmul a x => rw [contract_tmul, map_smul, baseChangeCoeff_tmul, map_smul]; exact mul_comm _ _

lemma contract_intertwines (r : L →ₗ[E] E) (g : G) (z : L ⊗[E] X) :
    contract r ((X.baseChange L).ρ g z) = X.ρ g (contract r z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ih ih' => simp only [map_add, ih, ih']
  | tmul a x => rw [contract_tmul, map_smul]; rfl

lemma sum_baseChangeCoeff {j : Type} [Fintype j] (e : Basis j E X) (z : L ⊗[E] X) :
    ∑ i, X.baseChangeCoeff (e.coord i) z ⊗ₜ[E] e i = z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ ih ih' => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ih, ih']
  | tmul a x =>
    simp_rw [baseChangeCoeff_tmul, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum]
    exact congrArg (fun x => a ⊗ₜ[E] x) (e.sum_repr x)

end

end OAI.NumberTheory.Langlands.FRep
