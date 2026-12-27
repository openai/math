module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Tests
import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Spectral expansion of low-degree tests on cyclic subgroups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Polynomial
open scoped TensorProduct

variable {K : Type} [Field K]

section

variable {W : Type} [AddCommGroup W] [Module K W]

lemma unipotent_eval {p m : ℕ} [Fact p.Prime] [CharP K p] (hm : m ≤ p)
    (N : End K W) (v : W) (hv : (N ^ m) v = 0) (u : W →ₗ[K] K) :
    ∃ P : K[X], P.natDegree ≤ m ∧ ∀ n : ℕ, u (((N+1)^n) v) = P.eval (n : K) := by
  refine ⟨∑ i ∈ Finset.range m, C (u ((N^i) v) * (i.factorial : K)⁻¹) * descPochhammer K i,
    natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i hi
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add, descPochhammer_natDegree]
    exact (Finset.mem_range.mp hi).le
  intro n
  rw [(Commute.one_right N).add_pow, LinearMap.sum_apply, map_sum, eval_finsetSum]
  let f (i : ℕ) := u ((N^i) v) * (n.choose i : K)
  calc
    _ = ∑ i ∈ Finset.range (n+1), f i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [one_pow, mul_one, ← nsmul_eq_mul', LinearMap.smul_apply, map_nsmul]
      exact nsmul_eq_mul' _ _
    _ = ∑ i ∈ Finset.range m, f i := by
      rcases le_total (n+1) m with h|h
      · refine Finset.sum_subset (Finset.range_mono h) (fun i _ hi ↦ ?_)
        replace hi := not_lt.mp (mt Finset.mem_range.mpr hi)
        simp [f,Nat.choose_eq_zero_of_lt hi]
      · symm
        refine Finset.sum_subset (Finset.range_mono h) (fun i _ hi ↦ ?_)
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (mt Finset.mem_range.mpr hi))
        unfold f
        rw [add_comm, pow_add, End.mul_apply, hv, map_zero, map_zero, zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hfac : (i.factorial : K) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff K p, Nat.Prime.dvd_factorial (Fact.out : p.Prime)]
        exact ((Finset.mem_range.mp hi).trans_le hm).not_ge
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc,
        inv_mul_cancel_left₀ hfac]

lemma generalized_eval {p m : ℕ} [Fact p.Prime] [CharP K p] (hm : m ≤ p)
    (T : End K W) (hinj : Function.Injective T) (μ : K) (v : W)
    (hv : v ∈ T.genEigenspace μ (m : ℕ∞)) (hne : v ≠ 0) (u : W →ₗ[K] K) :
    T.HasEigenvalue μ ∧
      ∃ P : K[X], P.natDegree ≤ m ∧ ∀ n : ℕ, u ((T^n) v) = μ^n * P.eval (n : K) := by
  have he : T.HasEigenvalue μ := End.hasEigenvalue_of_hasGenEigenvalue (k := m)
    (fun h ↦ hne (by rw [h] at hv; exact hv))
  have hz : μ ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    exact hx.2 (hinj (by rw [hx.apply_eq_smul, zero_smul, map_zero]))
  let N := μ⁻¹ • (T - μ • 1)
  have hN : (N^m) v = 0 := by
    rw [End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv
    rw [show N^m = _ from smul_pow _ _ _, LinearMap.smul_apply, hv, smul_zero]
  obtain ⟨P,hP,h⟩ := unipotent_eval hm N v hN u
  refine ⟨he,P,hP,fun n ↦ ?_⟩
  have ht : T = μ • (N+1) := by rw [smul_add, smul_inv_smul₀ hz, sub_add_cancel]
  rw [ht, smul_pow, LinearMap.smul_apply, map_smul, h, smul_eq_mul]

end

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Algebra F K]

variable (F V) in
def scalar : Fˣ →* GLV F V where
  toFun := LinearEquiv.smulOfUnit
  map_one' := LinearEquiv.ext fun x ↦ one_smul F x
  map_mul' a b := LinearEquiv.ext fun x ↦ mul_smul (a : F) (b : F) x

lemma scalar_apply (z : Fˣ) (v : V) : scalar F V z v = (z : F) • v := rfl

def eig (g : GLV F V) (μ : K) : Prop :=
  End.HasEigenvalue (g.toLinearMap.baseChange K) μ

variable (K) in
def freq (g : GLV F V) (d : ℕ) : Set (ℕ → K) :=
  {f | ∃ x : Multiset K, (∀ μ ∈ x, eig g μ) ∧ x.card ≤ d ∧
    ∃ P : K[X], P.natDegree ≤ finrank F V * d ∧
      ∀ n, f n = x.prod ^ n * P.eval (n : K)}

open scoped Pointwise in
lemma freq_mul (g : GLV F V) (d e : ℕ) :
    freq K g d * freq K g e ⊆ freq K g (d+e) := by
  rintro _ ⟨_,⟨x,hx,hd,P,hP,h⟩,_,⟨y,hy,he,Q,hQ,h'⟩,rfl⟩
  refine ⟨x+y,fun μ h ↦ (Multiset.mem_add.mp h).elim (hx μ) (hy μ),
    by simpa using add_le_add hd he, P*Q, ?_, ?_⟩
  · exact natDegree_mul_le.trans (by rw [mul_add]; exact add_le_add hP hQ)
  · intro n
    dsimp only
    rw [Pi.mul_apply, h, h', Multiset.prod_add, eval_mul, mul_pow]
    ring

section
variable [FiniteDimensional F V] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

lemma eval_tn (hm : finrank F V ≤ p)
    (g : GLV F V) (u : K ⊗[F] V →ₗ[K] K) (v : K ⊗[F] V) :
    let T : End K _ := g.toLinearMap.baseChange K
    (fun n : ℕ ↦ u ((T ^ n) v))
      ∈ Submodule.span K (freq K g 1) := by
  intro T
  have hi : Function.Injective T := (LinearEquiv.baseChange F K V V g).injective
  have hv : v ∈ ⨆ μ, T.maxGenEigenspace μ := by rw [T.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction (motive := fun x ↦
    (fun n : ℕ ↦ u ((T ^ n) x))
      ∈ Submodule.span K (freq K g 1)) _ hv ?_ ?_ ?_
  · intro μ x hx
    by_cases hz : x = 0
    · simpa only [hz, map_zero] using! (Submodule.span K (freq K g 1)).zero_mem
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, finrank_baseChange] at hx
    obtain ⟨he,P,hP,h⟩ := generalized_eval hm T hi μ x hx hz u
    apply Submodule.subset_span
    exact ⟨{μ}, by simpa [eig] using he, by simp, P, by simpa, fun n ↦ by simp [h]⟩
  · simpa only [map_zero] using! (Submodule.span K (freq K g 1)).zero_mem
  · intro x y ih jh
    simp only [map_add]
    exact Submodule.add_mem _ ih jh

variable (K) in
lemma expand (hm : finrank F V ≤ p) (g : GLV F V)
    {d : ℕ} {f : GLV F V → F} (hf : Low d f) :
    (fun n : ℕ ↦ algebraMap F K (f (g ^ n)))
      ∈ Submodule.span K (freq K g d) := by
  induction hf with
  | const c =>
      apply Submodule.subset_span
      exact ⟨0, by simp, by simp, C (algebraMap F K c), by simp, by simp⟩
  | add _ _ ih jh =>
      simp only [map_add]
      exact Submodule.add_mem _ ih jh
  | mul _ _ ih jh =>
      have h := Submodule.mul_mem_mul ih jh
      rw [Submodule.span_mul_span] at h
      simp only [map_mul]
      exact Submodule.span_mono (freq_mul _ _ _) h
  | mono _ h ih =>
      refine Submodule.span_mono ?_ ih
      rintro _ ⟨x,hx,hd,P,hP,h⟩
      exact ⟨x,hx,hd.trans ‹_›,P,hP.trans (by gcongr),h⟩
  | entry u v =>
      have h := eval_tn hm g
        (LinearMap.liftBaseChange K ((Algebra.linearMap F K).comp u))
        ((1 : K) ⊗ₜ[F] v)
      dsimp only at h
      simp only [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul,
        LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply] at h
      simpa only [LinearEquiv.coe_pow, End.coe_pow] using! h

end

lemma interpolate_geo (weight : K → K) :
    ∃ L : (ℕ → K) →ₗ[K] K, ∀ t, L (fun n ↦ t^n) = weight t := by
  let v (t : K) (n : ℕ) := t^n
  let i (t : K) : Multiplicative ℕ →* K :=
    { toFun := fun n ↦ t^n.toAdd, map_one' := pow_zero _, map_mul' := fun _ _ ↦ pow_add .. }
  have inj : Function.Injective i := by
    intro t t' h
    have : t^1 = t'^1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    simpa
  have hi : LinearIndependent K v :=
    (linearIndependent_monoidHom _ K).comp i inj
  obtain ⟨L,h⟩ := ((Finsupp.linearCombination K weight).comp hi.repr).exists_extend
  refine ⟨L,fun t ↦ ?_⟩
  have ht := DFunLike.congr_fun h ⟨v t,Submodule.subset_span ⟨t,rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hi.repr_eq_single t _ rfl, Finsupp.linearCombination_single, one_smul] at ht
  exact ht

variable {B : ℕ}

def scalars (Γ : Subgroup (GLV F V)) : Subgroup Fˣ :=
  Γ.comap (scalar F V)

lemma scalars_index_le [Finite (GLV F V)] {Γ : Subgroup (GLV F V)} {C : ℕ}
    (hs : ∀ z, scalar F V z ∈ hull B (Γ : Set (GLV F V)))
    (h : (hull B (Γ : Set (GLV F V))).ncard ≤ C * Nat.card Γ) :
    (scalars Γ).index ≤ C := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := Γ))
  apply le_trans _ h
  rw [Subgroup.index, ← Nat.card_prod, ← Nat.card_coe_set_eq]
  have hm (z : Fˣ) (g : Γ) : scalar F V z * g ∈ hull B (Γ : Set (GLV F V)) :=
    fun f hf hz ↦ hs z _ (hf.right g) fun x hx ↦ hz _ (Γ.mul_mem hx g.property)
  refine Nat.card_le_card_of_injective (fun p ↦ ⟨_,hm p.1.out p.2⟩) ?_
  rintro ⟨x,g⟩ ⟨y,g'⟩ he
  have eq : scalar F V x.out * g = scalar F V y.out * g' := congrArg Subtype.val he
  obtain rfl : x = y := by
    apply (QuotientGroup.out_eq' x).symm.trans
    refine Eq.trans (QuotientGroup.eq.mpr ?_) (QuotientGroup.out_eq' y)
    change scalar F V _ ∈ Γ
    rw [map_mul, map_inv, show (scalar F V x.out)⁻¹ * scalar F V y.out = (g : GLV F V) * g'.val⁻¹ by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← eq, inv_mul_cancel_left]]
    exact Γ.mul_mem g.property (Γ.inv_mem g'.property)
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
