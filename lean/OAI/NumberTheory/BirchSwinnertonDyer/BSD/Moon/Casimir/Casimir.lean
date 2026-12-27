module

public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Building a separability idempotent

Goal: finite projective, étale algebra C with known fibers,
via a possibly non-flat integral extension B. Criterion below.
The two essential ingredients:

* First separate the evaluations to B pairwise mod each ideal.
  Integrality then gives a diagonal tensor t in C⊗C, vanishing
  off-diagonal with product 1.
* Evaluations separate elements jointly, and their sum ("trace")
  lands back in base R. This yields duality: trace contraction of t
  gives a dual basis, hence C finite projective. It also lets us test
  tensor equations by double evaluations: t is then dual to product
  for trace form, in particular a separability idempotent.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open TensorProduct

variable {R C B S : Type} [CommRing R] [CommRing C] [CommRing B]
  [Algebra R C] [Algebra R B]

namespace Casimir

variable (e : S → C →ₐ[R] B)

private def eval (i j : S) : C ⊗[R] C →ₐ[R] B :=
  Algebra.TensorProduct.lift (e i) (e j) (fun _ _ => Commute.all ..)

@[simp]
private theorem eval_tmul (i j : S) (a b : C) :
    eval e i j (a ⊗ₜ[R] b) = e i a * e j b :=
  Algebra.TensorProduct.lift_tmul ..

local notation "μ" => Algebra.TensorProduct.lmul' R (S := C)

private theorem eval_self (i : S) (t : C ⊗[R] C) :
    eval e i i t = e i (μ t) := by
  induction t <;> simp_all

section
variable [Algebra.IsIntegral R B]
  (sep : ∀ i j (I : Ideal B), I ≠ ⊤ → (∀ c, e i c - e j c ∈ I) → i = j)
include sep

private theorem apart (i j : S) (ne : i ≠ j) :
    ∃ t, μ t = 1 ∧ eval e i j t = 0 := by
  have top : RingHom.ker (eval e i j) ⊔ RingHom.ker μ = ⊤ := by
    by_contra bad
    obtain ⟨m, _, lt⟩ := Ideal.exists_le_maximal _ bad
    obtain ⟨lt', lt⟩ := sup_le_iff.mp lt
    let := (eval e i j).toRingHom.toAlgebra
    have : IsScalarTower R (C ⊗[R] C) B :=
      .of_algebraMap_eq fun r => ((eval e i j).commutes r).symm
    have : Algebra.IsIntegral (C ⊗[R] C) B := .tower_top R
    obtain ⟨I, -, hI, he⟩ := m.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B) lt'
    refine ne (sep i j I hI.ne_top fun c => ?_)
    have : eval e i j (c ⊗ₜ[R] 1 - 1 ⊗ₜ[R] c) ∈ I := by
      change _ ∈ I.under (C ⊗[R] C)
      rw [he]
      apply lt
      simp
    simpa using this
  obtain ⟨t, ht, a, ha, eq⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp top)
  exact ⟨t, by simpa [RingHom.mem_ker.mp ha] using congrArg μ eq, ht⟩

private theorem diagonal [Finite S] [DecidableEq S] :
    ∃ t, μ t = 1 ∧ ∀ i j, eval e i j t = if i = j then 1 else 0 := by
  let X := {p : S × S // p.1 ≠ p.2}
  let := Fintype.ofFinite X
  choose t m h using fun p : X => apart e sep _ _ p.property
  have mt : μ (∏ p, t p) = 1 := by simp [m]
  refine ⟨_, mt, fun i j => ?_⟩
  split
  · subst j; rw [eval_self, mt, map_one]
  · rename_i ne
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ _) (h ⟨⟨i,j⟩, ne⟩)

end

section
variable (tr : C →ₗ[R] R)

private def contract : C ⊗[R] C →ₗ[R] C :=
  lift (((LinearMap.lsmul R C).comp tr).flip)

@[simp]
private theorem contract_tmul (a b : C) : contract tr (a ⊗ₜ[R] b) = tr b • a := lift.tmul a b

variable [Fintype S] (trace : ∀ c, algebraMap R B (tr c) = ∑ i, e i c)

include trace in
private theorem contract_map {D : Type} [CommRing D] [Algebra R D]
    (u : B →ₐ[R] D) (g : C →ₐ[R] D) (z : C ⊗[R] C) :
    g (contract tr z) =
      ∑ i, Algebra.TensorProduct.lift g (u.comp (e i)) (fun _ _ => Commute.all ..) z := by
  induction z with
  | add _ _ ha hb => simp [ha,hb, Finset.sum_add_distrib]
  | tmul a b =>
    rw [contract_tmul, map_smul, Algebra.smul_def, mul_comm, ← u.commutes, trace]
    simp [Finset.mul_sum]

include trace in
private theorem contract_eval (i : S) (z : C ⊗[R] C) :
    e i (contract tr z) = ∑ j, eval e i j z :=
  contract_map e tr trace (AlgHom.id _ _) _ _

variable (ext : ∀ a b, (∀ i, e i a = e i b) → a = b) [DecidableEq S]
  (t : C ⊗[R] C) (diag : ∀ i j, eval e i j t = if i = j then 1 else 0)

include trace ext diag

private theorem contract_id (c : C) : contract tr (t * (1 ⊗ₜ[R] c)) = c := by
  apply ext
  intro i
  rw [contract_eval e tr trace]
  simp [diag]

private theorem dual :
    ∃ (N : Type) (_ : Fintype N) (a b : N → C), ∀ c, ∑ i, tr (b i * c) • a i = c := by
  obtain ⟨s, rfl⟩ := t.exists_finset
  refine ⟨s, inferInstance, fun p => p.val.1, fun p => p.val.2, fun c => ?_⟩
  refine (Finset.sum_coe_sort s (fun i => tr (i.2 * c) • i.1)).trans ?_
  simpa [Finset.sum_mul] using contract_id e tr trace ext _ diag c

private theorem finproj : Module.Finite R C ∧ Module.Projective R C := by
  obtain ⟨N, _, a, b, recon⟩ := dual e tr trace ext t diag
  let f : C →ₗ[R] (N → R) := LinearMap.pi fun i => tr.comp (LinearMap.mulLeft R (b i))
  let g : (N → R) →ₗ[R] C := ∑ i, (LinearMap.proj i).smulRight (a i)
  have gf c : g (f c) = c := by
    rw [show g = _ from rfl, LinearMap.sum_apply]
    exact recon c
  exact ⟨.of_surjective g (fun c => ⟨_, gf c⟩), .of_split f g (LinearMap.ext gf)⟩

private theorem detect (z : C ⊗[R] C) (h : ∀ i j, eval e i j z = 0) : z = 0 := by
  obtain ⟨N, _, a, b, recon⟩ := dual e tr trace ext t diag
  have expand (x : C ⊗[R] C) :
      ∑ i, contract tr ((1 ⊗ₜ[R] b i) * x) ⊗ₜ[R] a i = x := by
    induction x with
    | add _ _ h₁ h₂ => simp [mul_add, add_tmul, Finset.sum_add_distrib, h₁, h₂]
    | tmul a b => simp [smul_tmul, -tmul_smul, ← tmul_sum, recon]
  have vanish c : contract tr ((1 ⊗ₜ[R] c) * z) = 0 := by
    apply ext
    intro i
    rw [contract_eval e tr trace]
    simp [h]
  rw [← expand z]
  simp [vanish]

private theorem casimir (c : C) : (1 ⊗ₜ[R] c - c ⊗ₜ[R] 1) * t = 0 := by
  apply detect e tr trace ext t diag
  intro i j
  by_cases h : i = j <;> simp [diag, h]

private theorem point {D : Type} [CommRing D] [Algebra R D] [IsDomain D]
    (u : B →ₐ[R] D) (g : C →ₐ[R] D) :
    ∃ i, u.comp (e i) = g := by
  have id : contract tr t = 1 := by
    simpa [← Algebra.TensorProduct.one_def] using contract_id e tr trace ext t diag 1
  let r i := Algebra.TensorProduct.lift g (u.comp (e i)) (fun _ _ => Commute.all ..)
  have : ∑ i, r i t ≠ 0 := by
    rw [← contract_map e tr trace, id, map_one]
    exact one_ne_zero
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  refine ⟨i, AlgHom.ext fun c => ?_⟩
  have := congrArg (r i) (casimir e tr trace ext t diag c)
  rw [map_mul, map_zero] at this
  simpa [r, sub_eq_zero] using (mul_eq_zero.mp this).resolve_right h

end

/-- Criteria for a finite étale algebra C split over an integral
extension B: evaluations that separate pairwise in each fiber,
jointly injective, whose sum lands back in R. -/
public theorem criterion [IsNoetherianRing R] [Fintype S] [Algebra.IsIntegral R B]
    (inj : Function.Injective (algebraMap R B))
    (ext : ∀ a b, (∀ i, e i a = e i b) → a = b)
    (sep : ∀ i j (I : Ideal B), I ≠ ⊤ → (∀ c, e i c - e j c ∈ I) → i = j)
    (sum : ∀ c, ∃ r, algebraMap R B r = ∑ i, e i c) :
    Module.Finite R C ∧ Algebra.Etale R C ∧
    ∀ {D : Type} [CommRing D] [IsDomain D]
      (u : B →+* D) (g : C →+* D),
      g.comp (algebraMap R _) = u.comp (algebraMap R _) →
      ∃! i, u.comp (e i).toRingHom = g := by
  classical
  choose f trace using sum
  let tr : C →ₗ[R] R :=
    { toFun := f
      map_add' := fun a b => inj (by simp [trace, Finset.sum_add_distrib])
      map_smul' := fun r c => inj (by simp [trace, Finset.mul_sum, Algebra.smul_def]) }
  obtain ⟨t, m, diag⟩ := diagonal e sep
  obtain ⟨fin, _⟩ := finproj e tr trace ext t diag
  have : Algebra.FinitePresentation R C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallyUnramified R C :=
    Algebra.FormallyUnramified.iff_exists_tensorProduct.mpr ⟨t, casimir e tr trace ext t diag, m⟩
  refine ⟨fin, .of_formallyUnramified_of_flat, ?_⟩
  intro D _ _ u g h
  let := (u.comp (algebraMap R B)).toAlgebra
  obtain ⟨i, hi⟩ := point e tr trace ext t diag (D := D)
    ⟨u, fun _ => rfl⟩ ⟨g, DFunLike.congr_fun h⟩
  have hi' : u.comp (e i).toRingHom = g := congrArg AlgHom.toRingHom hi
  refine ⟨i, hi', fun j hj => sep _ _ _ (RingHom.ker_ne_top u) fun c => ?_⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (hj.trans hi'.symm) c

end Casimir
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
