module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pushout
public import Mathlib.RingTheory.Finiteness.Defs

import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import OAI.AlgebraicGeometry.Langlands.FiniteModel
import OAI.ArithmeticGeometry.Langlands.NA.Improve
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Finiteness criterion by small generators
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open ArithmeticGeometry.Langlands

open TateAlg Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable {σ : Type} [Finite σ] {x : σ → B} {f : A →ₐ[K] B}

private lemma exists_small_tail (q : TateAlg σ A →ₐ[K] B)
    (h : ∀ (y : Berk B) i, y (q (X i)) < 1) (r : ℝ) (hr : 0 < r) :
    ∃ s : Finset (σ →₀ ℕ), ∀ d ∉ s, ∀ a : A, ‖q (monomial d a)‖ ≤ r * ‖a‖ := by
  obtain ⟨C,hC⟩ := bound q
  let δ := r / max C 1
  have hm : 0 < max C 1 := lt_max_of_lt_right zero_lt_one
  have hδ := div_pos hr hm
  have hp (i : σ) := (isTopologicallyNilpotent_iff K (q (X i))).mpr (fun y => h y i)
  choose n hn using fun i => (hp i).exists_pow_mem_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)
  let F : (∀ i, Fin (n i)) → σ →₀ ℕ := fun v =>
    Finsupp.equivFunOnFinite.symm (fun i => v i)
  refine ⟨(Set.finite_range F).toFinset, fun d hd a => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, n i ≤ d i := by
    by_contra! he
    rw [Set.Finite.mem_toFinset] at hd
    exact hd ⟨fun i => ⟨d i,he i⟩, by ext; simp [F]⟩
  obtain ⟨d',rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
  have he : monomial (Finsupp.single i (n i) + d') a = X i ^ n i * monomial d' a := by
    rw [X_pow_eq_monomial, ← ofPoly_monomial, ← ofPoly_monomial, ← ofPoly_monomial,
      ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [he, map_mul, map_pow]
  have hx : ‖q (X i)^n i‖ < δ := by simpa [δ] using hn i
  refine (norm_mul_le ..).trans ((mul_le_mul hx.le (hC _) (norm_nonneg _) hδ.le).trans ?_)
  rw [norm_monomial, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_max_left C 1) hδ.le).trans_eq
      (div_mul_cancel₀ r hm.ne')) (norm_nonneg _)


/-- The innerness criterion in relative presentation form. -/
lemma Generates.finite (hg : Generates f x)
    (h : ∀ (y : Berk B) i, y (x i) < 1) : f.Finite := by
  classical
  obtain ⟨q,qs,qf,qx⟩ := hg
  let l : TateAlg σ A →L[K] B := ⟨q.toLinearMap, continuous q⟩
  obtain ⟨C,hC,hs⟩ := l.exists_preimage_norm_le qs
  let r := (1/2) / C
  have hr : 0 < r := div_pos (by norm_num) hC
  obtain ⟨s,ht⟩ := exists_small_tail q (by simpa [qx]) r hr
  let := f.toAlgebra
  have : ContinuousSMul A B := by
    constructor
    simp only [Algebra.smul_def]
    exact ((continuous f).comp continuous_fst).mul continuous_snd
  let g : TateAlg σ A →ₐ[A] B := { q with commutes' := qf }
  let p : (s → A) →ₗ[A] B :=
    { toFun := fun v => ∑ d : s, g (monomial d (v d))
      map_add' := by simp [Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, -smul_eq_mul] }
  have : IsUltrametricDist (s → A) := ultra_pi
  change Module.Finite A B
  refine Module.Finite.of_surjective p fun y => ?_
  refine (NA.exists_preimage_of_approx p p.continuous_on_pi
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) hC.le ?_ y).imp (fun _ h => h.2)
  intro b
  obtain ⟨z,hz,hb⟩ := hs b
  let v (d : s) := coeff d z
  refine ⟨v, le_trans ?_ hb, ?_⟩
  · rw [← dist_zero_right, dist_pi_le_iff (norm_nonneg _)]
    intro d
    simpa [v] using z.norm_coeff_le d
  let F d := q (monomial d (coeff d z))
  have hz' : HasSum F b := hz ▸ ((hasSum_monomial z).map q (continuous q))
  have he : p v = ∑ d ∈ s, F d := s.sum_attach F
  rw [he]
  apply le_of_tendsto (hz'.sub_const _).norm
  filter_upwards [eventually_ge_atTop s] with t ht'
  rw [← Finset.sum_sdiff_eq_sub ht']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro d hd
  refine (ht d (Finset.mem_sdiff.mp hd).2 _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_coeff_le ..).trans hb) hr.le).trans ?_
  unfold r
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']


open Set

variable {D : Type} [NormedCommRing D] [NormedAlgebra K D] [IsUltrametricDist D]
  [CompleteSpace D] [Affinoid K D]

lemma Generates.finite_over (hg : Generates f x)
    {g : A →ₐ[K] C} {U : Set (Berk A)} (hm : ∀ z, Berk.map g z ∈ U)
    (h : ∀ y : Berk B, Berk.map f y ∈ U → ∀ i, y (x i) < 1)
    {i : B →ₐ[K] D} {j : C →ₐ[K] D} (hp : IsPushout f g i j) :
    j.Finite :=
  (hp.base_change_gen hg).finite fun y => h (Berk.map i y) (by rw [hp.map_eq]; exact hm _)

end OAI.AlgebraicGeometry.Langlands.Affinoid

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

open Set

lemma exists_nhds_of_fiber (f : A →ₐ[K] B) {S : Set (Berk A)} {V : Set (Berk B)} (h : IsOpen V)
    (hs : map f ⁻¹' S ⊆ V) :
    ∃ U, IsOpen U ∧ S ⊆ U ∧ map f ⁻¹' U ⊆ V := by
  refine ⟨(map f '' Vᶜ)ᶜ,
    (h.isClosed_compl.isCompact.image (continuous_map f)).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro _ hx ⟨y,hy,rfl⟩
    exact hy (hs hx)
  · intro y hy
    by_contra hn
    exact hy ⟨y,hn,rfl⟩

end OAI.AlgebraicGeometry.Langlands.Berk
