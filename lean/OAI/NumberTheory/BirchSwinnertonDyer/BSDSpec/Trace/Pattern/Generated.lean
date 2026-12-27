module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Finite topological generation of compact ℓ-adic linear groups

First the congruence layer argument in a normed ring. Then apply to
representations with weakly ℓ-continuous entries, using coordinates
in the finite-dimensional ℚℓ-algebra spanned by images.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open Abelian Filter Function Module
open scoped Classical Topology

variable {G : Type} [Group G] [TopologicalSpace G]
  {ℓ : Nat.Primes}

/-- G is topologically finitely generated modulo N. -/
def FGMod (N : Subgroup G) : Prop :=
  ∃ S : Finset G, ∀ H : Subgroup G, IsClosed (H : Set G) → N ≤ H →
    (S : Set G) ⊆ H → H = ⊤

namespace Generate

variable {R : Type} [NormedRing R] [NormedSpace ℚ_[ℓ] R]
  [IsUltrametricDist R]

open IsUltrametricDist (norm_add_le_max)

private lemma pow_approx (x : R) {c : ℝ} (hx : ‖x - 1‖ ≤ c) (hc : c ≤ 1) (n : ℕ) :
    ‖x^n - 1‖ ≤ c ∧ ‖x^n - 1 - n • (x-1)‖ ≤ c*c := by
  have c0 := (norm_nonneg _).trans hx
  induction n with
  | zero => simp [c0, mul_nonneg c0 c0]
  | succ n ih =>
    have err := (norm_mul_le (x^n - 1) (x-1)).trans
      (mul_le_mul ih.1 hx (norm_nonneg _) c0)
    rw [pow_succ, succ_nsmul]
    constructor
    · rw [show x^n*x - 1 = ((x^n-1) + (x-1)) + (x^n-1)*(x-1) by noncomm_ring]
      exact (norm_add_le_max ..).trans (max_le
        ((norm_add_le_max ..).trans <| max_le ih.1 hx)
        (err.trans <| mul_le_of_le_one_right c0 hc))
    · rw [show x^n*x - 1 - (n • (x-1) + (x-1)) =
        (x^n - 1 - n • (x-1)) + (x^n-1)*(x-1) by noncomm_ring]
      exact (norm_add_le_max ..).trans (max_le ih.2 err)

private def p (ℓ : Nat.Primes) : ℚ_[ℓ] := ℓ.val
private def r (ℓ : Nat.Primes) : ℝ := ‖p ℓ‖
private def Y (ℓ : Nat.Primes) [NormedSpace ℚ_[ℓ] R] (n : ℕ) (x : R) :=
  (p ℓ^n)⁻¹ • (x - 1)

private lemma p0 (ℓ : Nat.Primes) : p ℓ ≠ 0 := Nat.cast_ne_zero.mpr ℓ.prop.ne_zero
private lemma r0 (ℓ : Nat.Primes) : 0 < r ℓ := norm_pos_iff.mpr (p0 ℓ)
private lemma r1 (ℓ : Nat.Primes) : r ℓ < 1 := Padic.norm_p_lt_one

omit [IsUltrametricDist R] in
private lemma unit {x : R} {j : ℕ} :
    ‖Y ℓ j x‖ ≤ 1 ↔ ‖x - 1‖ ≤ r ℓ ^ j := by
  rw [Y, norm_smul, norm_inv, norm_pow, ← r, inv_mul_le_iff₀ (pow_pos (r0 ℓ) _), mul_one]

private lemma step {x : R} {j : ℕ} (hj : 2 ≤ j) (hx : ‖Y ℓ j x‖ ≤ 1) :
    dist (Y ℓ j x) (Y ℓ (j+1) (x^ℓ.val)) ≤ r ℓ := by
  rw [dist_comm, dist_eq_norm, Y, Y, show (p ℓ ^ j)⁻¹ =
    (p ℓ ^ (j+1))⁻¹ * p ℓ by rw [pow_succ]; field_simp [p0]]
  rw [mul_smul, show p ℓ • (x-1) = _ from Nat.cast_smul_eq_nsmul ..,
    ← smul_sub, norm_smul, norm_inv, norm_pow, ← r, inv_mul_le_iff₀ (pow_pos (r0 ℓ) _)]
  refine (pow_approx x (unit.mp hx)
    (pow_le_one₀ (r0 ℓ).le (r1 ℓ).le) _).2.trans ?_
  change _ ≤ r ℓ ^ (j + 1) * _
  rw [← pow_add, ← pow_succ]
  exact pow_le_pow_of_le_one (r0 ℓ).le (r1 ℓ).le (by omega)

omit [NormedSpace ℚ_[ℓ] R] in
private lemma norm_unit {x y : R} (hx : ‖x‖ ≤ 1) (h : dist x y ≤ r ℓ) :
    ‖y‖ ≤ 1 := by
  rw [← dist_zero_left] at hx ⊢
  exact (dist_triangle_max 0 x y).trans (max_le hx (h.trans (r1 ℓ).le))

variable (A : G →* R)

omit [TopologicalSpace G] in
private lemma lift (H : Subgroup G) {g : G} {j : ℕ}
    (hg : g ∈ H) (hj : 2 ≤ j) (hy : ‖Y ℓ j (A g)‖ ≤ 1) (k : ℕ) (hk : j ≤ k) :
    ∃ h ∈ H, dist (Y ℓ j (A g)) (Y ℓ k (A h)) ≤ r ℓ := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨g, hg, (dist_self _).trans_le (r0 ℓ).le⟩
  | succ k hk ih =>
    obtain ⟨h, hh, d⟩ := ih
    refine ⟨h^ℓ.val, H.pow_mem hh _, ?_⟩
    rw [map_pow]
    exact (dist_triangle_max ..).trans (max_le d (step (hj.trans hk) (norm_unit hy d)))

omit [TopologicalSpace G] in
private lemma residual {g h : G} {j : ℕ} (hj : 2 ≤ j)
    (hg : ‖Y ℓ j (A g)‖ ≤ 1) (d : dist (Y ℓ j (A g)) (Y ℓ j (A h)) ≤ r ℓ) :
    ‖A (h⁻¹*g)-1‖ ≤ r ℓ^(j+1) := by
  have hh : ‖A h-1‖ < 1 := (unit.mp (norm_unit hg d)).trans_lt
    (pow_lt_one₀ (r0 ℓ).le (r1 ℓ) (by omega))
  rw [dist_eq_norm, Y, Y, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv,
    norm_pow, ← r, inv_mul_le_iff₀ (pow_pos (r0 ℓ) _), ← pow_succ] at d
  let z := A (h⁻¹*g)-1
  have e : A h * z = A g - A h := by
    rw [show z = _ from rfl, mul_sub, ← map_mul, mul_inv_cancel_left, mul_one]
  by_contra! hb : r ℓ ^ (j+1) < ‖z‖
  apply (lt_irrefl ‖z‖)
  calc
    ‖z‖ = ‖(A g-A h) + -((A h-1)*z)‖ := by rw [← e, sub_mul, one_mul]; congr 1; abel
    _ < ‖z‖ := by
      refine (norm_add_le_max ..).trans_lt (max_lt (d.trans_lt hb) ?_)
      rw [norm_neg]
      exact (norm_mul_le ..).trans_lt
        (mul_lt_of_lt_one_left ((pow_pos (r0 ℓ) _).trans hb) hh)

variable [ProperSpace R] (ℓ)

omit [TopologicalSpace G] in
private lemma layers :
    ∃ N : ℕ, ∃ S : Finset G, ∀ H : Subgroup G, (S : Set G) ⊆ H →
      ∀ j ≥ N, ∀ g, ‖A g - 1‖ ≤ r ℓ ^ j →
        ∃ h ∈ H, ‖A (h⁻¹*g) - 1‖ ≤ r ℓ ^ (j+1) := by
  let s : Set R := {x | ‖x‖ ≤ 1 ∧ ∃ g, ∃ i ≥ 2, x = Y ℓ i (A g)}
  have hs : TotallyBounded s :=
    (isCompact_closedBall (0 : R) 1).totallyBounded.subset
      (fun x hx => Metric.mem_closedBall.mpr (by simpa using hx.1))
  obtain ⟨t, ht, ht', ht''⟩ := Metric.finite_approx_of_totallyBounded hs _ (r0 ℓ)
  let := ht'.fintype
  choose b i hi he using fun x : t => (ht x.prop).2
  refine ⟨max 2 (Finset.univ.sup i), Finset.univ.image b, ?_⟩
  intro H hH j hj g hg
  obtain ⟨x₀, hx₀, hd⟩ := Set.mem_iUnion₂.mp
    (ht'' ⟨unit.mpr hg, g, j, le_trans (le_max_left ..) hj, rfl⟩)
  let x : t := ⟨x₀, hx₀⟩
  obtain ⟨h, hh, d⟩ := lift A H
    (hH (Finset.mem_image_of_mem b (Finset.mem_univ x))) (hi x)
    (by rw [← he]; exact (ht hx₀).1) j
    ((Finset.le_sup (Finset.mem_univ x)).trans <| le_trans (le_max_right ..) hj)
  rw [← he] at d
  exact ⟨h, hh, residual A (le_trans (le_max_left ..) hj) (unit.mpr hg)
    ((dist_triangle_max ..).trans <| max_le (Metric.mem_ball.mp hd).le d)⟩

variable [IsTopologicalGroup G] [CompactSpace G]
include ℓ

private lemma of_cont (hc : Continuous A) : FGMod A.ker := by
  obtain ⟨N, S, hs⟩ := layers ℓ A
  let U (s : G) := {g | ‖A (s⁻¹*g) - 1‖ < r ℓ ^ N}
  have ho (s) : IsOpen (U s) := isOpen_lt (by fun_prop) continuous_const
  have hu (s) : s ∈ U s := by simpa [U, -map_mul] using pow_pos (r0 ℓ) N
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun g _ => Set.mem_iUnion.mpr ⟨g, hu g⟩)
  refine ⟨S ∪ T, fun H hcH hker hH => top_unique fun g _ => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at hH
  obtain ⟨t, ht, ht'⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ g))
  obtain ⟨b, hb, hb'⟩ := hcH.isCompact.exists_isMinOn
    ⟨t, hH.2 ht⟩ (show Continuous (fun h => ‖A (h⁻¹*g)-1‖) by fun_prop).continuousOn
  have hd (j) (hj : N ≤ j) : ‖A (b⁻¹*g)-1‖ ≤ r ℓ ^ j := by
    induction j, hj using Nat.le_induction with
    | base => exact (hb' (hH.2 ht)).trans (le_of_lt ht')
    | succ j hj ih =>
      obtain ⟨h, hh, d⟩ := hs H hH.1 j hj _ ih
      refine (hb' (H.mul_mem hb hh)).trans ?_
      simpa only [mul_inv_rev, mul_assoc]
  have hd' := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (r0 ℓ).le (r1 ℓ))
    (eventually_atTop.mpr ⟨N, hd⟩)
  have hm : b⁻¹*g ∈ H := hker (MonoidHom.mem_ker.mpr (sub_eq_zero.mp (norm_le_zero_iff.mp hd')))
  rw [← mul_inv_cancel_left b g]
  exact H.mul_mem hb hm

end Generate

section

variable [IsTopologicalGroup G] [CompactSpace G]
  {n : Type} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Elementwise

private lemma of_matrix (A : G →* Matrix n n ℚ_[ℓ])
    (hc : Continuous A) : FGMod A.ker := by
  have : IsUltrametricDist (Matrix n n ℚ_[ℓ]) :=
    inferInstanceAs (IsUltrametricDist (n → n → ℚ_[ℓ]))
  have : ProperSpace (Matrix n n ℚ_[ℓ]) :=
    inferInstanceAs (ProperSpace (n → n → ℚ_[ℓ]))
  let : NormedRing (Matrix n n ℚ_[ℓ]) :=
    { (inferInstance : NormedAddCommGroup (Matrix n n ℚ_[ℓ])),
      (inferInstance : Ring (Matrix n n ℚ_[ℓ])) with
      norm_mul_le := by
        intro x y
        have nn : 0 ≤ ‖x‖ * ‖y‖ := by positivity
        refine (Matrix.norm_le_iff nn).mpr fun i j => ?_
        rw [Matrix.mul_apply]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg nn fun k _ => ?_
        exact (norm_mul_le ..).trans (mul_le_mul x.norm_entry_le_entrywise_sup_norm
          y.norm_entry_le_entrywise_sup_norm (norm_nonneg _) (norm_nonneg _)) }
  exact Generate.of_cont ℓ A hc

variable [Algebra ℚ_[ℓ] ℂ]

omit [IsTopologicalGroup G] in
private lemma finite_adjoin (A : G →* Matrix n n ℂ)
    (hw : ∀ i j, Weak ℓ (fun g => A g i j)) :
    Module.Finite ℚ_[ℓ] (Algebra.adjoin ℚ_[ℓ] (Set.range A)) := by
  let S := Algebra.adjoin ℚ_[ℓ] (Set.range A)
  have hS : S.toSubmodule = Submodule.span ℚ_[ℓ] (Set.range A) := by
    unfold S
    rw [Algebra.adjoin_eq_span, show Set.range A = ↑(MonoidHom.mrange A) from rfl,
      Submonoid.closure_eq]
  let U (i j : n) := Submodule.span ℚ_[ℓ] (Set.range (fun g => A g i j))
  have hfin (i j) : Module.Finite ℚ_[ℓ] (U i j) := (hw i j).finite_span
  have hi (i j) : S.toSubmodule ≤ (U i j).comap (Matrix.entryLinearMap _ _ i j) := by
    rw [hS]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span (s := Set.range _) ⟨g, rfl⟩
  let f : S →ₗ[ℚ_[ℓ]] (∀ i j, U i j) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      (Matrix.entryLinearMap _ _ i j).restrict (p := S.toSubmodule) (fun _ h => hi i j h)
  exact Module.Finite.of_injective f fun _ _ e =>
    Subtype.ext <| Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun e i) j)

omit [CompactSpace G] [IsTopologicalGroup G] in
private lemma cont_mat (A : G →* Matrix n n ℂ)
    (hw : ∀ i j, Weak ℓ (fun g => A g i j))
    (f : Matrix n n ℂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) :
    Continuous (fun g => f (A g)) := by
  refine (continuous_finsetSum (s := Finset.univ) fun i _ =>
    continuous_finsetSum (s := Finset.univ) fun j _ =>
      hw i j (f ∘ₗ Matrix.singleLinearMap _ i j)).congr ?_
  intro g
  simp only [LinearMap.comp_apply, ← map_sum]
  exact congrArg f (Matrix.matrix_eq_sum_single (A g)).symm

private lemma of_mat (A : G →* Matrix n n ℂ)
    (hw : ∀ i j, Weak ℓ (fun g => A g i j)) :
    FGMod A.ker ∧ IsClosed (A.ker : Set G) := by
  let S := Algebra.adjoin ℚ_[ℓ] (Set.range A)
  have : Module.Finite ℚ_[ℓ] S := finite_adjoin A hw
  let B := A.codRestrict S (fun g => Algebra.subset_adjoin ⟨g, rfl⟩)
  let b := finBasis ℚ_[ℓ] S
  let e := Algebra.leftMulMatrix b
  let C := e.toMonoidHom.comp B
  have hc : Continuous C := by
    refine continuous_matrix fun i j => ?_
    obtain ⟨f, hf⟩ := LinearMap.exists_extend (p := S.toSubmodule)
      (Matrix.entryLinearMap _ _ i j ∘ₗ e.toLinearMap)
    exact (cont_mat A hw f).congr fun g => DFunLike.congr_fun hf (B g)
  have he : A.ker = C.ker := by
    ext g
    calc
      A g = 1 ↔ B g = 1 := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      _ ↔ e (B g) = 1 := by rw [← map_one e, (Algebra.leftMulMatrix_injective b).eq_iff]
  rw [he]
  exact ⟨of_matrix C hc, isClosed_eq hc continuous_const⟩

lemma fg_ker {V : Rho G} (h : Soft ℓ V) :
    FGMod V.ρ.ker ∧ IsClosed (V.ρ.ker : Set G) := by
  let b := finBasis ℂ V
  let e := LinearMap.toMatrixAlgEquiv b
  let A := e.toMonoidHom.comp V.ρ
  have he : V.ρ.ker = A.ker := by
    ext g
    change V.ρ g = 1 ↔ e (V.ρ g) = 1
    rw [← map_one e, e.injective.eq_iff]
  rw [he]
  apply of_mat (ℓ := ℓ)
  intro i j
  refine (h (b j) (b.coord i)).congr fun g => ?_
  exact (LinearMap.toMatrix_apply ..).symm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
