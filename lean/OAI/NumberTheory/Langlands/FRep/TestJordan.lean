module

public import OAI.NumberTheory.Langlands.FRep.Test
public import OAI.NumberTheory.Langlands.TraceSpectra
import Mathlib.LinearAlgebra.Eigenspace.Zero
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Polynomial tests determine algebraic Jordan data
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Polynomial Module

variable {k : Type} [Field k] {G : Type*} [Group G] (V : FRep k G) (g : G)

theorem nullity_add_testRank (x : k) (n : ℕ) :
    Jordan.nullity (V.ρ g) x n + V.testRank g ((X - C x) ^ n) = V.dim := by
  rw [Jordan.nullity, testRank, map_pow, map_sub, aeval_X, aeval_C]
  rw [End.genEigenspace_nat, Algebra.algebraMap_eq_smul_one, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem count_add_testRank [DecidableEq k] (x : k) {n : ℕ} (hn : V.dim ≤ n) :
    (V.roots g).count x + V.testRank g ((X - C x) ^ n) = V.dim := by
  have h := V.nullity_add_testRank g x n
  rw [Jordan.nullity, End.genEigenspace_eq_genEigenspace_finrank_of_le _ _ hn,
    ← End.maxGenEigenspace_eq_genEigenspace_finrank, LinearMap.finrank_maxGenEigenspace_eq] at h
  rw [roots, count_roots]
  exact h

variable {l : Type} [Field l]

theorem sameJordan_of_testRank [IsAlgClosed k] [IsAlgClosed l]
    {H : Type*} [Group H] (W : FRep l H) (h : H)
    (ι : AlgClosure ℚ →+* k) (σ : AlgClosure ℚ →+* l)
    (halg : ∀ x ∈ V.roots g, x ∈ Set.range ι)
    (ht : ∀ p : Polynomial (AlgClosure ℚ),
      V.testRank g (p.map ι) = W.testRank h (p.map σ)) :
    SameJordan ι σ (V.ρ g) (W.ρ h) := by
  classical
  have hd : V.dim = W.dim := by simpa only [Polynomial.map_one, testRank_one] using ht 1
  have e x (n : ℕ) : V.testRank g ((X - C (ι x)) ^ n) = W.testRank h ((X - C (σ x)) ^ n) := by
    specialize ht ((X - C x) ^ n)
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, Polynomial.map_pow,
      Polynomial.map_sub, map_X, map_C] at ht
    exact ht
  constructor
  · let u := (V.roots g).map (Function.invFun ι)
    have hu : u.map ι = V.roots g := by
      dsimp [u]
      rw [Multiset.map_map]
      simpa only [Multiset.map_id] using
        (Multiset.map_congr rfl (show ∀ x ∈ V.roots g, (ι ∘ Function.invFun ι) x = id x from
          fun _ hx => Function.invFun_eq (halg _ hx)))
    refine ⟨u, hu, ?_⟩
    change u.map σ = W.roots h
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun y => ?_) ?_
    · by_cases hy : y ∈ u.map σ
      · obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy
        rw [Multiset.count_map_eq_count' σ _ σ.injective,
          ← Multiset.count_map_eq_count' ι _ ι.injective, hu]
        exact le_of_eq (add_right_cancel (by
          rw [V.count_add_testRank _ _ hd.le, e, W.count_add_testRank _ _ le_rfl, hd]))
      · rw [Multiset.count_eq_zero.mpr hy]
        exact Nat.zero_le _
    · simp only [u, card_roots, Multiset.card_map, hd]
      exact le_rfl
  · intro x n
    apply add_right_cancel (b := V.testRank g ((X - C (ι x)) ^ n))
    rw [nullity_add_testRank, e, nullity_add_testRank, hd]


open Filter

@[expose] public noncomputable def testRead (w : ℕ × Finset (AlgClosure ℚ)) :
    (Polynomial (AlgClosure ℚ) → ℚ) →ₗ[ℚ] AlgClosure ℚ where
  toFun f := ∑ x ∈ w.2, ((f 1 : AlgClosure ℚ) - f ((X - C x) ^ w.1)) * x
  map_add' := by
    intro f f'
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.add_apply, Rat.cast_add]
    ring
  map_smul' a f := by
    rw [RingHom.id_apply, Rat.smul_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
    ring

open Classical in
theorem eventually_testRead [IsAlgClosed k] [CharZero k]
    (ι : AlgClosure ℚ →+* k) (halg : ∀ x ∈ V.roots g, x ∈ Set.range ι) :
    ∀ᶠ w in atTop, ι (testRead w (fun p => V.testRank g (p.map ι))) = V.char g := by
  filter_upwards [eventually_ge_atTop (V.dim,
    (V.roots g).toFinset.image (Function.invFun ι))] with w hw
  have hs : (V.roots g).toFinset ⊆ w.2.image ι := fun x hx =>
    Finset.mem_image.mpr ⟨_, hw.2 (Finset.mem_image_of_mem _ hx),
      Function.invFun_eq (halg _ (Multiset.mem_toFinset.mp hx))⟩
  rw [← V.sum_roots g, Finset.sum_multiset_count_of_subset _ _ hs,
    Finset.sum_image ι.injective.injOn]
  simp only [testRead, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul, map_sub, map_ratCast, map_ratCast, Polynomial.map_one,
    testRank_one, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, nsmul_eq_mul,
    ← V.count_add_testRank g (ι x) hw.1]
  simp only [Nat.cast_add, Rat.cast_add, Rat.cast_natCast, add_sub_cancel_right]

open Classical in
theorem eventually_testRead_dot [IsAlgClosed k] [CharZero k]
    (ι : AlgClosure ℚ →+* k)
    {I : Type*} [Fintype I] (V : I → FRep k G)
    (halg : ∀ i x, x ∈ (V i).roots g → x ∈ Set.range ι)
    (a : I → ℚ) (f : Polynomial (AlgClosure ℚ) → ℚ)
    (hf : ∀ p, f p = (fun i => ((V i).testRank g (p.map ι) : ℚ)) ⬝ᵥ a) :
    ∀ᶠ w in atTop, ι (testRead w f) = ∑ i, (a i : k) * (V i).char g := by
  filter_upwards [eventually_all.mpr (fun i => (V i).eventually_testRead g ι (halg i))]
    with w hw
  have : f = ∑ i, a i • fun p => ((V i).testRank g (p.map ι) : ℚ) := by
    funext p
    rw [hf, dotProduct_comm, Finset.sum_apply]
    rfl
  rw [this, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Rat.smul_def, map_mul, map_ratCast, hw]

end OAI.NumberTheory.Langlands.FRep
