module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Int.LeastGreatest

/-!
# Bases fitted to a filtration

For a finite-dimensional subspace in an exhaustive separated filtered space
there is a basis simultaneously adapted to all the filtration steps. Their
dimensions determine the multiset of (negative) degrees of the basis vectors.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.LinearAlgebra.Langlands

open Module

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (F : ℤ → Submodule k V) {D : Submodule k V} {ι : Type}

/-- Basis fitted to F, with degrees `d`. -/
structure Fitted (b : Basis ι k D) (d : ι → ℤ) : Prop where
  mem : ∀ i, (b i : V) ∈ F (d i)
  vanishing : ∀ {n : ℤ} (x : D), (x : V) ∈ F n → ∀ i, d i < n → b.repr x i = 0

namespace Fitted

variable [Fintype ι]

section Existence

variable {F} (ha : Antitone F) (he : ∀ x : V, ∃ n, x ∈ F n)
    (hs : ∀ x : V, (∀ n, x ∈ F n) → x = 0)

include ha hs in
theorem bounded (D : Submodule k V) [FiniteDimensional k D] : ∃ n, D ⊓ F n = ⊥ := by
  let f n := finrank k ↥(D ⊓ F n)
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, f n ≤ f m := by
    classical
    have h : ∃ d, ∃ n, f n = d := ⟨_, 0, rfl⟩
    obtain ⟨n, hn⟩ := Nat.find_spec h
    exact ⟨n, fun m => hn.trans_le (Nat.find_min' h ⟨m, rfl⟩)⟩
  have : FiniteDimensional k ↥(D ⊓ F n) := Submodule.finiteDimensional_of_le inf_le_left
  refine ⟨n, bot_unique fun x hx => (Submodule.mem_bot k).mpr (hs x fun m => ?_)⟩
  have eq := Submodule.eq_of_le_of_finrank_le (inf_le_inf_left D (ha (le_max_left n m))) (hn _)
  rw [← eq] at hx
  exact ha (le_max_right _ _) hx.2

include ha he hs in
theorem exists_basis (b₀ : Basis ι k D) :
    ∃ (b : Basis ι k D) (d : ι → ℤ), Fitted F b d := by
  classical
  let P (s : ℤ) := ∃ (b : Basis ι k D) (d : ι → ℤ), (∀ i, (b i : V) ∈ F (d i)) ∧ ∑ i, d i = s
  have h0 : ∃ s, P s := by
    choose d hd using fun i => he (b₀ i)
    exact ⟨_, b₀, d, hd, rfl⟩
  have h1 : ∃ B, ∀ s, P s → s ≤ B := by
    have : FiniteDimensional k D := FiniteDimensional.of_injective b₀.equivFun.toLinearMap b₀.equivFun.injective
    obtain ⟨n, hn⟩ := bounded ha hs D
    refine ⟨∑ _ : ι, n, ?_⟩
    rintro s ⟨b, d, h, rfl⟩
    refine Finset.sum_le_sum fun i _ => le_of_not_gt fun hn' => b.ne_zero i (Subtype.ext ?_)
    have hm : (b i : V) ∈ D ⊓ F n := ⟨(b i).prop, ha hn'.le (h i)⟩
    rw [hn] at hm
    exact (Submodule.mem_bot _).mp hm
  obtain ⟨_, ⟨b, d, hd, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd h1 h0
  refine ⟨b, d, hd, fun {n} x hx i hi => ?_⟩
  by_contra hne
  have hu : IsUnit (b.det (Function.update (⇑b) i x)) := by
    rw [Basis.det_apply, Basis.toMatrix_update, Basis.toMatrix_self]
    have := Matrix.det_updateCol_sum (1 : Matrix ι ι k) i (b.repr x)
    simp [Matrix.one_apply] at this
    rw [this]
    exact isUnit_iff_ne_zero.mpr hne
  rw [← b.is_basis_iff_det] at hu
  let b' := Basis.mk hu.1 hu.2.ge
  let d' := Function.update d i n
  have hb' : ⇑b' = Function.update (⇑b) i x := Basis.coe_mk ..
  have hlt : ∑ j, d j < ∑ j, d' j := by
    refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, by simpa [d']⟩
    intro j _
    by_cases h : j = i
    · subst j; simpa [d'] using hi.le
    · simp [d', h]
  refine hlt.not_ge (hmax _ ⟨b', d', fun j => ?_, rfl⟩)
  rw [hb']
  by_cases h : j = i
  · subst j; simpa [d'] using hx
  · simpa [d', h] using hd j

end Existence

variable {F} {b : Basis ι k D} {d : ι → ℤ}

theorem dim (h : Fitted F b d) (ha : Antitone F) (n : ℤ) :
    finrank k ↥(D ⊓ F n) = (Finset.univ.filter (fun i => n ≤ d i)).card := by
  let I := {i // n ≤ d i}
  let u := Submodule.inclusion (show D ⊓ F n ≤ D from inf_le_left)
  let f : ↥(D ⊓ F n) →ₗ[k] (I → k) :=
    LinearMap.pi fun i => (b.coord i).comp u
  have hi : Function.Injective f := by
    intro x y e
    refine Subtype.ext (congrArg (fun z : D => (z : V)) (show u x = u y from b.repr.injective ?_))
    ext i
    by_cases hi : n ≤ d i
    · exact congrFun e ⟨i, hi⟩
    · rw [h.vanishing _ x.prop.2 i (not_le.mp hi), h.vanishing _ y.prop.2 i (not_le.mp hi)]
  have hs : Function.Surjective f := by
    intro v
    let w (i) := if hi : n ≤ d i then v ⟨i, hi⟩ else 0
    let x := b.equivFun.symm w
    have hx : (x : V) ∈ F n := by
      unfold x
      rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : n ≤ d i
      · exact (F n).smul_mem _ (ha hi (h.mem i))
      · simp [w, hi]
    refine ⟨⟨x, x.prop, hx⟩, funext fun i => ?_⟩
    change b.repr x i = _
    rw [← Basis.equivFun_apply, show b.equivFun x = w from b.equivFun.apply_symm_apply _]
    exact dite_eq_left i.prop
  rw [(LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq, finrank_fintype_fun_eq_card]
  exact Fintype.card_subtype _

private theorem finsum_count (s : Multiset ℤ) :
    ∑ᶠ a, Multiset.replicate (s.count a) a = s := by
  rw [finsum_eq_sum_of_support_subset _ (s := s.toFinset)]
  · ext a
    have h : ∀ t : Finset ℤ, Multiset.count a (∑ x ∈ t, Multiset.replicate (s.count x) x) =
        ∑ x ∈ t, (if x = a then s.count x else 0) :=
      fun _ => Multiset.count_sum.trans (by simp only [Multiset.count_replicate]; rfl)
    rw [h, Finset.sum_ite_eq']
    split
    · rfl
    · rename_i ha
      simp only [Multiset.mem_toFinset] at ha
      simp [ha]
  · intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra he
    exact hx (by simp [he])

theorem labels (h : Fitted F b d) (ha : Antitone F) :
    ∑ᶠ n, Multiset.replicate
      (finrank k ↥(D ⊓ F (-n)) - finrank k ↥(D ⊓ F (-n + 1))) n =
      Finset.univ.val.map (fun i => -d i) := by
  classical
  let T m := Finset.univ.filter (fun i => m ≤ d i)
  have hc (n : ℤ) : finrank k ↥(D ⊓ F (-n)) - finrank k ↥(D ⊓ F (-n + 1)) =
      Multiset.count n (Finset.univ.val.map (fun i => -d i)) := by
    rw [dim h ha, dim h ha, Multiset.count_map]
    have hsub : T (-n + 1) ⊆ T (-n) := by
      intro i
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hes : T (-n) \ T (-n + 1) = Finset.univ.filter (fun i => n = -d i) := by
      ext i
      simp only [T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [← Finset.card_sdiff_of_subset hsub, hes]
    rfl
  simp_rw [hc]
  exact finsum_count _

end Fitted

end OAI.LinearAlgebra.Langlands
