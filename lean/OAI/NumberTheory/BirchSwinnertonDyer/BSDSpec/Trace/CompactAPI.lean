module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Kit
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple

/-!
# Semisimplicity via compact forms

Main entry point for the compact forms, re-exporting `Kit` (compact forms),
`Listener` (Jordan calculus), [Rep](Rho/Rep.lean) (regular representations) and
`Basic` (regular functions, Zariski closure).

Also proves the tensor product theorem, exported separately in [Tensor](Rho/Semisimple/Tensor.lean).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module

variable {n : Type} [Fintype n] [DecidableEq n] {M U : Subgroup (GL n ℂ)}
variable {G : Type} [Group G] {φ : G →* M} {V : Rho M}

/-! ## Reductivity of Zariski closures and normal subgroups -/

lemma Rho.Regular.semisimple_pull_iff (h : V.Regular) (hd : ZDense M (Set.range φ)) :
    (V.pull φ).Semisimple ↔ V.Semisimple :=
  OrderIso.complementedLattice_iff (α := Subrepresentation (V.pull φ).ρ)
    (β := Subrepresentation V.ρ) {
      toFun P := ⟨P.toSubmodule, fun g _ hv =>
        h.mem_of_zdense_range hd (fun x => P.apply_mem_toSubmodule x hv) g⟩
      invFun P := ⟨P.toSubmodule, fun g _ hv => P.apply_mem_toSubmodule (φ g) hv⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl
    }

lemma isReductive_zcl_range {σ : G →* GL n ℂ} (h : (Rho.ofGL σ).Semisimple) :
    IsReductive (zcl σ.range) :=
  ⟨zclosed_zcl, ((Rho.regular_ofGL _).semisimple_pull_iff (zdense_zfactor σ)).mp h⟩

lemma Rho.Semisimple.isReductive_toGL {A : Rho G} (h : A.Semisimple)
    (b : Basis n ℂ A) : IsReductive (zcl (A.toGL b).range) := by
  obtain ⟨e⟩ := A.iso_toGL b
  exact isReductive_zcl_range (h.congr e)

lemma IsReductive.normal (h : IsReductive M) (hU : U ≤ M)
    (hn : (U.subgroupOf M).Normal) (hc : ZClosed (U : Set (GL n ℂ))) :
    IsReductive U := by
  let e := Subgroup.subgroupOfEquivOfLe hU
  have hd : ZDense U (Set.range e.toMonoidHom) :=
    fun _ _ hc x => hc x (e.surjective x)
  exact ⟨hc, ((Rho.regular_ofGL U).semisimple_pull_iff hd).mp (h.2.normal (U.subgroupOf M))⟩

lemma IsReductive.charKer (h : IsReductive M) {χ : M →* ℂ} (hχ : ⇑χ ∈ reg M) :
    IsReductive (charKer χ) :=
  h.normal (charKer_le _) (by rw [charKer_subgroupOf]; infer_instance) (h.zclosed.charKer hχ)

/-! ## Compactness and unit spectrum -/

namespace Rho

lemma Regular.semisimple_of_compact (h : V.Regular) (hc : IsCompact (M : Set (GL n ℂ))) :
    V.Semisimple := by
  have := isCompact_iff_compactSpace.mp hc
  obtain ⟨e⟩ := V.iso_toGL (finBasis ℂ V)
  exact (semisimple_ofGL_of_compact _ (isCompact_range (h.continuous_toGL _))).congr e.symm

lemma Regular.semisimple (h : V.Regular) (hM : IsReductive M) : V.Semisimple := by
  obtain ⟨U, hU⟩ := hM.exists_maxCompact
  exact (h.semisimple_pull_iff (hM.zdense hU)).mp
    ((h.pull (.inclusion hU.le)).semisimple_of_compact hU.isCompact)

lemma norm_root_of_compact {A : Rho G} [TopologicalSpace G] [CompactSpace G]
    (h : ∀ (v : A) (e : Dual ℂ A), Continuous (fun g => e (A.ρ g v)))
    {x : G} {z : ℂ} (hz : z ∈ A.roots x) : ‖z‖ = 1 := by
  have heig : End.HasEigenvalue (A.ρ x) z :=
    (End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr (Polynomial.isRoot_of_mem_roots hz)
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  obtain ⟨e, he⟩ := Projective.exists_dual_eq_one ℂ hv.2
  let f (g : G) := ‖e (A.ρ g v)‖
  have h1 : f 1 = 1 := by simp [f, he]
  have hf (g) : f (g * x) = ‖z‖ * f g := by
    unfold f
    rw [map_mul, End.mul_apply, End.mem_eigenspace_iff.mp hv.1, map_smul, map_smul,
      norm_smul]
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (show Continuous f from (h v e).norm).continuousOn
  have hfg : 0 < f g := lt_of_lt_of_le (h1.symm ▸ zero_lt_one) (hg (Set.mem_univ 1))
  apply mul_right_cancel₀ hfg.ne'
  rw [one_mul]
  apply le_antisymm
  · rw [← hf]
    exact hg (Set.mem_univ _)
  calc
    f g = ‖z‖ * f (g * x⁻¹) := by rw [← hf, inv_mul_cancel_right]
    _ ≤ ‖z‖ * f g := mul_le_mul_of_nonneg_left (hg (Set.mem_univ _)) (norm_nonneg _)

lemma Regular.norm_root (h : V.Regular) (hU : U ≤ M) (hc : IsCompact (U : Set (GL n ℂ)))
    {x : M} (hx : x.val ∈ U) {z : ℂ} (hz : z ∈ V.roots x) : ‖z‖ = 1 := by
  have := isCompact_iff_compactSpace.mp hc
  exact norm_root_of_compact (h.pull (.inclusion hU)).continuous (x := ⟨_, hx⟩) hz

/-! ## Lifting summands -/

variable {A B : Rho G}

lemma Regular.exists_pull_prod (h : V.Regular) (hd : ZDense M (Set.range φ))
    (hi : (A.prod B).Iso (V.pull φ)) :
    ∃ A' B' : Rho M, A'.Regular ∧ B'.Regular ∧ A'.pull φ = A ∧ B'.pull φ = B := by
  obtain ⟨e⟩ := hi
  have he (g) (a : A) (b : B) :
      e.toLinearMap (A.ρ g a, B.ρ g b) = V.ρ (φ g) (e.toLinearMap (a, b)) :=
    LinearMap.congr_fun (e.isIntertwining' g) (a, b)
  obtain ⟨A', hA, hA'⟩ := h.exists_pull hd A (e.toLinearMap.comp (LinearMap.inl ℂ A B))
    (e.toLinearEquiv.injective.comp LinearMap.inl_injective)
    (fun g a => by simpa only [map_zero] using! he g a 0)
  obtain ⟨B', hB, hB'⟩ := h.exists_pull hd B (e.toLinearMap.comp (LinearMap.inr ℂ A B))
    (e.toLinearEquiv.injective.comp LinearMap.inr_injective)
    (fun g b => by simpa only [map_zero] using! he g 0 b)
  exact ⟨A', B', hA, hB, hA', hB'⟩

/-! ## Tensor product theorem -/

private lemma tprod_of_regular (hM : IsReductive M)
    (hd : ZDense M (Set.range φ)) (h : V.Regular)
    (hi : (A.prod B).Iso (V.pull φ)) :
    (A.tprod B).Semisimple := by
  obtain ⟨A', B', hA, hB, rfl, rfl⟩ := h.exists_pull_prod hd hi
  have ht := hA.tprod hB
  exact (ht.semisimple_pull_iff hd).mpr (ht.semisimple hM)

/-- Re-exported in [Tensor](Rho/Semisimple/Tensor.lean). -/
lemma semisimple_tprod (hA : A.Semisimple) (hB : B.Semisimple) :
    (A.tprod B).Semisimple := by
  let b := finBasis ℂ (A.prod B)
  have h : (A.prod B).Semisimple := hA.prod hB
  exact tprod_of_regular (h.isReductive_toGL b) (zdense_zfactor _) (regular_ofGL _)
    ((A.prod B).iso_toGL b)

end Rho
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
