module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Compactness.LocallyFinite

/-!
# Gluing in parameter space
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Metric Filter Topology

variable {X : Type} [MetricSpace X]

/-- A locally Lipschitz partition of unity, with finite descriptions locally. -/
def Tiles (U : X → Set X) (w : X → X → ℝ) : Prop :=
  ∀ y : X, ∃ S : Finset X, ∃ V ∈ 𝓝 y, ∃ C : ℝ, 0 < C ∧
    (∀ i ∈ S, V ⊆ U i) ∧
    (∀ z ∈ V, (∀ i, 0 ≤ w i z) ∧ (∑ i ∈ S, w i z = 1) ∧ ∀ i ∉ S, w i z = 0) ∧
    ∀ z ∈ V, ∀ z' ∈ V, ∀ i, |w i z - w i z'| ≤ C * dist z z'

lemma exists_weight (A : Set X) (h : IsOpen A) :
    ∃ d : X → ℝ, LipschitzWith 1 d ∧ ∀ x, 0 ≤ d x ∧ (0 < d x ↔ x ∈ A) := by
  by_cases e : Aᶜ.Nonempty
  · refine ⟨_, lipschitz_infDist_pt Aᶜ, fun x => ⟨infDist_nonneg, ?_⟩⟩
    rw [← infDist_pos_iff_notMem_closure e, h.isClosed_compl.closure_eq,
      notMem_compl_iff]
  · exact ⟨fun _ => 1, (LipschitzWith.const _).weaken zero_le_one,
      fun x => ⟨zero_le_one, iff_of_true one_pos (by_contra fun l => e ⟨x, l⟩)⟩⟩

/-- Existence: take locally finite refinement, then normalize distance weights. -/
theorem exists_tiles {U : X → Set X} (h : ∀ x, U x ∈ 𝓝 x) :
    ∃ w, Tiles U w := by
  classical
  choose A ah ac asub using fun x => exists_mem_nhds_isClosed_subset
    (interior_mem_nhds.mpr (h x))
  obtain ⟨B, bo, bc, bf, bs⟩ := precise_refinement
    (fun x => interior (A x)) (fun _ => isOpen_interior)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_interior_iff_mem_nhds.mpr (ah x)⟩)
  choose d dl dp using fun i => exists_weight (B i) (bo i)
  let D x := ∑ᶠ i, d i x
  let w i x := d i x / D x
  refine ⟨w, fun y => ?_⟩
  -- Indices for the finite description near y
  let S := (bf.closure.point_finite y).toFinset
  have hs i : i ∈ S ↔ y ∈ closure (B i) := Finite.mem_toFinset _
  have occ : ∀ᶠ z in 𝓝 y, ∀ i ∈ S, z ∈ U i := by
    rw [eventually_all_finset]
    intro i hi
    apply mem_interior_iff_mem_nhds.mp
    exact asub i (closure_minimal ((bs i).trans interior_subset) (ac i) ((hs i).mp hi))
  have supp : ∀ᶠ z in 𝓝 y, Function.support (fun i => d i z) ⊆ S := by
    filter_upwards [bf.closure.eventually_subset (fun _ => isClosed_closure) y] with z hz i hi
    exact (hs i).mpr (hz (subset_closure ((dp i z).2.mp ((dp i z).1.lt_of_ne hi.symm))))
  -- Lower bound on denominator
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp bc y
  let r := d j y / 2
  have rp : 0 < r := half_pos ((dp j y).2.mpr hj)
  have near : ∀ᶠ z in 𝓝 y, r ≤ d j z :=
    (dl j).continuous.continuousAt.eventually
      (le_mem_nhds (half_lt_self ((dp j y).2.mpr hj)))
  obtain ⟨V, hV, hv⟩ := eventually_iff_exists_mem.mp (occ.and (supp.and near))
  have e z (hz : z ∈ V) : D z = ∑ i ∈ S, d i z :=
    finsum_eq_sum_of_support_subset _ (hv z hz).2.1
  have le i z (hz : z ∈ V) : d i z ≤ D z :=
    single_le_finsum i (S.finite_toSet.subset (hv z hz).2.1) (fun i => (dp i z).1)
  have bound z hz := (hv z hz).2.2.trans (le j z hz)
  have pos z hz := rp.trans_le (bound z hz)
  have nn i z (hz : z ∈ V) : 0 ≤ w i z := div_nonneg (dp i z).1 (pos z hz).le
  refine ⟨S, V, hV, (1 + S.card) / r, div_pos (by positivity) rp,
    (fun i hi z hz => (hv z hz).1 i hi), ?_, ?_⟩
  · intro z hz
    refine ⟨fun i => nn i z hz, ?_, fun i hi => ?_⟩
    · simp only [w, div_eq_mul_inv, ← Finset.sum_mul, ← e z hz, mul_inv_cancel₀ (pos z hz).ne']
    · have : d i z = 0 := by_contra fun h => hi ((hv z hz).2.1 h)
      simp only [w, this, zero_div]
  · intro z hz z' hz' i
    have l i : |d i z - d i z'| ≤ dist z z' := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (dl i).dist_le_mul z z'
    have b : |D z - D z'| ≤ S.card * dist z z' := by
      rw [e z hz, e z' hz', ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => l i)
    have m x (hx : x ∈ V) : w i x * D x = d i x := div_mul_cancel₀ _ (pos x hx).ne'
    rw [div_mul_eq_mul_div, le_div_iff₀ rp, add_mul, one_mul]
    apply (mul_le_mul_of_nonneg_left (bound z hz) (abs_nonneg _)).trans
    -- Clear first denominator and telescope through the second numerator.
    rw [← abs_of_pos (pos z hz), ← abs_mul, sub_mul, m z hz]
    refine (abs_sub_le _ (d i z') _).trans (add_le_add (l i) (le_trans ?_ b))
    rw [abs_sub_comm, ← m z' hz', ← mul_sub, abs_mul, abs_of_nonneg (nn i z' hz')]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (pos z' hz')).mpr (le i z' hz'))

/-- Global description on a compact space. -/
theorem Tiles.finite [CompactSpace X] {U : X → Set X} {w : X → X → ℝ}
    (h : Tiles U w) :
    ∃ S : Finset X, (∀ i, ∃ K, LipschitzWith K (w i)) ∧
      ∀ y, (∑ i ∈ S, w i y = 1) ∧ ∀ i, 0 ≤ w i y ∧ (w i y ≠ 0 → i ∈ S ∧ y ∈ U i) := by
  have l : LocallyFinite (fun i => Function.support (w i)) := by
    intro y
    obtain ⟨s, V, v, _, _, _, a, _⟩ := h y
    refine ⟨V, v, s.finite_toSet.subset ?_⟩
    rintro i ⟨z, nz, hz⟩
    exact by_contra fun i' => nz ((a z hz).2.2 i i')
  have f := l.finite_nonempty_of_compact
  refine ⟨f.toFinset, fun i => ?_, fun y => ?_⟩
  · simp only [← lipschitzOnWith_univ]
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_univ
    intro y _
    obtain ⟨_, V, v, C, c, _, _, b⟩ := h y
    exact ⟨⟨C, c.le⟩, V, nhdsWithin_le_nhds v,
      lipschitzOnWith_iff_dist_le_mul.mpr fun z hz z' hz' => b z hz z' hz' i⟩
  · obtain ⟨s, V, v, _, _, a, b, _⟩ := h y
    have m := mem_of_mem_nhds v
    obtain ⟨p, e, z⟩ := b y m
    have hs : Function.support (fun i => w i y) ⊆ s :=
      fun i n => by_contra fun i' => n (z i i')
    have hf : Function.support (fun i => w i y) ⊆ f.toFinset :=
      fun i n => f.mem_toFinset.mpr ⟨y, n⟩
    exact ⟨(finsum_eq_sum_of_support_subset _ hf).symm.trans
        ((finsum_eq_sum_of_support_subset _ hs).trans e),
      fun i => ⟨p i, fun n => ⟨hf n, a i (hs n) m⟩⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
