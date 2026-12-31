module

public import OAI.ArithmeticGeometry.Langlands.Sen.AxAPI
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Consequences of Ax approximation
-/

public noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen

open NumberTheory.Langlands

open IntermediateField

variable {p : ℕ} [Fact p.Prime]

theorem fixed_mem_closure [AxAPI] (K : IntermediateField ℚ_[p] (QpBar p))
    {x : Cp p} (hx : ∀ g : K.fixingSubgroup, g • x = x) :
    x ∈ closure (Set.range (algebraMap K (Cp p))) := by
  have hp := (Fact.out (p := p.Prime)).pos
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hr : 0 < ε/2 / (p:ℝ)^2 := by positivity
  obtain ⟨y, hy⟩ := AxAPI.cp K hr (x := x)
    (fun g ↦ by rw [hx, sub_self, norm_zero]; exact hr.le)
  refine ⟨_, ⟨y, rfl⟩, ?_⟩
  rw [mul_div_cancel₀ _ (by positivity)] at hy
  rw [dist_eq_norm]
  exact hy.trans_lt (half_lt_self hε)

theorem approx_stabilizer [AxAPI] (x : Cp p) {r : ℝ} (hr : 0 < r) :
    ∃ y : QpBar p, ‖x - algebraMap _ (Cp p) y‖ ≤ p^2 * r ∧
      ∀ g : Gp p, ‖g • x - x‖ ≤ r → g • algebraMap _ (Cp p) y = algebraMap _ (Cp p) y := by
  let H : Subgroup (Gp p) := {
    carrier := {g | dist (g • x) x ≤ r}
    one_mem' := by simp [hr.le]
    mul_mem' := by
      intro g h hg hh
      change dist _ _ ≤ _
      rw [mul_smul]
      refine (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ?_ hg)
      rwa [(isometry_smul (Cp p) g).dist_eq]
    inv_mem' := by
      intro g hg
      change dist _ _ ≤ _
      rwa [← (isometry_smul (Cp p) g).dist_eq, smul_inv_smul, dist_comm]
  }
  have hc : IsClosed (H : Set (Gp p)) :=
    isClosed_le ((continuous_id.smul continuous_const).dist continuous_const) continuous_const
  let K := fixedField H
  have he : K.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
  have hx (g : K.fixingSubgroup) : ‖g • x - x‖ ≤ r := by
    rw [← dist_eq_norm]
    exact (show (g : Gp p) ∈ H from he ▸ g.property)
  obtain ⟨y, hy⟩ := AxAPI.cp _ hr hx
  rw [IsScalarTower.algebraMap_apply K (QpBar p)] at hy
  refine ⟨_, hy, fun g hg ↦ ?_⟩
  have hg' : g ∈ K.fixingSubgroup := by
    rw [he]; rw [← dist_eq_norm] at hg; exact hg
  rw [← IsScalarTower.algebraMap_apply]
  exact Cp.fixing_smul_algebraMap p K ⟨g, hg'⟩ y

theorem fixed_of_open [AxAPI] {H : Subgroup (Gp p)}
    (ho : IsOpen (H : Set (Gp p))) {x : Cp p} (hx : ∀ g : H, g • x = x) :
    ∃ y : fixedField H, algebraMap _ (Cp p) y = x := by
  let K := fixedField H
  have he : K.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  have : FiniteDimensional ℚ_[p] K :=
    (InfiniteGalois.isOpen_iff_finite K).mp (by rw [he]; exact ho)
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hi : Isometry (algebraMap K (Cp p)) := by
    refine Isometry.of_dist_eq fun a b ↦ ?_
    rw [dist_eq_norm, ← map_sub, IsScalarTower.algebraMap_apply K (QpBar p),
        norm_algebraMap', dist_eq_norm]
    rfl
  change x ∈ Set.range (algebraMap K (Cp p))
  rw [← hi.isClosedEmbedding.isClosed_range.closure_eq]
  apply fixed_mem_closure
  rw [he]; exact hx

end OAI.ArithmeticGeometry.Langlands.Sen
