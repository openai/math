module

public import OAI.GeometricTopology.InvarianceOfDomain.PolarCoordinates
public import OAI.AlgebraicTopology.HomotopySphere.PuncturedManifold
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

namespace OAI

@[expose] public section

namespace GeometricTopology.InvarianceOfDomain
open Function Set Topology TopologicalSpace Metric Filter
set_option autoImplicit false
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S"=> Metric.sphere (0:E) 1

/-- Puncturing a four-dimensional real normed space at the origin preserves simple connectivity. -/
theorem simple_punct (d : Module.finrank ℝ E = 4) : IsSimplyConnected ({0}ᶜ : Set E) := by
  let t := ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E = Module.finrank ℝ AlgebraicTopology.HomotopySphere.fourSpace from
    d.trans (by simp [AlgebraicTopology.HomotopySphere.fourSpace]))
  have h := AlgebraicTopology.AugmentedSingular.Suspension.puncturedHomeomorph t.toHomeomorph (show t 0 = 0 from t.map_zero)
  exact h.toHomotopyEquiv.simplyConnectedSpace_iff.mpr AlgebraicTopology.HomotopySphere.puncturedSpace.simplyConnected

def prod_homotopyEquiv (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y] :
    ContinuousMap.HomotopyEquiv (X × Y) X :=
  (Homeomorph.prodComm _ _).toHomotopyEquiv.trans (AlgebraicTopology.AugmentedSingular.contractible_factor X Y)

theorem simplyConnected_prod_interval (d : Module.finrank ℝ E = 4) {a b : ℝ} (k : a<b) :
    SimplyConnectedSpace (S × Ioo a b) := by
  let : ContractibleSpace ↥(Ioo a b) := (convex_Ioo ..).contractibleSpace (nonempty_Ioo.mpr k)
  let : ContractibleSpace ↥(Ioi (0 : ℝ)) := (convex_Ioi ..).contractibleSpace (nonempty_Ioi)
  exact (prod_homotopyEquiv _ _).simplyConnectedSpace_iff.mpr (((homeomorphUnitSphereProd E).toHomotopyEquiv.trans
    (prod_homotopyEquiv _ _)).simplyConnectedSpace_iff.mp (simple_punct d))

-- also API for later geometric torus attachment.
abbrev positiveRadii := Ioi (0 : ℝ)

def polarHomeomorph (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ↥(Metric.sphere (0 : E) 1) × positiveRadii) := x.2.val • x.1.val
omit [FiniteDimensional ℝ E] in
theorem spin_open : IsOpenEmbedding (polarHomeomorph E) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
  (homeomorphUnitSphereProd E).symm.isOpenEmbedding

omit [FiniteDimensional ℝ E] in
theorem spin_range : range (polarHomeomorph E) = ({0}ᶜ : Set E) := by
  change range (Subtype.val ∘ (homeomorphUnitSphereProd E).symm) = _
  rw [range_comp, (homeomorphUnitSphereProd E).symm.surjective.range_eq]; simp; rfl

theorem simple_annulus (d : Module.finrank ℝ E = 4) {a b : ℝ} (h : 0 ≤ a) (k : a<b) :
    IsSimplyConnected (ball (0 : E) b \ closedBall 0 a) := by
  let B := S × Ioo a b
  have h' : Ioo a b ⊆ Ioi 0 := fun x c => lt_of_le_of_lt h c.1
  let f := polarHomeomorph E ∘ (Prod.map (id : ↥S → _) (Set.inclusion h'))
  have rr : range f = ball (0 : E) b \ closedBall 0 a := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, rfl⟩; rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff]
      dsimp [f, polarHomeomorph]; rw [norm_smul_of_nonneg (le_of_lt (show 0<v.val from h' v.prop)), mem_sphere_zero_iff_norm.mp u.prop, mul_one]; exact ⟨v.prop.2, not_le.mpr v.prop.1⟩
    rintro ⟨v, t⟩; have w : a<‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr t)
    have h0 := lt_of_le_of_lt h w
    exact ⟨(⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by rw [norm_smul_of_nonneg (by positivity)]; exact inv_mul_cancel₀ h0.ne')⟩, ⟨‖x‖, w, mem_ball_zero_iff.mp v⟩), smul_inv_smul₀ h0.ne' x⟩
  rw [← rr]; exact ((spin_open (E := E)).toIsEmbedding.comp ((IsEmbedding.id.prodMap (IsEmbedding.inclusion h')))).toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp (simplyConnected_prod_interval d k)

open Point
open scoped OnePoint Point

theorem simple_sphere (d : Module.finrank ℝ E = 4) : SimplyConnectedSpace (OnePoint E) := by
  let U := (({∞} : Set (OnePoint E))ᶜ)
  let V := (({point (0 : E)} : Set (OnePoint E))ᶜ)
  have e : U = range (point (E := E)) := OnePoint.compl_infty
  have k : V = inversionHomeomorph E '' U := by
    simp_rw [U, V, Homeomorph.image_compl, image_singleton, earth_far]
  let : SimplyConnectedSpace U := e.symm ▸ OnePoint.isOpenEmbedding_coe.toIsEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp
    (inferInstance : SimplyConnectedSpace E)
  let : SimplyConnectedSpace V := k.symm ▸ ((inversionHomeomorph E).isSimplyConnected_image (s := U)).mpr ‹SimplyConnectedSpace U›
  let : PathConnectedSpace ↥(U ∩ V) := by
    have q : U ∩ V = point '' ({0}ᶜ : Set E) := by
      ext x; induction x using OnePoint.rec with
      | infty => exact iff_of_false (fun h => h.1 rfl) far_free
      | coe x =>
        change (point x ∈ _ ∧ point x ≠ point 0) ↔ point x∈ _ -- type may infer
        rw [point_mem]; exact (and_iff_right (OnePoint.coe_ne_infty x)).trans (not_congr OnePoint.coe_eq_coe)
    exact isPathConnected_iff_pathConnectedSpace.mp ((q.symm ▸ (simple_punct d).isPathConnected.image
      OnePoint.continuous_coe) : IsPathConnected (U ∩ V))
  exact AlgebraicTopology.HomotopySphere.simplyConnected_union isOpen_compl_singleton isOpen_compl_singleton
    (eq_univ_of_forall (fun x : OnePoint E => show x ∈ U ∪ V from by
      by_cases e : x =∞; exact Or.inr (e.symm ▸ (show ∞ ∈ V from OnePoint.infty_ne_coe _)); exact Or.inl e))

end
end GeometricTopology.InvarianceOfDomain

end

end OAI
